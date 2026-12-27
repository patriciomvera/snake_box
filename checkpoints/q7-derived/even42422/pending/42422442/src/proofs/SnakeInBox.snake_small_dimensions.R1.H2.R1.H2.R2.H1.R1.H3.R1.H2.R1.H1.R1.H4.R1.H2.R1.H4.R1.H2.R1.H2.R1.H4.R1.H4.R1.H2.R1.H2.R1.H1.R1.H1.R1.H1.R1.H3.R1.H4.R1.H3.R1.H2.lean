import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 6125057705276382412822) (lf 57349)) (node (lf 10330573028832560988168) (lf 11544059948) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010591510958326464662) (lf 7895990176750040891422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 1071941932995690510) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 1122313) (lf 3473723) (lf 135255500439656) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 14228414548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 8265006128515753967656) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 972886381565771846) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 7969885253729721565240) (lf 7527046286980775231620)) (node (lf 828755251310133384) (lf 6420178589958019465240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575395639430) (lf 864786790799114286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 9445480638052814864392) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657349) (lf 810737553593761820) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362412049) (lf 6641584557038233780252) (lf 4362412049) (lf 4362412049)) (node (lf 16309199059) (lf 8265096213702441074752) (lf 16309199059) (lf 16309199059)) (node (lf 909421) (lf 91268994875406) (lf 909421) (lf 909421)))) (node (node (node (lf 1597579) (lf 3293453) (lf 107763145932836) (lf 1597579)) (node (lf 972878684850667656) (lf 918833285130903604) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953443865) (lf 864777994706092062) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287332377) (lf 1044920335768289302) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 92919001325703) (lf 3227975) (lf 9002758795676143108132) (lf 92919001325703)) (node (lf 88859811120685952419553314) (lf 8264825971336519286800) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 123156577386536) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450695256) (lf 1099009161364930670) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 96216999387275) (lf 3441021) (lf 8707836088069808390212) (lf 96216999387275)) (node (lf 3020251173) (lf 6641602569237720039448) (lf 3020251173) (lf 3020251173)) (node (lf 15772262603) (lf 963865983540903982) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 9002902895471056437256) (lf 7986798631) (lf 7986798631))) (node (node (lf 1237015) (lf 810734798842003486) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 94568469331996) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 1008923970718318670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 8707610878401625505806) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 140748629475366) (lf 10000343173)) (node (lf 846763051944411276) (lf 918839882200670272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845495894168) (lf 8265105202209998159902) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 15973179502) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3375445) (lf 9003056033251550101540) (lf 11476770955)) (node (lf 8486322024707295297670) (lf 7822176171160722800656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 8264952087519248678956) (lf 581699) (lf 581699)) (node (lf 843843) (lf 9002650693891923230728) (lf 843843) (lf 843843))) (node (node (lf 1140957193) (lf 864770297789153296) (lf 9076770970644182138950) (lf 1140957193)) (node (lf 1062952877763625100) (lf 810731501045317656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 12080185396) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108541542568) (lf 9445831918823750402056) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87421443301511) (lf 774711505823563816) (lf 87421443301511) (lf 87421443301511)) (node (lf 103916265447573) (lf 8264961085922410414108) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 972862740790706184) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 107762072190996) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 118760544075846) (lf 2617368583)) (node (lf 999903581552459926) (lf 954875276826345539) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 855787295240175770) (lf 95668786282536) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 1098969578946330662) (lf 1810525) (lf 1810525))) (node (node (lf 112710479093899) (lf 3490139) (lf 8560262118987189125158) (lf 112710479093899)) (node (lf 57728185999397) (lf 112159850332176) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377182341) (lf 954857684640317484) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 127552476479496) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 864780748853870616) (lf 9003074076237361938520) (lf 1220629)) (node (lf 8781505959233624260750) (lf 963853888912998424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339946054) (lf 112162400469046) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 892973) (lf 7305649320498383061004) (lf 892973) (lf 892973))) (node (node (lf 7896026202252887867526) (lf 878300894926897196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 8265096193911231774748) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 1062934733606715404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753999085758) (lf 9002839851673342902292) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7969822184643240591382) (lf 77978150488493595035746308)) (node (lf 119307280507029) (lf 819750800632234030) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 7084360459103108497438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 10403086356) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 22541666230281) (lf 3408193) (lf 135255768875116) (lf 22541666230281)) (node (lf 99517145063557) (lf 14362001475) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 1008898681950765096) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 1098987171132375110) (lf 6510338127) (lf 6510338127))) (node (node (lf 25840603766799) (lf 3195253) (lf 9445624779629170049080) (lf 25840603766799)) (node (lf 1044936279962468488) (lf 711652309242986520) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745223) (lf 8265006131814288850990) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 9445561702846107680776) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 954852741669879836) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908652483279650832) (lf 756690504540028956) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16309182611) (lf 123158187999296) (lf 16309182611) (lf 16309182611)) (node (lf 8657936489) (lf 118756785979406) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 1089541) (lf 3522835) (lf 129753378816036) (lf 1089541)) (node (lf 253979) (lf 963869282075697204) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 8265006123018195828766) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 11007123492) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 92919001391241) (lf 3408201) (lf 9445561718239270469668) (lf 92919001391241)) (node (lf 100617059377319) (lf 6715317483540607893520) (lf 100617059377319) (lf 100617059377319)) (node (lf 8657575993) (lf 783720897994670124) (lf 8657575993) (lf 8657575993)) (node (lf 1585337444088922200) (lf 76974940848136) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 96217938911371) (lf 3383707) (lf 8707908145663846449220) (lf 96217938911371)) (node (lf 7315234853) (lf 8264916047727113371672) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 116559910174766) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 8781623031379431981064) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830836387863) (lf 86866250981406) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864357) (lf 7895990175650529263644) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 123159530176596) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724904574675183108148) (lf 7969885230639977381902) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 127555697705016) (lf 11074117765)) (node (lf 8117414155484147122316) (lf 963875879145463872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516123) (lf 6641602578033813061672) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 17181139072) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 13624500363) (lf 3539285) (lf 9445804912619148918820) (lf 13624500363)) (node (lf 22542605918217) (lf 774698305577123856) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 100067101294636) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 7305577260705321746440) (lf 1892581) (lf 1892581))) (node (node (lf 9731940489) (lf 1008913528579162128) (lf 9003056051943247773766) (lf 9731940489)) (node (lf 7449468967) (lf 7084369463003828371480) (lf 7449468967) (lf 7449468967)) (node (lf 15906480325) (lf 12080234548) (lf 15906480325) (lf 15906480325)) (node (lf 15638233256) (lf 7969669056758351577100) (lf 15638233256) (lf 15638233256))) (node (node (lf 118207768879239) (lf 92369916067880) (lf 118207768879239) (lf 118207768879239)) (node (lf 103915996881045) (lf 7822284264148849655836) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 1098963530357309448) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1112522164304265398) (lf 129752305074196) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 134153707094086) (lf 4765048839)) (node (lf 319523) (lf 13690830915) (lf 319523) (lf 319523)) (node (lf 532541) (lf 7822230227550390878248) (lf 532541) (lf 532541)) (node (lf 6510321693) (lf 1044936279022436408) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787525) (lf 3408225) (lf 8707908129171172032550) (lf 112709673787525)) (node (lf 7046766601) (lf 123154966773776) (lf 7046766601) (lf 7046766601)) (node (lf 1026937276495052932) (lf 8265105209906579554348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 135249057988616) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 83568118751256) (lf 9445840970003470270552) (lf 46731190542357)) (node (lf 4362461225) (lf 116558433779736) (lf 4362461225) (lf 4362461225)) (node (lf 12322920488879339913230) (lf 8265105215404137693238) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 130307497500845) (lf 8560036924712169029644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13745439023113) (lf 864785690951942188) (lf 13745439023113) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 6346436652957855711262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 1153006726154289164) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105473) (lf 8707908119275567382548) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 8707836062781040951318) (lf 1335429)) (node (lf 101715094446217) (lf 107214061289518) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813353) (lf 8264952079822667284510) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 891797948303196180) (lf 1777753) (lf 1777753))) (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 135256305746036) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 5756068777307456864272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 954855485617061928) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 1153040262265569368) (lf 6375989279) (lf 6375989279))) (node (node (lf 43432789794827) (lf 3309943) (lf 9445795916415010439224) (lf 43432789794827)) (node (lf 90068884478223274941366282) (lf 6641584554839210524696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 963865983540854830) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 8707745983091911983112) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136348821) (lf 10940022812) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 92369446043676) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 14227767368) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657395038999380072) (lf 134149948997646) (lf 1657395038999380072) (lf 1657395038999380072)))) (node (node (node (lf 4630585349) (lf 3277079) (lf 107763280150566) (lf 4630585349)) (node (lf 1269907) (lf 12080144436) (lf 1269907) (lf 1269907)) (node (lf 106115288703145) (lf 918821190637289502) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622493337) (lf 13154607172) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 756688309476966532) (lf 3440973) (lf 8560181053094384680996) (lf 756688309476966532)) (node (lf 127004935774343) (lf 6346391609265000529936) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624304824) (lf 7895990184446622285868) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305049) (lf 9445363544462503018504) (lf 15101305049) (lf 15101305049))) (node (node (lf 783705509597364358) (lf 756694357259911184) (lf 9003074065242245660740) (lf 783705509597364358)) (node (lf 95119232770189) (lf 7084333434206809341976) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 819754093462863924) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 8781695088973470040072) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832446984211) (lf 107212987547678) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568025198314593337380) (lf 7084360458003596869660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 698139315229851656) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706416615604) (lf 9003074035555431710734) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 108864805060676) (lf 13221798021)) (node (lf 10551960965571011592206) (lf 12885450816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 7822194198753371848744) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587))) (node (node (lf 42333143965709) (lf 3473751) (lf 7305793449980110340134) (lf 42333143965709)) (node (lf 7046766631) (lf 7084333429808762830864) (lf 7046766631) (lf 7046766631)) (node (lf 46734412161093) (lf 105564659515436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 82472499068936) (lf 1876131) (lf 1876131))) (node (node (lf 82814444134824463330082835) (lf 734172511369134104) (lf 9445795924111591833670) (lf 82814444134824463330082835)) (node (lf 96218744414351) (lf 864774696573861912) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480269) (lf 117659824472116) (lf 15906480269) (lf 15906480269)) (node (lf 15906726059) (lf 107761535320076) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145171) (lf 11274616867) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 10469572636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 698139315498287116) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711431637323710524) (lf 7231862348601457147924) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 129756868477016) (lf 13355786375)) (node (lf 1368227) (lf 117653516173379) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 7084369471799921393704) (lf 4094009373) (lf 4094009373)) (node (lf 761933) (lf 891820488761327684) (lf 761933) (lf 761933))) (node (node (lf 95118293049477) (lf 3514795) (lf 9003074048749571244070) (lf 95118293049477)) (node (lf 128104447402149) (lf 6641530511643681980440) (lf 128104447402149) (lf 128104447402149)) (node (lf 47833655336967) (lf 7822230230848925761582) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693605) (lf 7969732104954111623176) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 1008913529116033048) (lf 9445831971600308535400) (lf 46732801187861)) (node (lf 532527) (lf 6198817663272125448220) (lf 532527) (lf 532527)) (node (lf 1671312) (lf 12885491776) (lf 1671312) (lf 1671312)) (node (lf 130307833036972) (lf 9445705820233207054348) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 48929945346057) (lf 94563234840611) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669491) (lf 756691604051656734) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 738675560569667598) (lf 135804250415303) (lf 135804250415303)) (node (lf 8657838145) (lf 107762206408726) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335431) (lf 3457291) (lf 8707908120375079010326) (lf 1335431)) (node (lf 828746454143238280) (lf 819754099167117364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 7527091324072197799966) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348809) (lf 10403102742) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605869320014209030) (lf 3293509) (lf 7231871364596804927524) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 8265096200508301541416) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 1108013062084804712) (lf 1827031) (lf 1827031))) (node (node (lf 43433863667727) (lf 3219847) (lf 8781541999571487998020) (lf 43433863667727)) (node (lf 11745452171) (lf 7895963151853741735960) (lf 11745452171) (lf 11745452171)) (node (lf 12101532535098123517960) (lf 7896125293534955274286) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986864231) (lf 7969885227341442498568) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822230220957885309074) (lf 756691603313459230) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308953267) (lf 7084324429206577840156) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 116561923440716) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 8781388847497343172622) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 129753513033766) (lf 2483200005)) (node (lf 10478164998020038606860) (lf 1008906383028650038) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7084382990303170461848) (lf 112160789856286) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311374647448) (lf 14496784472) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 1006739467) (lf 3359055) (lf 8707836070477622345764) (lf 1006739467)) (node (lf 6715398561535624495238) (lf 6346436645261274316816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441922744) (lf 7527082324569524437036) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 6124958618387998687240) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1187857) (lf 810727102260609040) (lf 8560262136579375169606) (lf 1187857)) (node (lf 1062952877763674276) (lf 95667712540696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 7822284277342989189172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 9003074032256896827400) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 1008893184392585246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 98966515908636) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 747682759421771784) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 82473304375316) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 130855037943876) (lf 1543577607)) (node (lf 105014031999119) (lf 1335368) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564827) (lf 7084333443002902364200) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 891803996086911014) (lf 1728715) (lf 1728715))) (node (node (lf 86321394720907) (lf 3359067) (lf 8560181054193896308774) (lf 86321394720907)) (node (lf 3825541157) (lf 98965710602256) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 7822338316140471222316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 101164197019656) (lf 1892515) (lf 1892515))) (node (node (lf 12013723795) (lf 783715955561054232) (lf 8707908156658962727000) (lf 12013723795)) (node (lf 1071961176664260774) (lf 954846689523990552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 105565330604086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458493610) (lf 134149814779916) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118209782145159) (lf 878297596391964716) (lf 118209782145159) (lf 118209782145159)) (node (lf 1499191) (lf 954848888547295260) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 747682759690207244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248936127) (lf 7231952420594004721684) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 140751984918616) (lf 11208417415)) (node (lf 29140078370853) (lf 639043) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 100066832859176) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1071964473856475204) (lf 15101305037) (lf 15101305037))) (node (node (lf 6346382602072256233604) (lf 3178857) (lf 8560172056890246201400) (lf 6346382602072256233604)) (node (lf 101716168319113) (lf 8264843990133075312664) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200121538) (lf 819750794525327406) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906709733) (lf 9445471630853560107016) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 878294296783290396) (lf 9445831974898843418734) (lf 117108257235091)) (node (lf 368681) (lf 8264852999531353325596) (lf 368681) (lf 368681)) (node (lf 1728595) (lf 112163071557696) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 81373390077966) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846101) (lf 1008900885470511148) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669479) (lf 7084324430306089467934) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 891797947900542990) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 129752439291926) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 8560027923010472411158) (lf 90119)) (node (lf 10330573028832560971784) (lf 11543273516) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1107970730014720014) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 40133852209159) (lf 3506491) (lf 140753058660456) (lf 40133852209159)) (node (lf 99517413531813) (lf 14227767363) (lf 99517413531813) (lf 99517413531813)) (node (lf 864795044384964764) (lf 105564391079976) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1008927826794610844) (lf 1044943975603830854) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 7527046286980976582788) (lf 3408241) (lf 8560181064089500958776) (lf 7527046286980976582788)) (node (lf 1044936279962468516) (lf 6641539518842936737816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 864786791201767470) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 7231952413996934955016) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339658901) (lf 864776894858919964) (lf 99516339658901) (lf 99516339658901)) (node (lf 532521) (lf 7084306414808068325404) (lf 532521) (lf 532521)) (node (lf 14295916691) (lf 116561118134336) (lf 14295916691) (lf 14295916691)) (node (lf 8657952873) (lf 101164599672846) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 1335443) (lf 3162383) (lf 108862657576996) (lf 1335443)) (node (lf 972878684850651272) (lf 98961281540148) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11511025036863824265240) (lf 7527136360068471586846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972287513) (lf 1071941933532561430) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 84122371432581) (lf 3293511) (lf 9445480653445977653284) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 83572547584016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 6641611587432091074604) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348696) (lf 1108016360619688046) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 87420906365063) (lf 3473789) (lf 8781623064364780814404) (lf 87420906365063)) (node (lf 7315234859) (lf 7084324427007554584600) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 1008901980485697582) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 9445624753240890982408) (lf 6912794663) (lf 6912794663))) (node (node (lf 17044108140563) (lf 819744752982736926) (lf 17044108140563) (lf 17044108140563)) (node (lf 29140480991253) (lf 7084333436405832597532) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 14362001486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679253) (lf 9002758783581515202574) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 107764488110136) (lf 11074084997)) (node (lf 990878240020267148) (lf 105558351282211) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845361676440) (lf 117658348077086) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778323) (lf 16375513115) (lf 778323) (lf 778323))) (node (node (lf 13624254603) (lf 3391829) (lf 9445777891021384646692) (lf 13624254603)) (node (lf 1384489) (lf 92368640737296) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 843811) (lf 81372987424776) (lf 843811) (lf 843811))) (node (node (lf 79724190736521) (lf 89619861930000) (lf 9445705852119044259910) (lf 79724190736521)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 112162266251316) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542568) (lf 9445840926023005159432) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 100615985504407) (lf 878296496611885096) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 100066027552796) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1044920334828765192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 127556637229126) (lf 4764852231)) (node (lf 999903581552459918) (lf 1008918477656555596) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 6715425583125804515368) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1107976778201088038) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552835723) (lf 3539291) (lf 8707836071577133973542) (lf 112711552835723)) (node (lf 57727112224777) (lf 9664315408) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276964839618) (lf 963864884029276204) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990819) (lf 129751499767816) (lf 1990819) (lf 1990819))) (node (node (lf 15944596496403) (lf 107212584845336) (lf 9445795934007196483672) (lf 15944596496403)) (node (lf 4362461229) (lf 1008889885857792024) (lf 4362461229) (lf 4362461229)) (node (lf 12322848423038629232654) (lf 1008906378532208694) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7315497005) (lf 8560027917512914272268) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551489900678) (lf 819749693805658147) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 116558702215196) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 1071941932861472780) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753998954686) (lf 7969885233938512265236) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 9076626829067826954262) (lf 1106053)) (node (lf 101715094462601) (lf 864786796906020910) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 7527082316872943042590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 738675560972320788) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 40133852274697) (lf 3506497) (lf 140753327095916) (lf 40133852274697)) (node (lf 125906229469349) (lf 15033720928) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 11274879016) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 1107994370387132486) (lf 6510338079) (lf 6510338079))) (node (node (lf 43432789811215) (lf 3277173) (lf 8707836081472738623544) (lf 43432789811215)) (node (lf 1044936279962452104) (lf 8264852997332330070040) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166964745) (lf 105564793733166) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136316053) (lf 954848888547205148) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 7822176177757792567324) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 13690830920) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 893033) (lf 127552879132686) (lf 893033) (lf 893033)))) (node (node (node (lf 872488965) (lf 3195157) (lf 135250937036836) (lf 872488965)) (node (lf 221203) (lf 1008905279020490804) (lf 221203) (lf 221203)) (node (lf 106115288719529) (lf 105563719991326) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509781) (lf 11141341222) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 6198790635083801870468) (lf 3457353) (lf 7969876235535350530084) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 7822122127965194256400) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806492703664705601592) (lf 7527055302971760164908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1585337444088905816) (lf 6124949611188743929864) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 96217938911367) (lf 123158389325859) (lf 9003056050843736145988) (lf 96217938911367)) (node (lf 7315234829) (lf 94568200896536) (lf 7315234829) (lf 7315234829)) (node (lf 42336231399437) (lf 117659421818926) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 9002983960264349253640) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447000599) (lf 918821190502998046) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864341) (lf 8264925057125391384604) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 123159664394326) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 8707836058382994440206) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 129754720993336) (lf 13221601413)) (node (lf 1302559) (lf 1008911880586788928) (lf 1302559) (lf 1302559)) (node (lf 11584834534455200006170) (lf 7084324435803647606824) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7231952430489609371686) (lf 7453250302387237781643)) (node (lf 57727112241189) (lf 7527046280379342618640) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 7527136367765052981292) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349))) (node (node (lf 79724123619464) (lf 10939924496) (lf 9445777909713082318918) (lf 79724123619464)) (node (lf 7449468943) (lf 819738700300075032) (lf 7449468943) (lf 7449468943)) (node (lf 13758931085) (lf 8265096207105371308084) (lf 13758931085) (lf 13758931085)) (node (lf 1925227) (lf 90169349013516) (lf 1925227) (lf 1925227))) (node (node (lf 118209782161559) (lf 107213658587176) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322458773) (lf 8265006121918684200988) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1107970729612066824) (lf 1761367) (lf 1761367)) (node (lf 8658002029) (lf 134150351650836) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 135253218738246) (lf 9597689991)) (node (lf 352291) (lf 13691805772) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 7896017203845363302440) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1071957876786708536) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293082253) (lf 3440993) (lf 9003056034351061729318) (lf 95118293082253)) (node (lf 57728185999369) (lf 5829873772398985314328) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 117659287601196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 140746616209416) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801155093) (lf 954852741401444376) (lf 8781713156148537688168) (lf 46732801155093)) (node (lf 3154452497) (lf 8265105198911463276568) (lf 3154452497) (lf 3154452497)) (node (lf 100949364644899552838074382) (lf 117659958689846) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307833233612) (lf 9002839847275296391180) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 31337759301653) (lf 107213927022636) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 6420223629252828135454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 698139315632504846) (lf 122610110881991) (lf 122610110881991)) (node (lf 1056865) (lf 9445777882225291624468) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 8781623039076013375510) (lf 1597573)) (node (lf 119307280490633) (lf 1008901984982138926) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813337) (lf 98966650126366) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 1044920335634071572) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 140753863966836) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 5829855753602429288464) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575607) (lf 963862685006020648) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1062977065811017832) (lf 15101321431) (lf 15101321431))) (node (node (lf 43433863536651) (lf 3342711) (lf 7969885260326791331908) (lf 43433863536651)) (node (lf 11745468587) (lf 6715371531134182948888) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1008901980485648430) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 8781532959386884407304) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283269) (lf 10469531676) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 6420241642551826022428) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 14362001480) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 135249460641806) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409392645) (lf 3293463) (lf 108862791794726) (lf 1409392645)) (node (lf 1269899) (lf 864791194952532022) (lf 1269899) (lf 1269899)) (node (lf 106115288703129) (lf 7822338308443889827870) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866687700) (lf 13288128539) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 756688309946753158) (lf 3457357) (lf 8707755005684329529380) (lf 756688309946753158)) (node (lf 100617059360903) (lf 6715326490739862650896) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 8264925065921484406828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 5460875831733246869512) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 783713206245908618) (lf 774698303698001936) (lf 9445795923012080205892) (lf 783713206245908618)) (node (lf 130304812884133) (lf 783709903281045528) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153092) (lf 7822239241346715402292) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577781959) (lf 9003056017858387312648) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238650327047) (lf 954849988058832926) (lf 30238650327047) (lf 30238650327047)) (node (lf 93091568025198314593337364) (lf 810733699665920028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 698140414741495816) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416484532) (lf 9445795893325266255886) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 118760409858116) (lf 7231862348606289805445)) (node (lf 10551960982613777399830) (lf 13087801408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 7895981175048344272936) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027))) (node (node (lf 42334217707533) (lf 3178841) (lf 9002893904764476096550) (lf 42334217707533)) (node (lf 31338833174537) (lf 783705504831881232) (lf 31338833174537) (lf 31338833174537)) (node (lf 55531042086981) (lf 94563235069996) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 8707538817509052563464) (lf 1925351) (lf 1925351))) (node (node (lf 10134659219) (lf 702645109250031640) (lf 9445804931310846591046) (lf 10134659219)) (node (lf 131403384971407) (lf 7822284261949826400280) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 123157382692916) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 108861046964236) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488007) (lf 11275624488) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002839869819446395028) (lf 918820091125661724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 47834326425623) (lf 698140415009931276) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249001711) (lf 7969732111551181389844) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 130856380121176) (lf 10134610055)) (node (lf 1400995) (lf 123151745400899) (lf 1400995) (lf 1400995)) (node (lf 499757) (lf 7527091329569755938856) (lf 499757) (lf 499757)) (node (lf 6241755165) (lf 972885282054144068) (lf 6241755165) (lf 6241755165))) (node (node (lf 112710479093893) (lf 3539297) (lf 9445795906519405789222) (lf 112710479093893)) (node (lf 101716168335497) (lf 7084252369413516525592) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217785703672605851654) (lf 8264952088618760306734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 8707601867903835865096) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 9445840978799563292776) (lf 83418980840614172431630340)) (node (lf 385041) (lf 6641539521041959993372) (lf 385041) (lf 385041)) (node (lf 15034056848) (lf 918839882334961728) (lf 15034056848) (lf 15034056848)) (node (lf 130307430383788) (lf 9445777877827245113356) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 48932092846103) (lf 107213927071788) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015777091751) (lf 8264898036627138740254) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 747682759824424974) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248821441) (lf 108861718052886) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 9445795897723312766998) (lf 1597575)) (node (lf 972861642219094152) (lf 864790095440904244) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 7822239229252087496734) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348761) (lf 738675561106538518) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869320014209028) (lf 3342661) (lf 7969741127546529169444) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 7084234350616960499728) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 116559507521576) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1153049058358591592) (lf 14967038111) (lf 14967038111))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 9002902928456405270596) (lf 81604190059559036492267526)) (node (lf 15772016811) (lf 8264898033328603856920) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 8265060175009817395246) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230218758660702340) (lf 774708756708950046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308920467) (lf 774704903049543708) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 117661435084876) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 9445471634152094990350) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 130853024677926) (lf 4630683653)) (node (lf 85837127663780156267462668) (lf 12215148598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992488) (lf 963857187447881758) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123159866687640) (lf 15570526312) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 2885787659) (lf 3408207) (lf 9002983975657512042532) (lf 2885787659)) (node (lf 8486322024707362447522) (lf 6420223621556246741008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441906360) (lf 810742496161595436) (lf 140750441906360) (lf 140750441906360)) (node (lf 843877) (lf 7969633025762309292040) (lf 843877) (lf 843877))) (node (node (lf 9346855575561) (lf 819734300642795536) (lf 8707836089169320017990) (lf 9346855575561)) (node (lf 1062944631225090188) (lf 6715425574329711493144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980293) (lf 8265006135112823734324) (lf 13758980293) (lf 13758980293)) (node (lf 7047028777) (lf 9445795890026731372552) (lf 7047028777) (lf 7047028777))) (node (node (lf 87421443301523) (lf 10940039198) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025331) (lf 819740898920677404) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330671253) (lf 828747552714588168) (lf 121510330671253) (lf 121510330671253)) (node (lf 1684411689229664310) (lf 8707538824106122330132) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 134153572876356) (lf 2617319431)) (node (lf 122606218043535) (lf 589891) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466539) (lf 783718698971414568) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1044926383417786406) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743115) (lf 3391835) (lf 8707755006783841157158) (lf 95117487743115)) (node (lf 2751766537) (lf 100065222246416) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115943859833552900) (lf 7896125292435443646508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891))) (node (node (lf 14161207443) (lf 810737553325326360) (lf 9003056061838852423768) (lf 14161207443)) (node (lf 1071952929991475342) (lf 10201137176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 43435743043599) (lf 963870381587365942) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 135249326424076) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 810742494416699427) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 963856087936253980) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 882790748511567884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577847519) (lf 7305739396888977145876) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 129757942218856) (lf 13355901063)) (node (lf 88253503491431971867082756) (lf 1597518) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 7527136365566029725736) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 1098986071620747332) (lf 15101304989) (lf 15101304989))) (node (node (lf 7526974222789667537028) (lf 3211625) (lf 8707746009480191049784) (lf 7526974222789667537028)) (node (lf 128105521160357) (lf 85772107743256) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661100425350) (lf 7527091332868290822190) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443580645) (lf 7969741112153366380552) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362444817) (lf 86871887822876) (lf 4362444817) (lf 4362444817)) (node (lf 5839167571) (lf 954868679756595264) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 82472901722126) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846089) (lf 1008900880973979692) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802102669463) (lf 7527046288075924013086) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 972862741193359374) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195139) (lf 130851950936086) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 7231871356900223533078) (lf 548871)) (node (lf 84122774184073) (lf 13087637548) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 95668115193886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 698140415546802196) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 40133315338245) (lf 3350935) (lf 130857722298476) (lf 40133315338245)) (node (lf 95119098552453) (lf 14228676692) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 954855485617012776) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1062958374113345606) (lf 1826911) (lf 1826911))) (node (node (lf 1171471) (lf 3457393) (lf 8707755016679445807160) (lf 1171471)) (node (lf 1044928033423917192) (lf 6715326495137909162008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 7822284274044454305838) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 7305739390291907379208) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 85766739353628) (lf 117108525703317) (lf 117108525703317)) (node (lf 335889) (lf 756690504137375772) (lf 335889) (lf 335889)) (node (lf 16309215443) (lf 8265105220901695832128) (lf 16309215443) (lf 16309215443)) (node (lf 909417) (lf 107761669537806) (lf 909417) (lf 909417)))) (node (node (node (lf 1597587) (lf 3211535) (lf 118758262374436) (lf 1597587)) (node (lf 1269787) (lf 954862087988478004) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 864777995108745246) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 1098963531296833558) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92918464454789) (lf 3342663) (lf 8560118002699601379364) (lf 92918464454789)) (node (lf 88859811120682653817520134) (lf 6346382602065745772560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564831) (lf 6715398563727063498796) (lf 1564831) (lf 1564831)) (node (lf 12987084341976450695256) (lf 1108019659154571380) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 96216999387271) (lf 3506557) (lf 9002983993249698086980) (lf 96216999387271)) (node (lf 4094009381) (lf 774702704026288152) (lf 4094009381) (lf 4094009381)) (node (lf 15772246155) (lf 11677581358) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 8560262102494514708488) (lf 16040927463) (lf 16040927463))) (node (node (lf 30238247673875) (lf 819741998096760862) (lf 30238247673875) (lf 30238247673875)) (node (lf 64324987412501) (lf 7527055294175667142684) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 15033172046) (lf 119311307530437) (lf 119311307530437)) (node (lf 64329148440629) (lf 9445480641351349747726) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 108863999754296) (lf 13221568645)) (node (lf 990895282651873428) (lf 105558351306816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 123155906297886) (lf 516157) (lf 516157)) (node (lf 778315) (lf 16509747227) (lf 778315) (lf 778315))) (node (node (lf 11476787339) (lf 3424597) (lf 9003074047650059616292) (lf 11476787339)) (node (lf 2751782949) (lf 6420241635954756255760) (lf 2751782949) (lf 2751782949)) (node (lf 680003) (lf 7084369473998944649260) (lf 680003) (lf 680003)) (node (lf 942147) (lf 6051198663690790535176) (lf 942147) (lf 942147))) (node (node (lf 9731956877) (lf 107212047974416) (lf 8707908146763358076998) (lf 9731956877)) (node (lf 3154468903) (lf 8264952076524132401176) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 963869282075787316) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542568) (lf 78074720927756) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 118208171548823) (lf 783718705078321192) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025317) (lf 7527136358968959959068) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 1062934733338279944) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 118757188632596) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 129755660517446) (lf 2617434119)) (node (lf 8191210140077751713934) (lf 1008918473160097859) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 7084360464600666636328) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1153012774474874918) (lf 6510321741) (lf 6510321741))) (node (node (lf 86321394720901) (lf 3318163) (lf 8781623047872106397734) (lf 86321394720901)) (node (lf 3825541129) (lf 116557896908816) (lf 3825541129) (lf 3825541129)) (node (lf 954875284410613892) (lf 11543363628) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8929278100447367282850) (lf 130851011411976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465171) (lf 918817891968114712) (lf 9445804941206451241048) (lf 29139004465171)) (node (lf 3154485265) (lf 10201186328) (lf 3154485265) (lf 3154485265)) (node (lf 12322920480632667160590) (lf 12214452278) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 9445471633052583362572) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551422750854) (lf 819749701120606252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 117658213859356) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 1098963530625744908) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753462083774) (lf 8707836061681529323540) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8707754997987748134934) (lf 1138821)) (node (lf 119307280507017) (lf 107214061240366) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515577) (lf 810734799580200990) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 747682760227078164) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 40134926016521) (lf 3522881) (lf 135255903092846) (lf 40134926016521)) (node (lf 99517413499013) (lf 15033172035) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 8265060171711282511912) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1153030366660919366) (lf 6376054863) (lf 6376054863))) (node (node (lf 43433863553039) (lf 3252619) (lf 9076770962947600744504) (lf 43433863553039)) (node (lf 1400875) (lf 86871619387416) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 918829986596061230) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 7969876220142187741192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339626117) (lf 954870333855924252) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 7895963154052764991516) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 639048) (lf 1744981) (lf 1744981)) (node (lf 1056877) (lf 129751902421006) (lf 1056877) (lf 1056877)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 140748495257636) (lf 1409359877)) (node (lf 1286299) (lf 1008913530995081268) (lf 1286299) (lf 1286299)) (node (lf 106115288719513) (lf 963857187447832606) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441764505) (lf 12349300792) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 684626317392527492) (lf 3375437) (lf 8781532974780047196196) (lf 684626317392527492)) (node (lf 127005338443943) (lf 85771570872336) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197744825) (lf 783720898397323308) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321433) (lf 8559919828922833928200) (lf 15101321433) (lf 15101321433))) (node (node (lf 6420178585566483398790) (lf 734170311808974864) (lf 9445777908613570691140) (lf 6420178585566483398790)) (node (lf 59926403915789) (lf 6641611576436974796824) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 123156980039726) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 9445705818034183798792) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650327059) (lf 89620801503262) (lf 30238650327059) (lf 30238650327059)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 698134917183275016) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 8781623034677966864398) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 135252279214136) (lf 11074183301)) (node (lf 34636696838159) (lf 12885426211) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 774711499716657192) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643))) (node (node (lf 1155085) (lf 3408215) (lf 8560118003799113007142) (lf 1155085)) (node (lf 3825541159) (lf 94567664025616) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 8781316786604770230280) (lf 1990885) (lf 1990885))) (node (node (lf 1204243) (lf 9664225296) (lf 8781713137456840015942) (lf 1204243)) (node (lf 25841409253391) (lf 8264961083723387158552) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611405) (lf 116560312827956) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 91268860657676) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488019) (lf 1008898686447255592) (lf 100615985488019) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 105563585773596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1153006725885853704) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711438234930348092) (lf 135249863294996) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 140750776959046) (lf 10134560903)) (node (lf 417827) (lf 116553870327875) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 8264952085320225423400) (lf 4094074909) (lf 4094074909)) (node (lf 761941) (lf 1107986673805738040) (lf 761941) (lf 761941))) (node (node (lf 112710479126669) (lf 3473761) (lf 9445777892120896274470) (lf 112710479126669)) (node (lf 101716168335525) (lf 6346382606463792283672) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 123156845821996) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 6125057697579801018376) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004465157) (lf 954846689523949592) (lf 9003074085033454960744) (lf 29139004465157)) (node (lf 385065) (lf 117657945423896) (lf 385065) (lf 385065)) (node (lf 15101173905) (lf 123157516910646) (lf 15101173905) (lf 15101173905)) (node (lf 130307833233580) (lf 8707754992490189996044) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 48929945346069) (lf 918828892922937388) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 7084306415907579953182) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 698140415144149006) (lf 135804653084887) (lf 135804653084887)) (node (lf 1056833) (lf 90170020102166) (lf 1056833) (lf 1056833))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 9002983967960930648086) (lf 1138823)) (node (lf 119309428007061) (lf 11677319203) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558569) (lf 7084369466302363254814) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603593) (lf 1062934734143586324) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 140753998184566) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 6346364587667236257808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 1008898681950814248) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 1071984265065775208) (lf 1843423) (lf 1843423))) (node (node (lf 25840603750407) (lf 3449251) (lf 8560181070686570725444) (lf 25840603750407)) (node (lf 11611234443) (lf 7084306412609045069848) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 11677532206) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 9002893888271801679880) (lf 7047274567) (lf 7047274567))) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308936883) (lf 6641602571436743295004) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 15033172040) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 140747018862606) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 118758396592166) (lf 2483134469)) (node (lf 1286173) (lf 100060793061411) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 7896125284738862252062) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627905638552) (lf 13288824902) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 756688309946753156) (lf 3490125) (lf 9002902910864219226148) (lf 756688309946753156)) (node (lf 127005875364007) (lf 7084261372214724771856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 95669054717996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821469) (lf 78074452492296) (lf 17248821469) (lf 17248821469))) (node (node (lf 783713206245908614) (lf 774708755769425936) (lf 9445804930211334963268) (lf 783713206245908614)) (node (lf 130303739076749) (lf 7822203197156533583896) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052438445024641036) (lf 8264961099116549947444) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577781927) (lf 9445777875628221857800) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 810733700068573212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307415701) (lf 10402988040) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 9076870019049658892302) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1105927) (lf 3260709) (lf 127556503011396) (lf 1105927)) (node (lf 10551960982613777399822) (lf 5235081283) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 8264916056523206393896) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1071946881670430756) (lf 1827019) (lf 1827019))) (node (node (lf 42334217805837) (lf 3211609) (lf 9076680881059448520742) (lf 42334217805837)) (node (lf 57728185999399) (lf 95667175669776) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926090784102505085681668) (lf 11543314476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 90169080578056) (lf 1990887) (lf 1990887))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 9445831952908610863174) (lf 12013707411)) (node (lf 131403384938639) (lf 8265006119719660945432) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 7527136373262611120182) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 127552744914956) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532423) (lf 783720896249823267) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 8265060165114212745244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 10403020812) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001663) (lf 8560027921910960783380) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 134154915053656) (lf 11208351879)) (node (lf 1466531) (lf 123158389325902) (lf 1466531) (lf 1466531)) (node (lf 499741) (lf 7896026211044618059816) (lf 499741) (lf 499741)) (node (lf 761885) (lf 1044942876092203076) (lf 761885) (lf 761885))) (node (node (lf 112711552835717) (lf 3162467) (lf 9445804913718660546598) (lf 112711552835717)) (node (lf 128105521160359) (lf 702645109585575960) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 98967723868206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 8781388844198808289288) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 10201096216) (lf 9445804952201567518828) (lf 86321931657363)) (node (lf 4362444841) (lf 7084261378811794538524) (lf 4362444841) (lf 4362444841)) (node (lf 1835152) (lf 7822338327135587500096) (lf 1835152) (lf 1835152)) (node (lf 1957999) (lf 9003074034455920082956) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 954857684640038947) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505339063) (lf 92369580261406) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 828747553117241358) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248813248) (lf 118757322850326) (lf 17248813248) (lf 17248813248))))) (node (node (node (node (lf 1204363) (lf 3195149) (lf 91270471270436) (lf 1204363)) (node (lf 972878684850667668) (lf 864790088998453300) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 8264961087021922041886) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 882790749182656534) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 84122371432583) (lf 3162439) (lf 8560036937906308562980) (lf 84122371432583)) (node (lf 30239724216359) (lf 684626313432203280) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 8265105207707556298792) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1071986464089030764) (lf 1826975) (lf 1826975))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 9445624786226239815748) (lf 81605370723237347941498886)) (node (lf 8633859947400709554314) (lf 92369177608216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 112161863598126) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 8707754990291166740488) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957683957892) (lf 774706001822973982) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 123158993305676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 7969741115451901263886) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 134151559610406) (lf 4630814725)) (node (lf 103914386137229) (lf 12214362166) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495992472) (lf 10603839518) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866671256) (lf 15838576667) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 80396297311661228071944203) (lf 3457359) (lf 9445705833427346587684) (lf 80396297311661228071944203)) (node (lf 8486285992611741450374) (lf 6715371526736136437776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 7822230229749414133804) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 8559928836122088685576) (lf 827427) (lf 827427))) (node (node (lf 1140973581) (lf 819744752043212816) (lf 8781623065464292442182) (lf 1140973581)) (node (lf 1062952877763674252) (lf 7084360455804573614104) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906480331) (lf 105565196386356) (lf 15906480331) (lf 15906480331)) (node (lf 13282128667113555558440) (lf 9003083039456151584776) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834835) (lf 10603749406) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 819740899323330588) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 882790748243132424) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 91269397528596) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 135253084520516) (lf 4764803079)) (node (lf 855771350710796430) (lf 1597512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466523) (lf 783718699374067752) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1062940781927301158) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787531) (lf 3440987) (lf 9002902911963730853926) (lf 112709673787531)) (node (lf 7046766629) (lf 105562780467216) (lf 7046766629) (lf 7046766629)) (node (lf 125908377247941) (lf 8265060173910305767468) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315))) (node (node (lf 14161436819) (lf 878300893584719896) (lf 9445777919608686968920) (lf 14161436819)) (node (lf 1071961176664260750) (lf 8265060162915189489688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 52232104501263) (lf 12214403126) (lf 52232104501263) (lf 52232104501263)) (node (lf 893035) (lf 140746884644876) (lf 893035) (lf 893035))) (node (node (lf 7895918115861830975622) (lf 810742501865848876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 1008892084881047580) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 891797947766325260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577847487) (lf 7969822183543728963604) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 130857453863016) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 1008922871206674499) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 864783492666884136) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1107993270875504708) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046280383705464964) (lf 3260777) (lf 9002893914660080746552) (lf 7527046280383705464964)) (node (lf 128104447385737) (lf 6198817661073102192664) (lf 128104447385737) (lf 128104447385737)) (node (lf 126457193447558) (lf 8264961095818015064110) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241477) (lf 8707610875103090622472) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670547) (lf 783715955829489692) (lf 117108525670547) (lf 117108525670547)) (node (lf 532525) (lf 6346436651858344083484) (lf 532525) (lf 532525)) (node (lf 5704933395) (lf 1008911876090347584) (lf 5704933395) (lf 5704933395)) (node (lf 131407344877742) (lf 8781325797102559870990) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10330573011789929414664) (lf 1008913530458210348) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135801968418967) (lf 94568603549726) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 1044920335231418382) (lf 135804653068487) (lf 135804653068487)) (node (lf 3219847) (lf 135249997512726) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 7305739397988488773654) (lf 548883)) (node (lf 101715094462613) (lf 810743601377476654) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 6715425577628246376478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 9932333076) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 40133852209157) (lf 3375425) (lf 134156257230956) (lf 40133852209157)) (node (lf 125905692598437) (lf 14362632278) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 963862685005971496) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1071965573368102982) (lf 6510338135) (lf 6510338135))) (node (node (lf 25839664226315) (lf 3482023) (lf 9076689898154307928120) (lf 25839664226315)) (node (lf 8560118005452542083208) (lf 7084261376612771282968) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 7896071250339426730030) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 8560117987306438590472) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 918841536836894748) (lf 99516071190661) (lf 99516071190661)) (node (lf 532497) (lf 7527028272577902870556) (lf 532497) (lf 532497)) (node (lf 14430134419) (lf 117660629778496) (lf 14430134419) (lf 14430134419)) (node (lf 1056879) (lf 108861181181966) (lf 1056879) (lf 1056879)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 127554355527716) (lf 7158066364012550996100)) (node (lf 237595) (lf 963869287243235380) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 7822284265248361283614) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792317210438565912) (lf 1153006726825377814) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 92919001325701) (lf 3375433) (lf 8707691955289546227748) (lf 92919001325701)) (node (lf 88859811120685952352403462) (lf 6641530507245635469328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 1585337444088922204) (lf 1153055655428358260) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 96217938927759) (lf 3539325) (lf 9445705851019532632132) (lf 96217938927759)) (node (lf 3020201997) (lf 7822194189957278826520) (lf 3020201997) (lf 3020201997)) (node (lf 1053954476615417994) (lf 7896161322331974303790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 8707836055084459556872) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650343447) (lf 864777994370547742) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638464533) (lf 7822203199355556839452) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 117661971955796) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852433461) (lf 9445561706144642564110) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 118759604551736) (lf 10000375941)) (node (lf 990895282651873420) (lf 954868679756505152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516147) (lf 6420241649148895789096) (lf 516147) (lf 516147)) (node (lf 680011) (lf 16510050422) (lf 680011) (lf 680011))) (node (node (lf 13624270987) (lf 3473749) (lf 9445795905419894161444) (lf 13624270987)) (node (lf 31338833174565) (lf 7084324422609508073488) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 6124985639985762959368) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731956873) (lf 954842291477438480) (lf 8781695123058330501190) (lf 9731956873)) (node (lf 3154436111) (lf 98966247473176) (lf 3154436111) (lf 3154436111)) (node (lf 14832738501) (lf 1008905279020580916) (lf 14832738501) (lf 14832738501)) (node (lf 15638249640) (lf 82472767504396) (lf 15638249640) (lf 15638249640))) (node (node (lf 100615582834823) (lf 819747494782369827) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025301) (lf 864776895597117468) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 1071941932593037320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 127553281785876) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764917767) (lf 3162411) (lf 130855172161606) (lf 4764917767)) (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 810740296735686696) (lf 4362575901) (lf 4362575901)) (node (lf 794717) (lf 891813891691561016) (lf 794717) (lf 794717))) (node (node (lf 95117487743109) (lf 3375457) (lf 9445705834526858215462) (lf 95117487743109)) (node (lf 7046897705) (lf 117657408552976) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878448541828) (lf 116559775957036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 83568118489112) (lf 9445831962804215513176) (lf 29139004497941)) (node (lf 385069) (lf 8265096191712208519192) (lf 385069) (lf 385069)) (node (lf 12322920488879339945998) (lf 116560447045686) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130307900154029) (lf 7231871351402665394188) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1253401) (lf 864785697394393132) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 123155772080156) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 1107970729880502284) (lf 135804250415315) (lf 135804250415315)) (node (lf 135255903944894) (lf 9002983966861419020308) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 9445624760937472376854) (lf 1204357)) (node (lf 119309428007063) (lf 918841538044854318) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558581) (lf 7822230222052832739358) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 882790749048438804) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40134926082057) (lf 3547567) (lf 140753461313646) (lf 40134926082057)) (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 112161460944936) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1044953871208480856) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603750411) (lf 3277175) (lf 8707908139066776682552) (lf 25840603750411)) (node (lf 3154485291) (lf 6420223625954293252120) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 954858784151896110) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670533) (lf 963856087936163868) (lf 117108525670533) (lf 117108525670533)) (node (lf 92487031301390908245950482) (lf 8264898035527627112476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369477) (lf 963886874261880904) (lf 48933972369477) (lf 48933972369477)) (node (lf 1056873) (lf 130851414065166) (lf 1056873) (lf 1056873)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 101166210285606) (lf 2483101701)) (node (lf 1302683) (lf 12080930868) (lf 1302683) (lf 1302683)) (node (lf 101717107875993) (lf 10603790366) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509721) (lf 13153894427) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 756683911430455428) (lf 3391821) (lf 7969885242734605287460) (lf 756683911430455428)) (node (lf 100616656707719) (lf 6198817656675055681552) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728441) (lf 7822203208151649861676) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821471) (lf 8707493781512778776584) (lf 17248821471) (lf 17248821471))) (node (node (lf 711647915559436422) (lf 711647910458277904) (lf 8781713136357328388164) (lf 711647915559436422)) (node (lf 90673421238057828838834188) (lf 6715398552731947221016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 7084369478396991160372) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911047) (lf 8707908112678497615880) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836371475) (lf 86866653634590) (lf 47830836371475) (lf 47830836371475)) (node (lf 93089501971846011145191444) (lf 6715425576528734748700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007239381) (lf 698136016694919176) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706416615636) (lf 9445705821332718682126) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 140749837434936) (lf 13221666949)) (node (lf 10551816850382935736334) (lf 12886237248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 7527046293573482151976) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 891802896575283236) (lf 1810635) (lf 1810635))) (node (node (lf 24740957921293) (lf 3424599) (lf 9445561719338782097446) (lf 24740957921293)) (node (lf 2751782921) (lf 6715398548333900709904) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 9445399573259522048008) (lf 1876163) (lf 1876163))) (node (node (lf 1543675923) (lf 13087408144) (lf 9003074066341757288518) (lf 1543675923)) (node (lf 61026049777679) (lf 100065759117336) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 8265105214304626065460) (lf 14832738445) (lf 14832738445)) (node (lf 15906726091) (lf 101164465455116) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532435) (lf 1008913530189774888) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 954848888547246108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 698136016963354636) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711438234393477180) (lf 140747421515796) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 127557845188696) (lf 11208302727)) (node (lf 1351843) (lf 117653516173347) (lf 1351843) (lf 1351843)) (node (lf 499765) (lf 98967321215016) (lf 499765) (lf 499765)) (node (lf 6241820701) (lf 1153022670079524920) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552868493) (lf 3490145) (lf 8781713119864653971494) (lf 112711552868493)) (node (lf 92919941079177) (lf 6420169582758764707864) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834058006599) (lf 810743595270570030) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 7305649318299359805448) (lf 7315693637) (lf 7315693637))) (node (node (lf 46731190509573) (lf 963853888912908312) (lf 9445795942803289505896) (lf 46731190509573)) (node (lf 4362461201) (lf 123155503644696) (lf 4362461201) (lf 4362461201)) (node (lf 1835212) (lf 105558351347776) (lf 1835212) (lf 1835212)) (node (lf 1067481769849749676) (lf 8707836057283482812428) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759301641) (lf 918841537910636588) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107957911) (lf 7527028273677414498334) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 10403037198) (lf 122610110881943) (lf 122610110881943)) (node (lf 8657838145) (lf 91269531746326) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 9445705825730765193238) (lf 1204359)) (node (lf 119309428007049) (lf 11678277678) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558553) (lf 819741998432305182) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 1071941933398343700) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 6789149506826970382372) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 6420151563962208682000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 11274928168) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1099005862830047336) (lf 15101321375) (lf 15101321375))) (node (node (lf 43432789794823) (lf 3187075) (lf 8707755023276515573828) (lf 43432789794823)) (node (lf 15772000427) (lf 756688305114120216) (lf 15772000427) (lf 15772000427)) (node (lf 12101460469257547055112) (lf 918829986730311726) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274535) (lf 9445615746041636225032) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822122132367603810436) (lf 756694358199435294) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 6715389547731715719196) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 13690847308) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 127554489745446) (lf 4630618117)) (node (lf 10478164998020038606868) (lf 954863182198366262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288604825) (lf 8265060166213724373022) (lf 106115288604825) (lf 106115288604825)) (node (lf 1008925627905638552) (lf 14496235547) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1138699) (lf 3539277) (lf 8560262117887677497380) (lf 1138699)) (node (lf 127005338427527) (lf 86871082516496) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922748) (lf 7084360466799689891884) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821465) (lf 6051171642093026263048) (lf 17248821465) (lf 17248821465))) (node (node (lf 783713206178758790) (lf 783715955024183312) (lf 9445831951809099235396) (lf 783713206178758790)) (node (lf 846771849111306380) (lf 8264925054926368129048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153036) (lf 100067638165556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15503777959) (lf 8781713103371979554824) (lf 15503777959) (lf 15503777959))) (node (node (lf 84022336846697872777953286) (lf 1008895937332641822) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 8264952078723155656732) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 738675560167014408) (lf 134704738771093) (lf 134704738771093)) (node (lf 134705476960436) (lf 9445804900524521013262) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 129755526299716) (lf 1006706695)) (node (lf 86441664369572064459407374) (lf 117653516124227) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 94569274638376) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 882796796832153638) (lf 1826971) (lf 1826971))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 7969885243834116915238) (lf 81000834017446539126980612)) (node (lf 57727112241161) (lf 7822230214356251344912) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 918828887218683948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 91268592222216) (lf 1892547) (lf 1892547))) (node (node (lf 14161191059) (lf 878296495538143256) (lf 9445840960107865620550) (lf 14161191059)) (node (lf 855780147877691534) (lf 105563317338136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 8265006136212335362102) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 129751768203276) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 112160655638556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 738675560435449868) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248936159) (lf 8707601874500905631764) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 135254426697816) (lf 13355835527)) (node (lf 1351717) (lf 1335374) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 8264961092519480180776) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1062957274601717828) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552966797) (lf 3260771) (lf 7305793459875714990136) (lf 112711552966797)) (node (lf 128104447402121) (lf 702645109988229144) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 7084369475098456277038) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 9002749773083725561864) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 878288799225069596) (lf 9445831973799331790956) (lf 99516071190675)) (node (lf 3020234769) (lf 7822131141761518780444) (lf 3020234769) (lf 3020234769)) (node (lf 15034056848) (lf 8265060184905422045248) (lf 15034056848) (lf 15034056848)) (node (lf 7449731119) (lf 9445795892225754628108) (lf 7449731119) (lf 7449731119))) (node (node (lf 48929945329673) (lf 954857684640227372) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 882790748645785614) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 127553416003606) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335435) (lf 3244301) (lf 101166076067876) (lf 1335435)) (node (lf 7969822186296669536392) (lf 107214463893556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 100066161770526) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332425) (lf 891797948437413910) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 92918464454791) (lf 3211591) (lf 8707610890496253411364) (lf 92918464454791)) (node (lf 88858040197222780681601030) (lf 7822104113566684741648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564855) (lf 117659019165736) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 1099008061853302892) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365067) (lf 3416479) (lf 8560262135479863541828) (lf 87420906365067)) (node (lf 1417261) (lf 6420241640352802766872) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 954858784151945262) (lf 5302214667) (lf 5302214667)) (node (lf 7986798663) (lf 8781541966586139164680) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309060) (lf 878296495940796446) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 14227767374) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1108019665060905138) (lf 8560036925811680657422) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 135251071254566) (lf 9463472261)) (node (lf 121506572181645) (lf 107215269199936) (lf 121506572181645) (lf 121506572181645)) (node (lf 833265998702641304) (lf 116558836432926) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778333) (lf 15838961772) (lf 778333) (lf 778333))) (node (node (lf 9597722763) (lf 3490127) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 7896017206044386557996) (lf 565315) (lf 565315)) (node (lf 942183) (lf 8707502788712033533960) (lf 942183) (lf 942183))) (node (node (lf 1140973577) (lf 864780748316999696) (lf 9002983994349209714758) (lf 1140973577)) (node (lf 8707709974640019669132) (lf 810731500642664472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 954862082686779444) (lf 13758980237) (lf 13758980237)) (node (lf 15638249700) (lf 9445804897225986129928) (lf 15638249700) (lf 15638249700))) (node (node (lf 118207768879251) (lf 774711497837576227) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 7822239228152575868956) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 891797947497889800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880279) (lf 101165002326036) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 140750642741316) (lf 1543626759)) (node (lf 999886538786652302) (lf 112155421147203) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1400987) (lf 8264925063722461151272) (lf 1400987) (lf 1400987)) (node (lf 999920077649821850) (lf 1071947981182058534) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 95118293049483) (lf 3473755) (lf 9445624769733565399078) (lf 95118293049483)) (node (lf 31338833158153) (lf 9664266256) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 112161729380396) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 118756383326216) (lf 1925283) (lf 1925283))) (node (node (lf 7748434236364146507923) (lf 819744752580083736) (lf 8781713147352444665944) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 112160387203096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 8265060179407863906358) (lf 61028197523471) (lf 61028197523471)) (node (lf 893005) (lf 7231862344203410636812) (lf 893005) (lf 893005))) (node (node (lf 7896026205551489900690) (lf 810742495423397932) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 10469621788) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 1044920335097200652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753999085790) (lf 8560117993903508357140) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 134155988795496) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 1008922877850550356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058205) (lf 7822284270745919422504) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 1153029267149291588) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582794) (lf 3309929) (lf 9445615772429915291704) (lf 7527046286980976582794)) (node (lf 128105521160329) (lf 6346391613663047041048) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575395639430) (lf 100067235512366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 9002758780282980319240) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 878297595318222876) (lf 117110136283283) (lf 117110136283283)) (node (lf 368657) (lf 6420223628153316507676) (lf 368657) (lf 368657)) (node (lf 14430150867) (lf 12885540928) (lf 14430150867) (lf 14430150867)) (node (lf 7449976937) (lf 90169483231246) (lf 7449976937) (lf 7449976937))) (node (node (lf 10330573028832560988180) (lf 11543085091) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1062934733740933134) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 140747555733526) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c00b81dea61f106c983530da61a4c3c81382df20914c3e17182eb203d4c367708ed905c23b52985d093205a0eb47e7530984de01241484b49883e104420d8b48a60f2d1c2108d3c8f6f054c0ca47b38f6e1b343d94773803a03848db47718ee61b2c3b848699246241c43453058e2a1cf2981c70b05314c062d6865ea5ff02fc07c52fd8f2a1ec21fac7950e0e1ec2131c453089a1a5c13143f187ea0fc423042c1893a128416052fb960e2c0c2078b04a5f3126c20052f78dc6009a97ac15303b909f61338035065a09f2979c15303354bc605f80fca5df4784230879b07394aae22592ab1235473611791cd0cbd4b9e0be92e6a5db09c439a82c0a5d7125491552e988a2115c25b4875922a21d2973c67f22f9091e1168246a5cb02fc07d52e3846608b407d52e18b021e7a484c91912114b7e05f812ea5bb09cc18a8026a57b017495e52dba31e10dc0ca52d987be0a9296bc49509614b5639184f3898213ca969c4c100d213d2968c05b00d23c82967c8551217240448552cd87221182965c45308be0cda964c04f032d4b1e13887310dc94b1609a880ea5870254428c85125832464408486b921a21aa95fc13511f14af626084f32577025495cc89d122e203a95bc017003a04ba95ac31306ad4ace2ce92b19242231648a88c4a55f131c02284e8a55b1c943a052ab925221f248ec26724120a02402c91d100a23a435244d7897e135a954c91711394a9e9539037058a409a953c2dd05a24072952c26704f94a8e03680aca5430d5c3be529f85561df294ec7250e7d4a6e40f8852a5331df41898460a52f0e9c376803904fd4a56375850f0e794a4e211885b122e21da948c153032d4a3e252826082071a7425287e481ff03fc0068102a35f12748d7528d8d321f1c3f1528b8452123c0d38252a51308a4248811904a94a1e23987650f9d4a1647788f1111509861178260a5071a543f984bb89321f920cfc807109106660cc800f033d12e613780430e120f1417c8296816b12ec22684b8816702d400580b28ffb013c27247fb80121ff43fd52818ea6149a280c07b0a0120de48a88368a03132430187330a0149fe25187e6a4fb1bf4271527b84e20fdc17a82bea4f31bb413e524f8992493a93bc49f0fc116e62d585b90cbd49d637d8740a4e71e541fd87c8a4e30e64230526f8722100a936d25510f149ae00e81dca4d3245c47c5267a3062f5c0698ba0a4cb054c0f0487b920221ea27dc4c909f5498e263826f00a2009a930c57f0cbd497e92c873ca4bb0c4c19b482b923220aa92dce010cbd496692a88faa4af1c2c02884e69133239444c48d591aa495648c8850a4a71e543e44b11881e2c4227dc5f309f549463949246a49f17cc27f524d82aa1182925c04d0796066a42cc5f10f91200e4018858819708cc06548d79202235a907c0c7025d21169078844a493132427d5247899213f2922c72f24871cdc1ac523b899248ea406c84d0d4e20344795231a4622112920c809109548fe90c891aa47b0b0439887350fcd48ee39b84fca4731cd415f523784e20b0291ac15303b5461633d9184a467120412248b9917248c649488e6a45f063c0be8026a45b05e40c48026a4570c4c1ae42458cfe0912914c67d0b81489e2648500a44b48443535223886e47a2910c4c90e6e1402906c22d2419487e13887370581487623d84b6a43715fc2e3481f921a207a905c22d2415486649488b8912f05cc44b882d920220b290bc7950f5d485648c8892a4271cdc15f48cb9252232a45ec7f911d1202640488bca4234674474520f9252246a403c807119d4836340920b88f6091a904c89911ca215a903c47923bd48163148893123223528c3c681230d480e43789151079480618991d2a3ff224c48c88faa3fb08bc119812ea3f71d343b651f990de245449051f7a0f61e0483e51f586260d628f9c7270e7d47c61898769050e0ce23a4c6fb0f621b5439f47478e8e1b243a451ef901624928f6c0cd23d71d6c8ef4905901224128e1c471238547a623c84b0a3cf10dc25851e5886646328f1c0f3048d4786139827508c1477e189833ca3bb148c32f51db88a20d628ecc21b077208828ebc06b015e003409751d580e604ba433d1bb095520ee44487f9923e20ea188c7f910ce0c428e9c28323a311f419b51cf8256098a8e6c15b04c1251626584cd0cbd250e4a28943004d472e2bd85dca39303d4146833ea38f0edc8df51c582c21e842e151c38cea1d843e751c1872246fe189847d08c146f61138675046d46ee8ce8888a37311fc0c1917ca36f091c121847f033546d62178220a36719d43e651b18316088a8d7c22f038609828d6c6fb0e7d46ae38384e8a353213c09ac91710b504ce099801502692236406888c91eb1fe447a86c6a34f02840e38220a34b054c01351a3845e098a8d0c57f0b8546262b69188a33f0e1c6b8519d923e24728cdc06b025d46664439197925221128c4cadf070e46228cac0cd0679464e258844f080546463208566a31f10c48c6c4770961462e23e8338a3131fcc6b85187845a03dc8c2c481048d2106344868b1879202e4058840a307460c66f80d11599460e06780d515c1460634486a6848b08b40c28244a2ff1b6c369822f04c207140e187c8a2fb08b4122517b844e19a423382368d5708a4345848b04a51aa6355863f0d51) (ReplayFast.packedGroup 6 0x130499648e380d24e82470c4a7261d237e1339278846f089c11b424f8452093a12ac22904a9237634091e28503099c140427b84ce09ea13fc26704fd08e611382388477089c11d44d5897e135226dc4bf09b5095e114825684a708a4129425184520942153c269054d0a7e134829e89eb130427a42a384d20a8a150c2690541236e25091ce911f143c9994151911e0542426c88f1099210e447884290db23c443648bf91e223ba45ac8f1117d221647888b4902f221440b480191ca2002451c8e5114520ce47288329043239441040bd920e02f2459c907116522ae48388aa90df24544374829923e20a23ffc91f0ffd22be48f88ae90ff24a443f4873925221ca46cc901121d0e3e48c838e903b246440e47f7922e1fda363c8f70d8d1926471864891072374324488191be192243fc8d90c9121b647086489053236c324444b9106112a40cc88108951ffe43f844a871f21b41c741519052054205ec819017900263ff80088fef1fdc00448019002002299fc701267d4fb636d876ca72b08b49ca53eb8e5e13e29d2c06327494c6e10b931aa6b301a49ac4409899210229b9c50b26e50f5e26483d6858309c4160530384de4c0a13ec6f104f94b5603492d4a503132c94052898d224a2294bc2e1252d1ff626387fca7d312548f444fb80f613ea93ec4c724f9493e03d924ea30b08b48c2415f8462057a18ec27306390af613882bc857709c415d45278996149a120c22d0481090e1168242849308b4124429984de0a6214bc26f052d0a4e1378292852b09bc14a42b984e20ae2272c4c709c913ae26384ea873b09d41ce458b899a162a148c26f0521097e117825e84cb08bc132425d845e09728d9c4752365139e26384e689c7131c271523980f248e293dc07924f54a3624f928ca43f01f490f5257898e495a9f3c54b09cd4f9622d845708054ed62bf8604a63f06ec01352bf823e009a8ffc50f23fd0d0633f819a854b1c5c13492bf05490cee19d845106814c760328269276a4c7498f533380764cca9f1c07124d31cbc923485b8e2a216c93493048aab1c0c2aa51c1893647029eec15327b94f861cf819aa7bf23a4351489d80de0bcc9b5485b84d2130442d889d054a13d41ec85cb03c14f761ff81e087db0fb423051ff80764a548ff9332a5270b5494952bfa57e1cf29edc00d026148e613883ff24714f663759304a7af09c41fc873505751dce3408772a6d709c49b553178e664c5a9eac8e91187247c46153d3873e05ca999c4bf0dd64cca9e1c4c127854f4603e9220a603055c32f45bb8b764c029e7c269069e0a8a26cc4bf09b14f36374873ca79709a415253c9827602529e3c701242d484e1389212a78b00b40fb8096a787173c27a534184d24d02467c649119e245446e521387ee484a9e0c71726a94efe061865ea77b01dc91353bb828202529b5c73526d54ee63a7865ea76f1d343b553b5829e07b40dc53ab84224eaa9d9d2c501214dd62fe9374a70301ec9c045a98b52197a9d8c67d0b854ebe39484fd899201c427e53ad8c3e2da2411c91710454eae02080b0a6b71bf42da935a90fb24a443e844aa7531ca498a53a788fa0f529aac269059e4d529ccc5cf27314e9638d855f09e54e8e36d877ca7331304169872327324e861ee9358a73f084c9cec04101594e6e24c918e91a7227448b88d30c51244e138921290cb1ef448988648b93081405845c58b8a19342e444e9898e13a29ccc5ef09e94e5e08e882711414e5633f8242a7271d049c8c6cb0ef94e3e3938740a71b196432a8604a717116c1ab538988a20d5a9c3c72b05ee4dba417c917105d1af635e86bb07ba0a922aac4c70096155296cc26925b14e161e38198a707053c0dc53818e52493a9bfc5830cbd4df636b86d9004d4dee1f78460a6f30d0c098537789820f9c99693590bdf17bc45145558aae139a2a1c5550a86197a9bac5f70cbd4dce02e871e9227221448942bf84e20afa9b8c72926df1bf43a2536d803a040296cc72125b1026e3a6876e8133128c23040018132000404d536b87f20afa9b4c4bf006213629b3c74d0ef949961039264a6cb1c943be5363a67e0c4c8e987b2a6b7131c9ad52c18ff2211a449d2c111254d8611e819ca6bf00c499e535d84d21c841f382a4a6b7013c274535984d21c8c152527b8e5649ea9abc4a915b94d561a382a2a6a70d0c09b471f89821c7c2e684f4a6a312949a7c69d04c14d3647f873ca5270f741d5929326514d2e005801b0e0e16cc27453498b6a065a9a3d215113d4d163e4872d250517be47288628bd317bc2f4865ea6871cf495488f8a6830d24151533f8eda1b6c3d7533d897e1bcc2ca84d88c1b1de4372460b8c16194c306533b80fa48ea99cc62d266f15fc30453358f2a1c1c37253338b2e1362998c7070b664aba8d5c4c723554cbe1f39328a65b1c7c2eb84f4902b4c1402e88ff012e13fe472881488131ccc03884fe880f101c22a8408a65700fc0a192f0a52f099c94b532984d24c7a993c49923c94c9608d890d90be209e4868826a647003c00581daa643002c0ee531f8e2e019415244f9899213e298ec86110632404418531b85fe02ca1ebc07709f90f4e1eb844f07a5484e03e9212a633071434d8608a62f17c427c53158dfa1cfa989c64b2623127c3f141e383c63efc0fb904683c707d40fd8fc483bf)) (q (ReplayFast.packedGroup 6 0x1d7c2995579a30a45f402380df02ea009aabbc2150d7155d61c6953d88de54f43e655738e0e139aab8c07506b9559e2409566aadf160c0af556d856655ae0928356aad3210c46455678cf6540aab2c0eb04820cf419b81812ac1558e19b95618e0a0a5aaafc4750cea1d6c3e7555d83060f42aadc283079d556623c9528aaaf15fc30355558f420f42aa9c0eb04815546349862f0d71553e28e8566aa9b062c1e8554b878e1ecaaa4d2410acd551e34b91aeaa3b1284a8e55458e6613e2aa1c4792a6121c623787a702e20ecc438886f1016248411d87d1019a1d6c19e554182ce08daa9fd2c1046d54f68fc83b2aa770f54a9cc45b067154de258953588ae0ce2a99c0cd047554c624c87f3096d54be0b085c0a7474d1439693a2aa5b06448be541988ee5062a95c8c50b3954a624a84b6aa4f12541ae45a78b4e197aa92c67b27cd548e1c6887caa1f1a4ca87552188d619ac06a951f82e208eaa8ec1272479546e31895198cee1ae2a8bc437016954563f9951389324872a88c5372a1608eaa87c62b0d71543639582baaa1722cc41f55098e6613f2442c8851249541e3848292aa0b149c32f550381d6091a41ac7f91069540638194ff866e53f618b876aa9f7013c99654f98e021ec436d876aa31b124c212918ca9ef013414854f58fe602d2a79c2a906ad53c62158746a9df20242b154ed8dfe0a4aa75c67b241553a633d8246a9cf01ec92454e5892610b425a52b980b6142c3918097257213d2a71c6f728c52a4e54e8a9702322a4aa70c6ff29bf010c14a513185b2518a40cd47b075249b228fc6fb0dfa44c21f2c057027e02421f1c1f528be21440004325808e0674116823f0cbd02f613384c11022203c92a813525524a949ac84f309ea0c9419083e507c606c440c87fb0a3e02f2a6ec77d0d961cfa8d2c0732349536e39182a2a9b3518c0a092c2a9af0dc459c54d589fe0002a69c1550739534603a942ea49716dc92554cf805e050496194a4a99b50bc1aa81d7026d532e0fd94c982820002a63c6950fc5531603b9268985b166c61654c3a42a016c13480310dd61fec26c84d70a3e19ac2b394c190122202a16c075285952fe38b873ca97b1c5c94a54bb808e4d840ce91e124f152e623d84b0a96f203c09a8900a96b1b549d1427b874e09eaa4dc70b293552ce428827ea9130134a4453e18dee4f82a58c69b234552be0058296a6c3011c9b054ad80f20fdc15f54ab809a1c241e58296a95323342ec54a780961392a52c6ed28c5528e24991e4a943030c940549f8eaa0c72a4ec031012d4f2601580572791526e02884e8a93317ac2f2865ea92f14ec32f534d89fe4d32a4ac6eb291d524e2da87fca9231bf4487544580a251122dec04f0b79243e025890ea91f136426b866b0af6523629b88b31101522e37a9462a88b0bc4a2253418e3a4d02a44c2fb0dfe521e1e18296a90b01f492854838e3a23daa3dc3a928f5520603d9250a8ff1bdc26b547d8e520f5aa3dc6f504fd51e62908758a8ef0e44202526da4da108aa3ac82d10c151ce04a92c505451d163948744a8e31cac3a2546f80f25112a36c737057951ae03780b0a8d31fdc40d80d6a547083495154678a5215baa32c06b028602fc9bc5463806a0c9c952546187ba31e2a2fc03b074e09faa2ec06507ba4f2aa2dc8c5110551663848296a8af192c30454558d92491aa29c47d23bd51460df815e98b70b441a38c5aa89f01b410580b0a89b12548c7544b807a1bdca2483a71136200c13f54498b2e1362a23c0430675511639586ff28870afc15e829723820a52a20c70b052d50fe23c84b1287b115c19e543b808a02baa1cc70b052950de0218290a4bf4a5c376925e98eb103420383dd18e950d60c1847f0d0245f29f0c03d09b209fc2c693e0a8671c5c16b82a2a78b016c16b93c4a7f704d49bc9359003a4fea9bcc72300d204d49bc82a2a8632b9c574861315c950be1aa8731246d4afe0a992bf25e950b61aa91ce8b6316243cd815e8b5316c42d453c380ce4f0aa15c42d096150a624984b2a84f1a94a12c82911d14e5e03193a506964e5aa11c3910799508618d86e48f7b17443de541f8da61daaa0ec0c10639506e16688e2a833126425b5417892e12daa0ac6530b81504e392940ea8231a049f3540f8df21d02a06c49f08c1502e3fc917aa813114412343ef87de0782a03c72f244d501633b85c0a6871c5427986eb2685500e25294018d3a468a9ffc8f926094ff63a688f0a7f70f640f04d5b82fe057a616c6f309b1305e60b8c2d034e356a60bc1ab0352305a9fcc1ab09e94fde1a382a2a7eb0bdc05853f3889a102a9f8c04527df1bf4273490d868e24329f3c47b22f94f7624b825ca66b0f7499a50a58726057a84ec2f700de02ba84bd09d214a0b4484b53c18d2e097a2dec5bd23554e860389248925301c449453998a46032a9bbce4f0cbd4d8e4008862a6ab01841a3871705454cd696a85ef8bde4d62999c6f90e7d4cb638184e6a61f126c201527981b2009a91ec6972345478e33d8242921b047448682a2a13b0b9c166909ca39f1cc415e51b7905a0022494c729244d247e38093628c1b1cb430648158a1a205248cc22d236d245e0349398922b09c491e490f898e4f9a483c07927b9240602b93c091ef016c9aa46bd80ca1af2478c4c7266923be034937691cb) (q (ReplayFast.packedGroup 6 0x3a7c392865d0ca2337c98a85589d3f1c9429893151c993a76119822f1d270d5409b4e5d8b360eb465e4e5387ee4c8a70ac68b2be93786950814a941f01640f4938293b308cc1178e9e9387058c400499f8f0239024bfc45308be0cf4118823313b2270c137926313da009c4cf897f06561e046f1497f8ca219742ac845f045a11646f08e9d1c2a0d6472e8349141e03544bf4e1585e21e14749499f9c7e114c22f833d0ca2197411982311386498c2ac826f004e09dc4ec84592c5e0d644cf49c393b2114c22f833d046211641198e152c56270c1ac8271140a009a4e1d62b046208ccb16963d133e3a7472983491cba09c401386d72c6a0af474982c31385267eb168233045e04dc11882332c6609c401384c7133d58f6b168233045e378c1a581371b9d58aeb1e962b1bc138564ec845308be0cf432e823108b219441198559098e009c1388359254258ccb16963d1c2a3782b1ec3270656394ab19d63306960d1c72f56338cba195c328865b1be60d2492d52a1846608bc09b4e159bb2373c6eb8347065258b24f6c231046638524ecc9d908a6117c19e9633046208cc4f683290656375c13780270d9e0a54161832b0992377411982310652375c9318ddb1bb24a8403487231bfe36b401885072c754a8636e86d708be1164950563b846608bc09b91fd068604e4a394e15852a09bc367802693db114c22f833d13b23854328865d0ab21d7c4f6563788ce27ce24584aa93db08c411989ed13de009a4cfc22f13e627bc4cf81191bee14c46e74e859d0a0b1416d8db89d0b392c1678db69cef39dc16e82d11c9539de72882c51cb53856229845f067a08cc11884c7004e58cc73b8e150db21b4416182dd058a1d0c72d4e77846608c49318e289c2b08cc11884c7004e270436f86d924c611646e283051bfe58743be4dff828e47f26e2c6d90da21cfa4ecc45308be0cf4b1982310466378472e89d9004e09bc36886d91ca60b149238e851b8a217492a94a50e7e3a4a6e2c233045e1c8c0348dfe93b3114c22f833d2c6639746f08775046608bc26384c91cee3a1401b872300d2276472983270dee0b149528e15109d276672e84c91d0a01a439184c71cee00dc3678233045e0a5414c82c313b23a4c17e8dc50282141c04a880f1c2b04d46ffd3f705464d4c6ff49d9858639742648e8500d21c8c2638e77006e117c112822d08b214143758e152c6e226445184d909ae13cc27a866b0a5615ec34688291176159c082834706ae25fc06a89d8ac6f01a43918233045e218c9aa82a31bfe0d0c74fc147025938562638e7709923a1428287390586397403480371b8a0c240a083c3078a025470a8e9f102248546165633846208cc1388027098e132436796331bc239dc74280372c6e394c14a82c305de0bc46e28e930282144cb1cc05d0e2a1bac9a68094ac6f1b3c39883272c6a3a4c4e1963185861d0a4e1c4c71cee1bdc193803709923a144e182f71b8a141cb18563589923a142638e770a0a27aab19c6510cba131c2ac962f0ca21974263855906521d7c4f7563180ba5362b17c6cf098e58bc19589ef0a62393414a82f10f1639d2b17cdd7052a0bc43c58ddeac5b08c411989d913ae009ab15c3291bad58a6119822f00020f9409c812f1b9d234e0d482508e3f1734469871e85270f14149562781aa08e2b12c2a9085e0c22b11c61f15bd588638187010b7d587e3a9865eac3b09cc1388356ac3719fc063865eac3319a4aa05617839e075401356158c16183c2bf863cac270c641ae56118cca14dab07c49d0d36075c13047b58daa1b243da560d893a070c12e560b8d36071412f56098ac6581e40488d0ac0b1a6c0e28260ac0712740e9825cac0319a4af888bd0d4957fe34495fd8cd257c4afdc8bd0d4d57e691886a8abef196432a8608abeb0954af9d2310d49577e31695deabe311c40678238abdf0abc20355818fda5602af6c74f0a4d57ae2bd86170b4157a60c183d2aad7114422682ab2ad5427e77990bf05ae427aaf3c2ab06010d7e34c87e286b70d7c22b835aabcb06149ca55b788fe56da943c665100a4a1aaf1c57b10fd57861548406ab0356043e755bb8f8e56eaaefc1850b815776335948cabb7126caecc2a927cb4f941ac458f8b1e21faaebd5812b29575637f8298aba7128c3f255d18cf646e2ae7c0ed0485573624c87f32b7d572e0668240ab931e9c1d955c7893212c2ae2c58702bd570e24a91e6ab8311eca1555778d72193430444b58cf611ec8be84990fe61a54abb84b4ab7f11dc21984b4ab7b01d415c5599ab322482addc1cb080956e634a86b8ab6f060c120555582c25552adac49523c9548623895210f4e210c493959eab6719c43e755b182ae56be3cc858aab5b0fdc03c9234ab5711dc25a55a988ee54a2ad3c70505250e8e1d1823aa3f347e41d8550f8cee543aad2c2a906b1568e228844d089e0aa41ac87d308055686076920cab3f1d9433887d0ab3b19c4943559b8f4e54f229bc51d0a6d566646285a0ab2f0acc97c542b892650aaacac46f0f4e1f32ac9c42b0961564614183930799563e24080eb048205d40c0809d01524b74ab2558781ce561aac6c31309460d72ac5c28307995626395873eab0f036c013558585060c02ac1c70309d15606436892481272044049557f910a14caabec51d0a6555e633d9578aaf7) (ReplayFast.packedGroup 6 0x36bc1ae834b194523d6294947d1b7e1c6c47a82f50e8523d647a82f1247523d66dd8dc90de600dc25f8db704ce44c4427885711ea22643d184da99473724229845d057a0bc417a8db71b760f3c19383a9194533c66de8dc90de6371c22f845308b2194422e865b1b720d641a492a11b5e018492c804d248636c42e383d119e236ea92ccdb91b6e3a14a3191a92681490e17d874299e3166c1d58cf0a477114c22e94ed13da01341e84e8da3520a8a737c97f0e9a39bc74692138df21db28ffd1ff0a16141c73951ff9ce214447404ea7805e00ac6eb4ea38df24a72750c2db29c53a360018e3a9cdf000c7378e3a9cff017495d93729cdf25fc229845f066e1c1494e4e6d9cda141c94e8e829cdb4a7473a400392fe117c11884530466000c6f28e6b24c60cdc04d4e6ba4d23814289850d071138166df85051b792dfe7028b7e9cc31e1473c4e0d88be1164119822f026e490c1eb4003800637963c28e409ba3380470b8e231202053c0f48e5f03720f6491b486b80ae01646fd924f1bd9204e3c28e86800708cc1188de524c6000c1c48db51ba20504015897f05d2204c934886b0e1e1cc472c805b2c760254a5b8df890d71bac3a6877d0fa63a2c389934d00564f2404a8df900b60d5472c4813a4d21e3c7464389a4d239c2001c97f0e9a36d40018de51ba2050401582330462498c38282e900ba02544088813103a21ac7068e730712389e3c78e7e871308cc11786b70eda1dac3fa831f0a52129c72e838926a637da706cdb51bca37440a082e9005658e26e8c2330462498c174897f0eb6376c01887851bc649a46e88e0d1bba1c5402e92bb1b65383601892691ba238346ee4de59b6a0ba44bf875b08be114c19b87851bca375c6f1802f24d2377438a805d1ba2025440792a91b663834712cddb01371c0c04d4e0d80ba1c541748225257a025434688112c7a48546e7855b292937963c28db505d238346f2805d299e38a2706d2691c81381691d83049bd315242d984e29ba304e48fe8dd09bcf592c70e4de585d21ce432e86570ca2196c9bb94cf0f0a016c02b80591d0e39646fc8e1f285a50bc1fb830a9ba705046ea4dd1827e05046e74dcb817204f42af939687970b74a524003846208cc1e580031b5a36f49318db705ba52943c292551b8e23ec119823124c636dc16e86ed260a49a46df40039c620ba44bf845f0462114c116823324c60cdc0018dd70dda00bc6e588fb11fe495427f827f2c520e7c0f381f103ee374c6e8804f0f6d372e119823124c6375c3768785260a378c9348ddc80071c0c1748de51b961e3c0014de5846608c493187030f0a395404dc5490135372e37694a524b25922001c14100560ba419394a5299e1e1442988570006017402d881f09fe035c294876f1b961d3474343cb879625fa6e5cde70e5e1ccc7514db380ba13d21e5cdb305d20f2c40884ff242a23fc7509294879736cc17483cb0dd6372c90a88fb0f0a4a54b2493050f1e1c3c38b8de51bce37747438e8b1cb24f241fc94d11bf1379e30886570cb608cc9138de91cc618247518de7299a4f247014de98a0237a43e98de32c9a388a6f4ce272c9a37a26f2ce6b1cda1f4c7374dcb85d200c437584cf111e136499e858d1c5a37940a094c9012a079c6e5805b045a39849c28e0c9b9737940a0809500ba53240f881e7046208cc1388dcb05da38147088053278d3816116822f1c0937961168dd11bca0f1c0cc81e7040e025c02c8dd29b9708b41178141299202540f381f100ba372c702d5ad03320f1c7124dcb9c22484c7024db3879636b46dd80371d4e0b0c16e82d11b6e36e46d9888f267a36c4a558dc89b674dac6e587130c22195c32d889125521e146e38731295a36cc30493c3244e36fa753cea70e261c5c6e58db926d60bb46db94a510ae22647504ea7806e1bac118822d0e7a47fc47d8db1242a495426c933d29c616346e48db7078e3a96026819c87971bac118822d05ce3a9439e91ff11f623fc90a925509fe4d7c6d68db1006e538c26c933d1b6e16346e4804d07960672752c2e70e221c4ca6588111d4e4d7c6e5878f1d49532e90a8ea0a78f1324013535f806207eca6496289d4f371ca658de29d431c4c38886eb0f1e3a846e38dcb1d4b1f4c6e64ea180624d7c26b84d90a5216349e38ea11d4a1f4c75353c78e024f1c9db8ea2ac9f1d34963564d83e25322b25c231045e17cc0ee56498e261cf2b23c28d066d4bde11882330dc24bdab22c7032c871524273563f80ba0b7cb1f564185a658fe0fd8096a6fb08c4119937cac6b1bf4a38562d90a202424bfc97f1c7d3a4e02c81e90121397605c813d01ad267e35b84b692ff114c22f833d12fe267c7498db51cba011471886510cba01142ac832b2c6958ae71a85051c7539766d6804500860104b15878b1bbe58b46e88dd71bb6114c328845d0cb637941ea85c71cb93a4e7498dd4ac7b0174119822f026e0d546ec82cf0e4658ea749ce931d3f1e2c71d4e939d3e0b6c378946310ae13fc4cf897f005208cc11792512c7a53649e4805d00b637e47498e58ac7b1c94b1e85070a1658fc98a8e72ac7f1944392865d0f1a4c542ac8e7f0d6e15bab1ec4530656117c19e865d0ca24c542ac8e712c6b14c466f562f8e4a4c52b16c6fb25393a7e4cf87251d3e4e0e37f873e9d3f0cac229845f067a)))) (q (q (ReplayFast.packedGroup 6 0xa5c1e1897f00ea01e402a874b08be195c22c865b05d23a0c7098ddf1c4237f401681e901260474704835d1d2a183c74c834b26ed024e05c8e830e0a157c74a874d0ed614a42a480d71cda2074049471f85d20b6c72846c38e3e36d208ec74d1c5a0b0c22e865b12fe1cc467894ad05d20b6c7418dfd1c423944260805d027e1c1444980031bbe006c005802b01724b1c14b829507860f1418f8e130f3e053c9eb8343023a2094413881d0ff6228472e86c325ee14a492b8e7499e30ba46784e2d9cd21c9c7164e699c5a1c949d948938092224a716c6f92c61382622f845927ae55c49b549c1809e27026dbce091b6e370a704ce091cb60b247284e0985ae0b8c7254db79b720b2c6db4a0d839608724f6c2050155224e382833505291c7e4498e2b00de1c7c161800313da39a2449c71f059a38b238fc2c30cae196c9b281e70422085c10593c7270a09c49b58dbd0c12224c9108a0d1c3238d471c8e091c62391c033871ea8db1544971542f8286000a9c2d3c726ca0b0c4e5938501464df4a075385a70a02ba9e3c2c300de272c37c9413271e4ece22c86570fcd27b619a89eca72f002c9c2c03f00052766118823313b14dde2eb8d20a6e71cb43be5365a6ca0524001806f05861d1c4e55365858602ca9a9c34326a54d7e02e8031012a4af4408880f0aba156c90a92a9291e36ca9a9c13505451d1617d8744a69b0b3c1a381ef07ba0f94962829ea69346a4952533d88be114c116823301f603fc0248338a5ef141c27952c3829200fc05752bb846208cc138807d004d4a8637b803d25864a9294dc2c901294a561348823026a0a8c14f811b0d8206b43fb5243a6fa491a91dc139026547fe0058136a36f01d409b51838cea11d43e74e77a33212aa739c4590cae1f92702c5130a2a39ca6ffc07d28d936c68c18aac943f36d41748e3a939738ec1688e2a938308c4116934892ff0b3c1748e5a92c746dc0b949438a920cf248bce051b85214e28589168e97000c6ea813d028237bc0358db4800725fc00189c91382117c229845913961d2c19b8287050a0a0c3b3826f05fa0be49be92f70dca132442984b124b208c41198943143e28fc71680a9083a258a429c97f000627244e0845308be1d2c19b828526fa0a1c13792f713961d9c37284c905f20bf422c84b124b20e1c51f474b92fe000c4e489c104621164119885304de1c1402182ef05fa0a6401384c90e96463c92c8a3f06f627aa3a5c4c9139208c4119874b24b2250a3a5c45f08b2051c6f78357231e496471583470e95214e4bf8003139238c4001897f1392270416189cb1baa14a401b8e29064e538c429881f1cba36c26f2c03d0dee47fca714db19bfe37ba508c4b111e9272e4bf8003139627244e080a50ae128365088a0d0a0a143c7404a119ce239d42848e72941b490c74149cb846208cc4e589d98d9e1b4401349cb92fe000c4e489c108be08c422982331396009c36e89d905fa36c24ecc2330462272c01386dd12fe1dbc11982311396009c264937d12fe000c4e489c108be114c22c833705de37945068e711cae39dc1ac8e7913b20d245088df69bcb117c22c8de509923a0c72d845f08b20d6474a89d9069237f4508c55f14212836264845f08b248ec1ac89d92c6628342828812a4774df473bc45f08b237966ff835726cd272e4bf845f08a609bc36f8db093931c0c0229642938348ec3a3800308be114c4e5826f04e20cdc73b89c11b7627241938dff04e2376422c961d1b9e0d1c4e249c98db209bc923929b1391272e94a845308be000c4e58043066e48ec3a392a11baa38c41938c4d2c5649a46f252a1808638a294ac0031396010c91d82dd1c51272e91d82330462009c4e586cf00060b4416e82e7252a02c294dc5051c9d4a569be8e291c5638b414b8429057d272e264874713964966b158e30a487140c747523b8e8e38ea8ffd20909ad3a163c28de293db010c4f64e6f9bbe0c9c7284dbb9b76376a734ce2905b238b26f0c65d0cae194432d8ddd064e4dda6e9cdfd068e396a6e4ce4b068e37c26e3c74d26c936f61188233098e01140134dbb864e39326d8c3370edd09eeb16827a98930ea462448938df251c226ac89309a936be04a92c5268136b602d93b326810a4e0a58aba8007000c1498e3a9a0308c4116804d078608540ca4cf185ca39a2149c97f08be114c37c8293066e1cfc9be82850e8d2b1e39387e6921b376472f8e591b9637ca3a1c02b0062376a38fc5970e3d0a4e4bf87430526374c737897f0df2117c22c890d2b120d624cfce310a0e38d2486ce6f12fe1d0c14986f9158e3784950845308b22434569899f19531ca439f499f88a611648ff899f0ae92b1e950814b11eb23d448fc37106ce2b1a486d6330e560af417a84b091eb2b141be8ad08e9732a41be8d008e871be42a4876f0da64c52149ce6f1b8e36b44bf86f908be08c422c82330eda1dc43a586dd0dbe1b4c01388f50e8636e41ac871d254236bc05c813d00c2247c48682c3059a3a141498dba923f157c9288dbe8e8739bc4bf86f91b5a1dc43b6874b0da608cc11886df0dba009c47a8dbd19e21d0c119823112fe1be43b686df0dba009c36d82f100a6247c0c987b099e314a401b82bd25420bc417a8daf1b6e36ec05c813d064e1bdc8988ca3a536035a47acdbd1b8e117c22c8cf111ea) (q (ReplayFast.packedGroup 6 0xac492d42939c9a383c3828893066a0a641e18308844b026c1498225005200c40178e3f045a08cc2a88101066a591472642259c7e0f8c112813928d908961f18e3f09e61544049805d012a204492a92151c7e1d34066822d0466040418f833511be089472687030ed513ce0498e3f045a08cc2a8946d028a04046fc831f066a015c727809510a2237a1f1ce3f0e9a13cc2a883e289e70124023800b01260c7c07384f324aa237c71444f389e608c41178811113e025404b813f03ce38d438a84f50b9647f40ee8deb03d237b2279c233045e017402d80571cb237e41aa812c87c70124023804b019a024c116822f01fe04e42798811012a000402e805b00b2079c7388e111c9e396470f86eb07c6394c73344f3812638fc92a84f31c1e3934376827f0ede0eb43808e7a89e7485471f82251c2230b474487010edd0896049822500ba1c5404a92bd101e4aa42ae84f48527026c14981391c7e197432b86510cb604fc3c2925b28da002c8fe4293813613cc40980cd012638fc112822d0466017438a92bd012a2044407921524aa4aa427a87850e3e157473c82930aae237c18f81008abb1a34375855d09ad1c7e34680cd044a012c0248e791caa1baca3f855d8a3a523a279ce3f005200c40178785052708b41198e7905263952158c14523f90a4e2ab81b1866a040204dc003052601d41588dd30126000c1498075056238fc38f809b09e606c40158e848363000c02a874b01260254407813528660d24001805501261c5c3a58095101e04d49e592a9102201cc082800b1c7e08947438e2309824af427a868d0ba606c4b2294c31cf113ce00180550e96377c72d8e95005636ba04dc0030016026a158c71f0006002c71f82b10137026c680855d1d050ac61498e3f0e9a000c03980750e3e01543a58093056213cc6ee8e591c3e00ac04a880f026a50cc997834326e63a2a279c0930e96000c02a871f052601d40398e3f0e9a0ac40058dd50e2a0414049802b012a4af4408880f026a4aa470c871509ea1a342608e3f0e9a1dd4049822511ca174c279943326b20d0c0d893732986591473e44f39cc61f4c3c78e6485633a0c6ef8e5b1c4200ac39188ef012a3a64407935326e50a4e38f829309e63a0c6fc80931bba38fc2ae93c9101e04d49aa8e591022207401580b90e0a000c005874b0562204a2aec513104e39c2279ce3f05261c1438f800300aa002c3a580931046143438a8dcb09e600ac04a92bd1022203c27f881d255223fc678855d0f0a38022aec0791bda1dd42ae4cf1800601e471f870500161d2c05c855f0aba388c158c74d0e621df41558295063e0ac22aec05511ca15740058e3f2c8a39e473e87d31c4d157604993d889e71c5428680931c7e08946e78cf11022203c90a92a909e613d42ad855d2c8a1d0ca4a8dda9b97000c0058e3f1b9659143a14dcb88b2117c1ab8081000601fc38a850d00aa1d2c0498e3f0cba195c328865b045e02544078135255213d42e58dcb1be64d049ac925b07b21d340ef8dd726e6380a6ebc095101e04d473f92d91bf6083c6fa4dcb8a1a000c02a874b0126025440781351022485400580930a1a38fc9aa890d0e9a59143b58e570a5236ee37584d69047000c02a800b0e96024c71f8ddf1bfa00ac6808095101e04d44118e2100f2396c4e3c72311ed208e6fe8ddf00061d2c149871f0102068403f8e3f001634046e58e950e621d3402a870510460c7c94f8294904738fc3a680b90056024c04a8811103a0ac606b85290ed50a4e38f800300aa1d2c0498e3f08be116411792cb1d4e026c04a8811101e495495482b109820a4c1a1835705660d7403c82ab104639446ef8dfd1c42099ca6c832701721fec35d8be9035e13d2411c4c10e96000c02a80931d4e0254407882325524b2c38a84f51b7637c46eb8e1b0172046c0d781b5138e1fda6ddc74b0006015437680930e2a38fc11294cf1b9e4d7c71242b19d06378446f8e4e8527000c1498081060a0ac43a5805501263a9c71f871f0136025440792a91b76376448094cf1d0937669b38e3e9b77000c0408305056201e43a5805501263a9c71f871f0136025440792a91022495400c8e511bbe37f471094e329b2372c4728e750dea3a5474c93fd1d2d026e96580030016340474185131ce2026c4094d018a1a141cb228e74920337c49d28e54852702043a5809305264b2c3a5808102960d9c55c471f8102000c03e871f060a116403b845f06ae015400580931c7e1b0cb2289011cb6392c6ec8d011cad2406001805512023a5472a8de31cf2340628994ce92033a9c965800300aa1d2c9a0886309fe0254709834f188e36ec2898e6e8e3f1164001807708be01f41ab807b00aa1d2c0408e3f0e3e0c2436180931a02240470087851bf92406678880f026a374c48094831d29374e72d87851cbd34060498e3f104e1d0c7098dd30a26381472b8e1d1a022404707886309fe3a4a6e9ce130e86377c7108e5b1ba639d405c85111c11384e6fe85131bed382694a8e8f101e34047498e1299e34f246ea471f8006116403b845f00fa0d5c3a5808101261c7cb19829291431fac91287ce904f152492b471f88b2000c03b845f00fa0d5c71f86c38e9a0476397877c812738fc1618e2d0d8625fc38f8893000601f41618e2d0d861c7c38288930006002c14a831f19e2) (ReplayFast.packedGroup 6 0x2dba94fce7725154a4e13091a300e604c292dc01d03c1490e8d4827ea44b1e643725221a6e633c290fc06b1219471e1c38d889f3f1d7c8454ebd80de0ae2753c31308fa00048e383369d47031418e4e9d82161a4412a4e9999e24dcc0814e97851a0cea74ac339076e1182749c69d094a1f9a0c8c19104913a2e1e1833a9d131dec3724e878f821b926efc67f1bbd3a1606985369cff0c5ca3c4e7d890e219a73dc88d095539e634782549ceb122c12a4e718ef251e2737c48101ee477a736c49d08c11d6618b87589bf711fc6fd4e6b836a1a3c1294e6988fa064407b82489ccf1d7cad94e6586323402731c6752be139868e1867523de57c272fc45b067d396e1de833e9cb311fc8be4e5586260ce2729c2db29b139466e9958e902b141440a4dad859e36b2727c05b26993936116961a9c97016cb204e418a1658fa716c2dd299d389e178946e9c4b14149a14773801a1dca3a1c6f50e85388e24f95ba9c4315fcaef48d38d1e234a70fc02d1d25387623f955c9c3711b4aa04e1985aa52f270bc47d2ab5384e28a93c49c2300eca2443ef82b20fba115c06127ed05461158150871f09b41c7431184d60c42707c1eb2525378e2388de2954f11d45534e0b80e24b0a704c03d28fd381603494da8a3f1be428f4e038cda5652616c03b1859380610395ac9bff11ccacf4dfd8902540a6fdc67f2a5937e616893549bef132498b48e580ce23926fac4972479237611688dc91b708bc46d4df388f609122a9c7050aa537c602894389bdf0bf4a704ded80a24c0a6f5c4972c0937a6251877b055a47d26f3c6650d4d378e33996269bc3495c2aa83369bbf45f412380bf245d377623a86750ff2467411b95552365376e336816908ea08da6ecc2a925f1375e34a9310942319cc5084dd5890255e26e9c0eb2b6d374607695e49b9f1fd40814dcb8d0e19a43524dc988ae113419c4db588fe09124b1c0b90066258a6d7c68f0352094a680c49b29e533c634e84a50fc532a628e866b0c91316e0e1849d08012dfe22d844f05060ce2569c47d2a720f3a553c67504712a6634082469423034411c499f85060c2a486c4a504b9154e0248335053115062a085530cbd205601886eb102a1c543759305006223ec47c92152552136430b8db285830b0413049018d1a15ecb0485da91ef011c11e936d26c123be02d943290d7485492a93e0905f00f437b84d8904701b40a9820503c1207640e82e9059e3e7a40eceb905a23af2409ceb9058a3ada112c231046608923a1c3ad04fd1c7e3818de88cbb002c92342a587ba0a922aec073026d13ce21b830087c701aca1742b19c6238e42818e3480030ac40008071272e490a1c4c0ef0ed506c605680af042e0c0a000c0011b6a4e5c27981b11c7e117c22c89c907c60e24001806f00d60d5c2ae806b1bdd157603792591c56316c1a3809f15a513ce71d81b19c7e1be4ac48e3f0df24a74049845f08b20d640d882b100d658cc2ae865d09e61d2c22f8453158a2aec17e83368cbb1d2c2298459063e1d1c04f82ff1421157671f81b100160f8c15844f3813e1d1a1f1c14928d90ac60008db4852700f437b92a4836338fc1498e3f0df24df439f40019c7e0ac40d880012c8a267a1c4c13928da1d2a000ce3f005200020d8ce3f00021be46548e35056238fc1c4802f006208b411996450e8639342a881b08713017415880931c7e08b4119838907c659142a8946d028a040409c831f066a025440792a912024a846fb93a51cf10f8e1c48e3f00021be43a685510ed50e2671f80011d460174049874b012a203c09a86f907125624276890d2c66536a1c4c05d0e9602544078135000601d472093411c550ac671f80010527002c00186f90aa24ccc369876f01ce15442b841b98dee517a04dc09b153205a4553409b82e205ac54840298e524cca000c081012638fc22f822d08b2026c00085551c7614342898e050aa239c4149800b0052011c0248e6b1c1e393473c8e0d06ba1bb46fb8057027e0d2c5bf82b1012236b4408880f1cae495441787372442487c13f924f0b960f640b281b91c390ac60f381e91bcd0a4e26480931c7e08b411992bb28da040472b8145063e0cd438b8df71c9a23dc01791a911bd08961378049004d000671d809b010238fc11284c9000200a4018802f005a4aec2aa82928003089404d8e3f00020f8c27982b107c6132427692bb00960e22279c09b044a000426484f32576012c73044f38136089400083e3012638fc2aa8e5709e6016c6fb813f012a58cc2ae43e39c7e1544049800b00aa01f403b92e30272591404a8e57296e37da000c2250136024c71f845f045a1164119800107c6002c02a807706ae1544361946d020204e418f8335012a4a846e4855c87c70004112809b1c7e0f8c158c45f08b21b0c158835687c7000404d809309e658cc1f180570aba194609f80948abb203c09a94331ba50006112809b0002155c03e813f07c5155e03e92688003026c11284c925760124023807d012638fc0008e0b0f0a154470b8e9d1bd6015c950831f0ee100060498225013601f40008811101e485409a882f111e49a403e84c925760124023808108be1164279835d1bfe487c18583f70e6e21ac03e87851ba2172c91044f3820a0f8a000c73700fa0254000805703ee21ac74e83e38f0a197432b86510cb6))) (q (ReplayFast.packedGroup 6 0x124a2c56ad8092011c1e64e898ef23a22b15d6a72c5603f2b55c00b032d5aa61ae835900ea4b7ab53c015001603f2b52c021002603e2914c4df032648a2b51c67d0ab219642e3568b90d2010c1e640ab8156471aad6d5ad16dd02aeb51843101565a2a9e3d3c71b115a8e8e396732d4311dc96b569f863203849cc569d870e0dfc667519b86b20d6c18c919a988306ac0d38c40ad371b6c36987c8ad331a643f34869879a59ec14a432f90d20cbab4bc6f90e825a56369876cad27074c0e68026ad235a2403c8356ad1f123c74e568d8afe0782b45c38506fe3152b44c35d06ae5a1e39882bead0b1fb46c456838cfa4982b40cee11dae0b2c76a567f801604c2a4fc0c5293d487e90f80acacfb161c32f5353906e07fa533cdfb08fe08b4340943511ba1dcc9a98e5894c7298c5338026acf70f3438483d0acf311fc0c683d300920902736c3911cd959de8cb88d29c3b387422a95bea6874d0c23056758082065aa70c18729c159ce1b98d2cace301cc0ed566f8d360992b36d1bb236556ee1c895baacd7125c8d15669907a20dc0fe56658d36075c132564d892e4792b21d64d0809287eb218a1f1db1598634e8944958f1c945635653a5c6362241dc83b095520d641a8202ab2f19bcacb563b870e0e14640558fab1e4a8464055f18cde119cacbc169046d556e035806f06ad54b60e39596a907556c6c45365802600940cb52a1ac7635b2753d1871aed3a5623a8a10943f0ba416790cc81570e1c05584991b11272e23a91bc815702ac8e342b79e6a0b7477c40abacc2594c18980ab2be204e42b940ab815659844e5965308fa04e450f8731056e4bac96f91df18ef1d6c7534a1f88fa594c05581392cc212dc3f484250862272c18982bf269a006c037948318ee4ab450f952c8157594c4e59661086208bc2128433062604e46508e95056e1cac05592a11dc246fc16e83b71da902ae23e965b01553a56a56931104b9272e23e84b72cc210942188e950fd2594c189835723ea11f409c87790ef6599400d966913960a3c953940f0671272e8fa92ad13964d92b34c13918ee599e8c38572a907002c00a847d051e0ce419b876901f531de5f98c77171e325424784751d3a520c4235665862611f409791fd25be008419b828f2a593a568c78e94acc73c041688f34a57711d4a4140abac8e02aa74ad6612ca60c4c1ab8129025608bc8fa847d096e1fa4a6c9433237e478474a83b7281e4a9c4e792bb2cba009ab30d3e92ca54dae1c88400a5770c4c23e89cf171e54b49b592baa43f01b490f5653870e594c6c4535588ea4d52b2fc26100e6468ab2ec47d031a03c412056578156596c0208240aca734b4b2984312cad596e01f80aaacb34ab45638740acaf0dac650565588b60cdab29c38708fa12c46c45651807e02b2999c7272665567eacf8f009cd319fc734564d8e6a01d415e564b8b16197ab24d64905be0b4c80e56499dae0b1c76a5643ac860b541698ee0ac8740dc1758ed6ac8341c4839877f20dd525639387c90d9a1d0295dc475046a4aec8f79494ac7f0ef4230563d90e620e2380c70107a558ee20c8b6eac7311f4146818d079958ce03681e0ac6300fc19b4ad3851e2b4ab15c00f03c158a61ae83570e62589e03782bea5db01bc976561b80820f4aa96c4a32a5958262cc87ccabe311f49af80f707860cdaaefc4a1237d472e30b91caab77075c20255b3834e0faaad6cd950c4636a20c8c67f0321567e77c82cb1e695656243841709554d568de91b302c24d52ac7d58f0842105c63b558f969a105458d52cfa59e1ea29d2c69d094a4e92abcc45b07a955c623487ccaabb1f1c3f3555b96de1084650555583160f4aaa0c283067554e63bd927eaa5b1dec3bc9364aa070dfc67654f3a5822842a70c28907a5536e825901f065a3d3aa6cc4a30ef60d64a67c7351d2553360668238a997115c19f4e8d80ca3a32a61c06b00e6086aa5ec20f04c152de99d860aa957193432c8558a94b09d49b654959cce3232a47d1ef154d520e8ce87f90cea2a9c3e780cd0eb6514aa3fc31708c14c7e0e0931ea8f301ac057535f81ee4d7aa00c4a5020a5002a37c1bb2add51b61418302a8bf088c10e806d015d512633a87cea873124412a543384620e4c8df53fd8cea11d49fe8236a70b04ac9c2542f8fea33c2742d59d110a3a12a10c10b1af94ff68f791b2a7ef468c05f9292a35f1a748d746838d06197a9f0cdab0c2e36a29ecd1a3018a4a4a9ebc7af07a14f260bd818d004d4f1e6b6841716dd3a1633887651d09300e244848b18054f163a68338a767148c94953a5922a01d4a0053918d924e42997c45b08a2117c9974b6b96d606d4585539788b611441e753858252009a6b4c261239a078260ecb4d1ad206a460e49fd872a1e7a4fcc9f913fa1b9266ec76119b94df6847877f21054dde338867517a94db61c98026a6d71da41478338a6cb11f48df91e1072a1b929b0d1ef0f9d4d7e3408248a6ab1e841ea4e878f8a3a1a9a9c17b004d4d361ac931106b94d0e290852306394cbe8f0942108c14c5e245848718394bde24492f6a62301d415f5303848e45f402392f0a5ef121c67e52e386de34b296cc461076e0cda965c39508c14b1e0da824ea5871b3436487c89cbf397c1ea52bd88c2478418b86e49d2b11f474a52bb991a28445c752a18112) (q (ReplayFast.packedGroup 6 0x184c62157a188fe52941e883cf04de4f22bcfc46913e55e760d09772af1309bcbc4579ba4ae0f4abccc68b101a0942bcbc28900a55e560748026af270e44bc8c49f0801356e1c98d5aaf1f1c14a6f545187265142af9c68b2be60942bc6cab106ea2ad2b3dc7ab25c116beb3d861b0c4a364a2d3c5af0b4d5e2e74984a50a02098295ec47d25795e261388300af0f127c3f3553b88fa54eabc2c70309c55e0e22a844d07a95e061c983d4aeff1034255575198565d445fa571b893e1f04b8d577d830e014abbdc13f027a3aa2bbcc0030cbd5dde0388043015d5dd69188252aee71a2caf98252a81b0e44a06577184360f0c1104efb840a0982778d7711de20b2c1718efa9de33bc416b909aaee342dc79282c921c15dbe58e862519155db6b4e8b6d0c262da2bb5c45b08a20f52b8cd7191b0d5da691397678daa162abb2c6210c4a3642bb1c6ff271d5d86039807526d55d7e1bd8be8aebb11fc116936da3c24db4230546d886a51b281dc34b068e40eab11d62315c950c634f9430a1cb0d2c1a390e4aeb71b5436487ae953303b454c57598d160952babc68b09165d56353923104a92ad65f68bf906ee2ad2ba9cd830c3e35c2ba8c415183d5d3e3459286ae9b2d5c3108d82ae93124470a572b8d160942b8cc6131b0557d6345848b2be92af62108417157959ee5b6861916b54f5e1e887952cf64f5ab59c8bf0d515a7630d86211b4d594e34385d8ac77186c6c3525b802a496aa24c67f1bf9508600b800b03390d36248822906994d7e2488daea3270cf402695609d4f11d43fc919d154e5124066972a869b465c439887d049e0d341f44c1d8cea5acc8e1415582aa5d34b1d44b3a61253dc120415581565d34b2984a323265a74ba49719096605543f187e10d0a1a643ba83871aae35f4a108d85091e06d412b884b1012553c7534155aca6128c116969d09020c4c23081392e7e05549af85728967127c8c991c708f612ca5b5cb6b18395d36a89919290eb123c43a56718ef61f22709c8ef258a384a710c67f1c41214604b8851254931061fe8460825b04b4b384b6b98822daaba4d1932e2658ec252869d04c2500c8c99713020633c411696532d3a1de41a98481230e478423083fd02b259745bf97490d9e1daaba5c0f103020902ba1c3fb08790ff61fe9742acff0034b3f412f801a002c097412d803a005c0965225928a489432f5749a70a4dcaba3c73f06055d1634c95d2ae870564b9f5741886a0a240538300ae7f1e6c1ce5193870a464aa8fc46d0cde547ab9ec22704522de2b99c68103025ccab72c1bd2dc95cee21680b4ab5710c4ad55739839201ac11055a789024d7a5f0c16717c1541ea8395a7261237b4a7b96a2ae6f05a47e757359e9e4c2480f56b5871a5ad2b99c0f304855cc623487ceae5f5a9cb2853b38caa4eca43ac84910ea56ce1c684132b651f4623787d08767104c1d9571d801a00740cd424981e20922b89c47b282d33763af8cdc81eb0a1407a54f3a9e63a728c9c38723255b46b698846a37b5b448de56ff850e0ceab61c3370e9a1c143b556b588da5ad4b675673803a005c0985193a3263622a81c4992df1464ea819673232632845f3964309325be423c87e92d86465c6228d6d091e5c72b21c4992dfd464ea8196731942126423c8313045e11848f080ab0272479c8c997130fd2590c5f356c9910a14dab21c0ab1aa60c4cb21846107165b22b89d713062653640818cf10ef21e6c372839d23e20a1c00e800f01f60cda8c9c47908565c5cb7887d323255cb620983eaae571d6c19d5523891a548a3cbc7970f61480e9018e1aae5311b40b396bb1c355c9e143876906755c963e39338ad8f11d4b6340f581ea0cdaae4c46d2d9e480cae45723a3da2222b90c79d0b0e0e72b8fc7e92ab15c7674e8da4adef3624b7b8d6cae370e642015719870e30a2b8bc2a9093647d22c4c5890f3d5c561cd8460ae271b84012839cae23007400780faaa7b1e9c336816b2a795b26b648b6eae1f104c1d756c982ce5b22ac9c4932b252f860b58be0ae1b11bc733570bad9e47bc7015709883a20ec70d5707ada639eab82c26f04e20c0ab5ac1712d695c0e14280f506755c0601f80faa3cf125c8f356ff88f2564ab7ec39708095b2623686752d9246f2b7dc4972df311e425b56f7881e354a9b1c4c126c55086a108c28adeb042c46956f38ce614daaaec49f2ab95bc624984b3885612cab77c04906015bb63bb8566accb1274b32536380d24d8c70256e9add23402b75c29b020a0d5ab74c45b1bb14d4e9a9883cadcf1c8415156d388ea5b4ab72c3971bb15b8e230949f86a6527ab70c42b0169464e154849723254bfe02392feadbf040c678917f26e5112e1ab829b07d10c86190844aac872dbc2098d6c98b758340e1964318b55b5e38296d6adbb0acc1ab56db80925b6637f8296adaf010c14b56d58dfe0ceab69c7f9233a46f41d591b2ab9305c4ae456d1875a46cab67c46d0cde05c411b56cd91125b2e24384aaa3db11d433a87f9233a47b2b64c83d108621bc49383af0f9e09dc3ad8338ad8f3a548f78e669cd7123c73556c58d921ec2b61c4750cea20e448d91ed954e47b43e756c183760e72b5fc7f9046d5af60289440ad7720f443783aead731bec3d856b7892a12cab5ad20307655ace492880b1c355ac619e83392d5f) (ReplayFast.packedGroup 6 0x610c00d86850a0e140c282906f1dc22a14824855f019a0524553939f0ff2210c7e388e9124e1aa48d983ab1291157e52e86850a0a610c281906f0a0e3b845429049004a006c00980211eaa00dcc1a855f273e4a8c0568fc71fee079c0a7879111d21aa44a48a63073e5c2cc208a7e8f2360b4b698897307d157e52e98430d0a14147aa86dd0d9e157c18f832b0eda41ea2afca5d0d0a1414c2185071dc2051c7c58f55306a00dc28186dd0dae1b3c3708e5d103e2254c1f88e912061aa44fc8a750abe41f43c8877d0eb61bbca2984db2e1628b2c1fd19d305a46cc37984dab06b1b7436785290a621dac83d4a858036004c10b80ad016205240a382f905e63d547c59027206e29ae19397f08d0b2974264984320c6143c83084c724b21b3c26586e114d61e843d785a70d0a58845474a6b94ba1324c2190630a1e2a3c35488e90ff260b4c1a8aa7150a29ac066983eb08f46a4a3d584582d23f12c21c6d70d9e1cfac20c6cf0dc21ec4c1f55798dba1b5c36780250036004c3708021307e298cc2089251016272c6f1816113f211f4141957923a5610636e86d70d9e1b848c1959d0eb655044fc583f8996131c266867d0b8e15640b0875b23df47bc4e5558b872211f4ac5583d8d1e122c1295775aeea378a9b5c42926d51ffe135826d0ffd5f5e24897d6b07719d4abf9182920b24143c8583989420982c1bc391084a3772c1ac7f9233a2a9c298918294f72a3c33a8aa70ff223a453d86a6b03f607c26386af0d6a38c44a2583382c2272ac18c83d118a167ac17c477096d25264a480ab145929ee3448a7aa3df47bc8c1582d8ff246744e5859b236560ae3d0982982c24ff2c13c6951289609635b8e4930471ab43588944b0430334a47d48f2305607e263905e90a3166c26d43f38de221421f6c3f307d91dbe36486d30edd0a861ef834905414eae03793aa812304ec048581d80b260729fcc13525524fe49e5581d805e07bc16f8096b03711eca9458198d2e1ae2c0bc4730ec2199c3e7581588f6377ac09c0452355604639d8bf4b01f603c7f985d120d5603e2e785cd1ff96036c068fc10b2a3f2ac06c5990b2e416aab9c5c12ae6170ac02c6f13009602e16e82d92091602634a8574b00f328439d8d94b00b0ca416c92a4b00723a48c05189a3121ae2433c47510ce460ac00d48727615ffe10b80b093db01b44f657fd869223baa39c2cf0282016ca3957fb87b2172c4114c8580ba00b40fa809698cf32143d38c66a90f0134a43536384d24d8abfcc6eb0a264da22f7c5ef25a55fde0a9820903c15fd63948308a93b144ca4e57f38c5e4e82bf8c723058a08ac8d48292afdf01bc17980aeafdb0ca495257eb802a149abf4c6b129315f9e38391a085830fdc16057e5832e56fc0ce57e38ebe2282bf0c6eb0a0a4c12befc47b04811cc6392873106095f761de94d2afb75a0417182d720395f660b493532b2d5f5e08497d2afab11cc3b088a0afa71a2c33387eb2ea95f4634588a0af97042cbab57c782d2272c45e97c6ad5f1a5c24b8260a37f00c437784d8923b1bdc48e428180721bd4140485186520b6c4284909878a5aba43bc47d237e51fc3be45c980da01042e446bd87ba108c43b8909026a1af2484c87910ee242409a97caaf9f117422c84008bfb17f4aa246bb806a0c9c72e885f10421aec42b91308d7f1afc3d4485f8456397440f885eaf9b01ac05653bb80560b3c9dd529b805e4a6a969c72325a55f2e3d486bf28b95f2680f902f05923b62be3c6131b955f1633e85be923b247426d56ab802e5aaaa9fc67508ea54fabe1c0ef0675482601e947b2412136abe0c8bd0d454f569ea86a2af7f069c2479772a34319dc31591a09cbf11f41418e5eac4319d4350921123654ee6b1093b90ed54b064e592c104a55ef670d92c11b5d55361c884292a995eee23c942aaf73128434e940304c206ec9c257158e5213e2aa4c1192a91566670187a72b315b962368236a95f0aec15c86c9295d38762198e1c9c1b53147064e41805e39023b9c22d0ee54b1e24792c6ac3310bcb7254e1886a5382a37c17928dd39c618d8e70a6ef199c9bb474380721d0a2c4c46d2c310e6e1cd8588ab03117c000875b08a60cf205ec0690179216e034885a90e319b443853fb80e64fea94ac05f252955962349580a75b1204ab24c75834231d295fc073257d228633388a09077119c41d50e584625c52569c6fb15a53eb631293ac9f3b43947ce83491f595ede23987ccaefb0a34bbe57b5802a002c080483b907608e2a28c17728a15d7e37e975eaef71fe46ed574982125d22bbad1ef2b3957ee2458daea32b3774553845b23291e7e1ca87ab0f3d50e60849438a2070e440f250f9aeea1a9a7a2c68b2bf53ad6bbd8eb502823d12792d2390c093c0e78185051e093c6687c850722053c3655a8f0d1e323c92bcdd79b0b8d5ece32c864f0b855ec62388236af5f115422683ceaf5b060c11157ab82ae065a889c26f2225031606284608727003c1c9817f10d1064623f81909ab7160c6ad578d8b060792b3dc3952cf539b61178e6caebf012c274511f88ce08e255acab5223e141c89c511384e60ce278cc5051e312ad6286851322252abe55a8aaf07025e32557d75f155d5ea63ad8000a8a3161ca28536b83964daabd3d25709c61ff438383d2af4b1bf427457a3987e))))) (q (q (q (ReplayFast.packedGroup 6 0xee624c83b9004227bc36e86cf01d65684a5c98352fbe1dac74548958fd2540a012c4930049018e74f84608037008423c80630dae006c24a83132b8622549a6401b80421b5c00d8a74947f12548fa4a0588f2570a370c0eb066d15de0d38684804300841dcc97b30a503f62389596804b1094a3b4021940a15dcad0847b045a018c36e80250dc2008424b94b9309e1a747499403063a4a3c07e846107f65f7c1dc839c8aef25ec50296610d0215da502ca0512f62a3c33387eb30aa23a48ce981693df25ec2ba49ebab3e0b2417190ec9363425c16c82dd058a43324cac667131b2014c0b4987842e082c30540fd802600840a280fc92f7018c9414977a1c21daa4a7c66d0af605acacc48cf919e472a4a2c4a92095225621693e88b6f11dca1444cd88f254d4b7c44cba962162225ecf1712ee3c8a158c47923cd058e09382b080c726544a480130042018c0b1889501f215b40804063932a25243088a8f097a1fac35488e9233a018a25ec4bd099a265426584c70b6e1a042ac983f01da60222dbca8f0fd627bc845406380c616da25ec4bd132a25243eb89450d661fd24a2c94530ae253a266c9950999253e4a78a3e92ef141479a494f86fa27aa266c6dd0d9e1db225ec4cd288612f4547898d129e61444ca89490c221fac4d886a111d24674c0b8a04897b12f4a2189951292004c01089770cf2040444a49778dba1a54c2c494f92922654a2196a530a6225634a86b10dba1b3c3b684cb098e25142ac89ef1c7d12f6a2184bc899b510c4ca89490dae1b3c26696b30fd21fcc44a9851129e251439f8e9e929f2a3c308867d304a25ec4bb974f130d22564ca8a8f129e22544bd494f86fe253ab59c99528862524308985b0cee19f4b598a8eb0b7133436e98598dae25143be84532a5113364a486dd0dae1b3c37084c7099a192c3eb877d30b256d405a87b1042a171ac2cc6950d3218ec4a456b38fd65acaa89c4372971510e0b19443307e15baa21c7d72a2526564ca81630dba1b5c3be84a3288637f4b335443890208b436e86cf0d0215cc3b59442b0a31b7436b9850b0a7614c54754438626118436b86cf004a006c00986e1067a0ce40a2835728860aa4141839c897b1fa425e4979912a25e274fce9f0001294e3c68e9a932b26544a48a5308f254c4c12c895151d294ec298a8f304a1fb452956b380c65acac2bc6d70d9e1324263873f24b161564d886a6b0a722544ca58518efa613e0939402a33357ec8cc89f2af835f04b675537898e54dc82f498d8cd2198c4c65425a84a1a8a41ad59702d220d2c26c8b311d9612e2778560b0931fbcab8584391721a82942d28509555986117966093631a2434589b0b08322f42c4583f845a1a044a255698cfa171a78cc49f0d3a098467883fb01693c1e24897bc8b435b3cab485a09e073c0c78c8f06b06b0094009848130695b8e1ce96e2b06b03aca24819b048106460768190b05b1d6c2ac5827b01a3f12a14c42528515f2623b97c8ab9f1294b0250f78d02573a781cf030a1a144c87b581fa0a2175c82e57ed8a0e3b82bf2d0a1059e3bdabe4c391084a0f42b59c98712f65674b24d6b3124955e6234959488030e442128493080154de264906d3086141484154b1917a1aa29b2d54f243220e295ad6492f914456474919d1c0543e624c97e4a1c3461c3b64163845a058a78dcf570f123d524f7c75f0ec227ba787d80f1fe9383e16e82c521c12ad634986069293252452e4a85892e52c253fc4792a6d29ee24a92b494eb5eec91b4949929229ec2848a750dae1b3c263873f20a929ee2638a750992414253ac9490a06143c264984320c528b634b89f98cf61ae24f0c6f12fd9273e194829293870ca4bf8497186aa04c24aec4a12c09255e325917c92932524c21906e9293255c263894892af132483049498a0a414a495cab50a1614542889114923b1a6432f49038a0614247874897807a247244ac7eb00c5207e2878f1a8f23414c83085071dbd1a16345848f21f116dec0b897a8abf41c43c5906e897b018c4ca42b18942468a0b1c67b304d018e26484c714ba018c0b198250561058e0b184cb099a1abc1d5c6b50cbd058ec0f84c920da140cc12907880c7297436b86cf0992006c00984c7308649642af905120aa14342848edb20a629ec2db86a911d21fe48ce89cb2366460c01987a100c6079c10b820d20863fc4707903102c6510cb13902107b2602c40c4163898e157c264905114ba610c82a85090b6e1aa447487f91396143476d905314f646748c191b30f42018c10b9043041a3fc47079031075605841778ea707a60cac4f040638eb600cc0b080cd098e132482884bd0036004c05680b1028e3e14195806301722254342880102ca058c4ae8e5f12ad1a161348267103d16de53d855f098e13248288a5d3086415428490530a1a3b6c25e801b002624ac3428949028e3e1403180b90f2202c44b888950b6e3f0401989c28b6f004c00d8a5d098e157c2649051308641542868edb0a12414c34289490f2202c45168a7b019a08d49b285b72af1225643188571bf20f2c40fd03105de40823c8c4c7042e02a482182e7139d1a162af84c70992414452e984320aa1424829850d1db608d41cf87911f82059c3428971042e410a3c8c0250026084c0ca4685873e1b3c37084c707561ec482d455f94ba) (ReplayFast.packedGroup 6 0xf4c9d3840d1337119c4aa8a8723320df44cd566d8eda25449fe553d92a23f829d3c27504de4e9a4aac37d12a954ce3f683cea87315ec2d052db884e6272955c7a1111261bc1e943cf84ea09bc1e6c3cf30560f32909c67508ce09cc13a826f08fa0f3c1e687a102c21f34492880b2a660cda8ddd6d104a528663b08a18a16f62947ab8a8b86562a2a7a5c487091226244be8a0895170ca47a54a33a376111ca9e4a258d164a2a503c6673091279eb3684aa92d708bc4b549898916121c4d1497d84e209cc2508a0692b325642c4897c93031884c2a496b894a47824b0c7ef151525464b0895112d525864c08989144924fe34486a2926b24fc1c3837d126924fe49f837f13cd257e4b0895e9433279c4aa841713c9257e50c8a33083a257a4ebd0b713ae0df450550b786ce0dc44f344f3893213ca7d2c68b28710d2e1a583491f49426e18792aa89e728043b084f28edb1db4517495b92b65f92503c12706ad13ce00084f323c1277684d82d1216d13ce27986d905861b4413782710e824a9a3b6c7a7150113ce27989d308f611dc4ee876d1321277636f8271002209cc371826f003e5c144ee96b9242603e40a1904b205240e484383571f1a0ea41a38a068edb11ec23b8011004612bc17f843725b628bc36886e30f6209bc985897302ce1e3c7e344f388f611dc1388011004609bc4e9830109e64b6c4c88973145e1b7c36881670eda3f22279c27104de13cabedc9b113a5277636f92130dc609bc7ab904b20526294b5c89dd0752421abd4c27304ea11e488997a908c15b76310984492b70b6c1628efe92a3256c0b889509313059c4c44791adba1e42b40d7db206f5a0481b82c9204d62de3fc919d2da646f480f58b5881e5b32c59c6df0da262c68c384810ed6444a987c27104ea4c3ac57c0a92f115b3675396ccb15b1b6400c9246ab930e34ae451bb9c0646ec26458ab911a27ca4c0c16902d62602a46c2290d22523241ac623106962a6335948d8a3a523250dc46d2e11258650d8413081e258250dc95b082e286abc8c27104ea5e42c53c2050f6d49b61d3929703f249b2c52c32b064e40a2c51c7ef149d5cb61c6972cad6b103cb5a58a189360c4c1ae822d090211841cb8399219a037c0788026b13f029c1428300b13b0aa49374acb8ec21d7c565564f86ba593c1ab589b922628fa785c9031e15626600a800b01f5625e9a989ca9cef39dc1295887802a002cc43589583164682c49c66d10516246250923ca6cb4d94508588f8d1a62362778568b11706a430d9772b1131284093825cb10f1a5c98f812304bd62160458202b107186c35258818eea4a0ac3fc11f002561d623d867b29d261d48be4ddfa346597c6ef587d8d0e6152c3dc01d002e5e82c3cc7c30f7e1b92c3bc61b1b9558ceb19800f254561d6b57985f1be9433618990ccb0e70c4c91590cd86ae477c8668336b0e31a543f984990fc561be0b087f91395236e34b88dab0db1344299586ba32e1aaac34c6990fbd619e34b923d002609828e2c7f9233a272c8e287ccb0cb465c9445549aa924a22adcc67b2b71168633781710b414d2601782c900b64d249e55863859e4d024b8c07512e1618619580d6b0bf02fc0238012b0bb468cc2dc44d048d194602b8650b0b301dc92458578e9a1cbc372409180ae00ac04858558cc61a924b1c9cb12c62a9ac29c4a5239961462bd86870bb560fe34993b4b06b06f40e392588e331fc4bb942a18e320b341505825a81a1f22c11c74f0186149a8d2c53d0fae197a009c013234960560099814af73004cbdc57a180265e8295ec0132579529600994a4a6db004c9b6575d80265d729e4c01327915a4e0099692a63f004c98f4e8980263a22533c01314cd4e160099384a65f004c9974e8780263a1a6efc0131bbd593e009964e9bab004c6ea56178026585a916c013245948be009922ea977004ca5d55878026561a728c0131ca14afe00992be8c1b004c30652dd80264b72372c0130dc9009e0098026aec70becbb15795a48e1b4c2935761a4a2002c9f7574f828e51e235fc6e90d7e4f32b6ed6dd1dba140c76d56dd8a22142c82855dd89ae577426c56b38af656663369598ad5b0114272486b82a60814020886aad4b2234b4cc40f2d9559863d983f50b8132e63b0875f197154de39582f72c4d4a6e02d929aaa6b48d421387b6a8ef0524b285453808201b410280aca887055c8e6844d22f93d1623386691e8a08e2a20c41d233150a62bf862b0b7d37661898d01093611846ec800100e61d6c1128338a817004c24d831307224704a1982332b025ab401397612db94c8624c9698a51f116c22883cca4f301446f894532881496600980dd2f29479e00980e524f1438658e8c6f083a320a866c0130e0a593a112c013044a000a26ac03109aa025284bc00f26413a2e7458ee1059e40da745c2e905a23b5a547d19711ce27ba52ec7eb13df199c353497b8bae41821c7c38f10f925e6093960c9293231445846d7a81623a2367c127094248aa264c465083a12aa263c6950fbd004e52e8013151e252436b86cf0e7e132426392593045004e34f87eb14ba004c3fa95368dbb127c3f243b985d2420a010c69f0fe9006e34c955680270ee424c897b151e00844f784790dba1b5c36780130962006c8f284370e820a5c953897901d6568453ac76b0675)) (q (ReplayFast.packedGroup 6 0x2c74a8d8ca1230223a447996d3315528662458c6f192e1a448dd8e76942f0c4c6808bf49427126cb0e831306ae0acc1cc95870462118423c80ef019a62846808a130ebe323a509cc830fda523c5c84a0997de2fb45f886710fda1d7cb6487ce8733126c22783970732561cc394a0188fa502a4d1c699134527b623388871112465c3fc86ab03da08da152c0650549279e6e993ac939b184cc2849c58d3a614a4ddc465288126de11795de90a300ec42849038a16240a4d6c05b2775268e0e59724932f016cc314991808227b24c4c62b307d25f623c96b692e7003cc3d496b8cee50a24afc2f327550a061d6828092b3115c997495180ee38322a2c5453045252e3b38e7e927b1facc0b40bd858a02f249bd65f1ad124c623691bc854b0b54152492da4b658aa36fc29b18e91b6601a8e528da31a74bc546018df22b4a1f1c48f2b650e8634c98790fc50e261bf8c5686970614ad3434599060df462b433fa69e61fca0142758b06170207bd2850d490066c3288e68023280400c801080470d2c7db834721e9006623c911304e609bc19b801901ee289a00fc27304ea1264230401984e609bc23c8337019a444c3ad948f132100460088a0104e609bc00c91130676462c2318481149e28bc0668991032e285c1b78489129603bc00f8227019a09c41378aa71072210c49391b307420ea443e8345203900660088a01149e1d6c00c837112a224da00cc38908fa28bc1b8826f04e61b840cb899114260e0c8c18a39138a2494504880b12b210bc4d640118022293c4b58a008023280436c833f003209cc137867500221d6c8c1892510162a9c066833708fa28bc70d892c802309cc11a84a7032e0044011826f0676462c0668195145e2a9c421892723661e843fa930a867f1b7c36898b113210066139826f0dc22644137846700320cfc4f98ea711110cfe13782730dc225f40cb89b71d4e19d44c4401980320e0c4e94019881a09bc13986e112fa129c36882710022006401182752e0a5e24498895f032a340498792f9067e050c1f192fd03ba17d42e2857f067618042a093f09263103413a847d1bb225ca36cca010db224c413782730dc2264200fc0110032008c00f883b13ce19a4531493188ce09bc13986d90dc225f41c182711d4e0e2450c88471112113423e8357145e041451c89311e96268a498c97d04e209d449898af25f2265c4e681a12e5524c620689f313751b661c1826f3166264423386d9081a5b341c38931085e24f236cc6d90da209c413783872e8e24c251cc4673169289e36f86d10ed51b8624086e087131b7c368827304de0cdc1c49112941700d465192a49347268cbac8a3892ab40ec4aa49e78ce620ea4f2c2c505ba43b24d6c6d90da21cfcb82499b8f1e41f24c4c8e9230226b24b5c4952f5125567c083491f1d25461c3837314151db634a87e48dc7162ca82448588ea1fbc20a84aa879f18646e5433f867e25544c8433f92c2065e0088023067e28641e7862b032e12144a8862b0eda1b4437187af1f95121650c833f079e18ac4b543cf94320cfc4c88485133626243f6827104ea28ec1e78a2704de279c1be89e493cf119c24396cb2556279a51dca7712e725cc20b8a3a94ef09c413a83cf144f11343e384029313121450c833f1322129c368801100461b8c3d8819514ee26224cdca19067e264425386d10022008c3718a2713361ec40ca8a7792be46843b6895127fa1fa4946499b890a26443f6899a944f121450c833f13221fb490989898da2004401186e30f6206548d0876d2a79121650c833f13221b4400880230dc61fb44c4833f090a1ee451398ad307d289e50c896b8da2004401186e304ea09bc0cb87af14ed121650c833f13221b4400880230dc61fb44c48991067e28643f68a81090a25ac5138e4723c12a06206846704ea09bc25589e711121e843fc89cb02c24684b368a77944e0f524b5c7ed14320cfc4c886d10022008c371896b13131ec40ca91a12cd925ae206846704ea09bc3e38a2712d6262425589e711121e843fc983307a9286619f89911432103453b8429150e2a04c4a87a10fda466623389e695032a0436886e30f5e264419f8a1914ee119c337840d0fda10a454384ab11121fe411b8161274e20ec317826f13ce219c2cc8a01065a4092543c4852c0a262253bc6d10dc61ec453b876d12aa1fa45408a2f2d6a4a3451d4a778c5e1a4c8d08207315a555a50cc6d90da209c413797470e825f6a4aaca812e1628ba19fc955132228648cc833e93771b64368827104de0e0c4cb842f2e8d0cfe3f6833f0916121c4dd954714750cfe543867508ce1b64139801904de279c41d8867095603343ad8889067e1fe423e89cb145e489c53b83ad14b213bc81151998fda1034543837d1402266c51796d3081e211c51d95472f2226ec0d0983c933711f41e7492d870e24b24aac99112aa0e1c1b8899b1295289e23e8a1986fa28024cdd51d142d25563f6802300320774253895513361034bc8895e933719d423389bb12e6122c8cc9709144d25563f6827304de28644e58aa702c20334b5c87a12366249c446895523a2266a4aac02300320774138840d2f2654cc23e89552af228ea50cc7ed004600640ee84a704e2210c49391832da21034bc9953308fa2862b68c843124e460c3ad827304de462c4cd56b984de) (q (ReplayFast.packedGroup 6 0x413402c902b04de526c16a858d0b6a0be417690771dd240fc28a94bf0f0a23e447e88ff211a04d446b84ff1bf226b47c98f5b298a617c649980f0c510166826802d009e00a481f80590b6a560c38f40598e1e0bcc774802f105600b483b886b1ffa01640f88e2d07e6174a435c271009e054c700820700f20fdc0f080270d361dcc2d6933b0c091dce02787fd0ee64a42415c70f05d60bcc4158ee88e1f1c3c7748029207e21ac415c50d105521ae13d8c8a8e1f00b44af82eb805240fa13dc02d058609ec82682d520560b8c1658ee912be40fa16ac70b290d09ee161802d009e0bac17082d51dd240ac81f8a2f0e16526c0c5829684b34cec81f40c585860b9c38740bd82620964062402d805a420405e81b1205502f613d8f93005a21ac41090891dd200a481f9081017a41ac286805d1c5a1e147ad908d017e05144b840bd805240fc84080bd0e6e0d549b3486ba102209e4e4871e90431e2c840427b84f640ac016908110423ba402b878b211215547ad8e2d104e1e14286800b211a49a48354821808a209c4108f5a90574cec835482785ba1bb409e80b9064e282c3c58529265a4222410c5550e3f1e2c84443dd89fa1cbc05e427b805a42040d8d2570f161524844402d9f9a06c47c9827b20d64ebc774802d027e521481f8029059e40ac0289251293601ec2c68ffd03d2053c7278e1f209a204417d882b27a65b6213dc1b11f263f34a488f5b00660f7481f852f24ae09ec815452f87ba40fca488f5b017204f437e85290a924224c30882110ae1e0484692ad05860bc413e902a87bb52447ad86fd0e4600a4815882724ae4224294832b10be0b0c9568781211906c67e683dd00e601ac03a8ffd1dd240fc014902b005a053c0f4805500160b3ca4d858d0362413417d936f2db21c941cf908d02e651d49a043dd9f9a391c297902b288a40fc3a382fd05f63ba482681b1805a0f74a488f5b028236b40d8470faffe4132361c2fd0e8d14be7e68029207e5244a3e8f5b20d609ee1938039270e3ba416d814100ba58d417a904d04f60f760fd81f520ee4d6c7e640bd8f0a4232014c0bd20d600a4151cee900e24f8c84692510f0a4202014c0bd20d600bc151905d0a5e420439486c30a2241dc927947d1ffa3e4c014813f07ba3d6a361c52f21020a8c82e86f7005e016c05e906b0db23d6c01485d5a8fa3e4a297c2a320ba02f4835878b0a5e1e1484483430d864232151c05b017a41ac16282a3210217549a08df9211a53147c945d5805e217492a83cb13c2174e7ad855521110a8e05e93a920d500a61a380bd20d60b1415189e1211214bc01490808a5f016c162851311de04d444f4029817a00a483542a3868e016c723884f10ae04d427f934105461944846870f0a2241dc56984f929325fa42a7856e87bb00f41a382c529c602e494a884e836358bc84640bd858a01a405e81b107ba3ba4283850b20ba41dca488f5b2c5e42349a0878110ba422492a871f291642421eec1b1017a1c8c03482c507ba417401e86f70a0641dc2ea931b209a14bc42e925528c62784149947b1eb6422418f90910aa21dbc8d6452f854608aca2e83431f263ff403593db25450f7605e86fd00d20b144e4949121123d6c13e884f026a4d0494e908c836302f43918069058a09dc0d88ee90baa0f7482e89c92922422419d8f5b151609f4564884f026a0dcc15143dd817a06c477485d509da0b141ee85d3209a0bfc10580b2836302f43918069005e06c47ad86d9028251cc3788d69068642246e3908c836300bc05e82c52922417437b81b1109e22444f092a51c12422418f85290ee106c63918069026a0a8c11583431f26051405f813326f201cc9a840bd80d2420437681b10a5e3ba436c80bc8a5f42040d88785058a391443583cb109e215c3c58135255222648448df925aa4b4c4e4868d20ba3794417852f0a56553c2bd94c08363420439182c504ee0a6c28685050a123ba482e90770baa21ac02281b1079601ac4278f93026a08aa435d08104ee0a6c7ad80bd0a1a14142848ee920ba41dc2ea803f0a9606c4c4c96a7294e19fc24085b522f902f67ad86ed0e4601a41628e4510d63ba4017889f026a271c4778f930686051405f813100e63ff49fc80bd012d227e01786ed101e213c04a837f254921ae37682c527fe04d4a328df91f2517be8d690908bab1c8c1628149028e3d6c7c98327006a08ac42f97f110ba14a482e925527e2237c84045d38ba63f340dc944b109e215c83b92a911324b4c41785cb0b1a083431c45d38e4601a4435885d113e4f2cbfd92d287bb41ac16283dd05fe4c6c83b860b301e321a1eecffd0dee0b14722904d11c64cd41ee885d0bde485492a85d30baa20bc70489cf226262a26b4d29b258a265a651cfcd10d623ea649c1f703e23f34c2f8ffc98eb002c9244ad3818614fc9404a87845a1a642bf85431c412a0612f825d0c96616a53bc4e709d2298e2a3853b1477169432f43c5878a516251cc00f00160782517c04328d5289e35b863a943312e417c9800942f08c4ac395809427162445e98768733613c1cc4a018d121a1c649439989365874189835705660e64509958108c211e46808c83142e122c24d961d06260d5c1598399142656042308463314248ac5008d010fda2e4433a8a19034210143ed87d318de325cb858a1b1936) (ReplayFast.packedGroup 6 0x128c3b641fb8afe18ac30441ef82322b8a0d8d8a312c2292a0a8c2871ca904b64898f2482270a34a5240c58612010c181402da68e2392015c14f00be1fda014c02d210200ac82e80290a263ba428282ec812f255c13040678ed615348d24029805a42040148ee905d2025c47f84ff11f204d4033906b005641740148ee9006200b484086511f2653141eb908d0e6e5ff481f4067805641740148ee9005a420440a97e120ee23ec90a97f90b1a019a04bc02b20ba00b484086eb260a1cf404b906a817b4cec1844097805a420438b825880cf1c5402e88f911fe4aa427f8db3293a172c0f38638805300a405e8c8a805302f40169081012e41ac38a8029207e00ac82e82ef05e640ac82680672fc2497c651406785de40ac7fe8067005a420438a802b20ba1e2c01e86eb1c8a5f8471288fb11f2485492a92a91c1220bc1e584f50a3a15ec34695dc817b00b484080bd05ba40aa05ec2c3012e00a481f806f005a4204015804305ce031482690770972513c4af980f0b8a60343058d8e812f00a412c4095872e5712014c02d21020b44015905d005a42040148f930dd637e409a88f9297d00a604a9089005a4204015905d005240ac021974f028e0be42ba8571209a14a42a88f5b006e36ec3c79215212a23ec35b8e1920ed0256016882080b30834b19402d8e8e0164774802d04b640fa02cc02d207e00ac82e8059209a0254283906b005240ac37f8744812b0164826802d207e02540d8902b0dfe0bec4cb92ad21190256016903f07ba218c27f885d242a00b481f8059209a00ac82e948905f63f346169091121226b47ad4059805a40fc02d802b20ba00c472282d3036240ac04a805910ba218c90a84ff1146392c04b907703ce07d40f78fcd1ffa054c9c0924b20d6424496992d50de61a3426b93690a3a19ac2c888ce812b00ac82e8031005a40fc283851120d641dc9c0947d017a3ff202cc02d207e0b4c02d802b20ba00c402c889111364aa440b8e4b012e025483b81e703de04e40968ffd270241ac96985cb27f5016602c906b022652047fe411380b241ac016903f00564174018947d017b393c7c94059836240ac016903f05a6016c015905d0062391c4718e0526b23ff41a183d90226229440b8e4b00b2025c04a90771f9a079c09c804d02a6492c84886f326d216340cd83bd079202f4096c13f1f2502f603980bd0259044e016903f05a64d641ed8e050686238c0d8902b25a64b5408990891b8e265c84641138d1a016c015905d006209a472286ef237e135c2bd866b0a3a044c4418811100e392c2ee41138a3a1a347fe826f0056417425f8e450af6134c3358883100e17747088fcd02a201343fd80b70226004c7c941518afa054465441b185d600b6015905d0e561d1c16182f705e20bd4774902b209a00c401685070a2241ac83b938128fa3ff47c981ef07ca204492a947b0bdd00b60168fcd005641743a382f120561bdc17b8ee905ea4134161827103f641ac02e86d91eb606c4408925504f506c6015905d00621944c0e81b084f700ac82e874705e240ac37b82f71dd207ec835805d0db23d6c01882f5209a0b0cc02829321120c7c2a8877083f700ac82e874705ee3ba401882f5209a0bc481582c303f6204490a9255105e6014149947b0b1a422418f933f212107ee015905d0e8e0bdc7748031058619442ea402d805641743a382f71dd200c417a904d05e240ac16181f5005a215c27f83e51f260164a3e906a80b3141c642402d85be06e2015c02b1dd20164840802d270e40fa016c1fb005a0164840935b20ee00ac774827b0b92603c3058ffd005240aca44904d059a1b7a13dc059210200ac774825b85fa0f720fdc2a30057016484083a91ffa00aca40906a805700b402c908104f640aca44904d1c8e013c1d48ffd1c4e40fc169815326b641dc0fd826f0a160fcc7c9807330be004c7ad80c70056532495c880f0b9604d49ac83d903ca096c2dd949a87e709ec81580592102391c016804f07523ff4713903f26b641dc2859489209a0b4c0fd89c7027e535443143a9805a0164840935b20ee09ec8159489209a07ec04081a104420ea4835860b301e214c81f82f105ca2c621d4c02d00b242049ad827b2056522404081a1044241dc82681fb0dfa013c928948527de16f42748017207e42442c682d30d7a0e7c6f69187032909ee02c908104f641aca4282ea84f70b6c016805921024d6c83b850b00ba0ea40178029207e09ec7fe81f1012e2044407925525524f0c38d908d07e614bc7c943f386aa371c4f0908884f700a481f802d00b242049ad907724f6413413d85bd21210ea6016805921020a9602793ee84f71bd40178e4107520b7ca5941b19ffa617c7c94059805a013c2de90910dd209ec02c82a5104e3ba40d8902b005e51ec92a88fb07e6560c844877f211a17fc98285d28bff14342e9c55720d50fce0d8902b00b200b42de909104f6209c774802f28f6495447d885512160ea42c685b50d7e145483b42a5a07e00b415285b529360f76014902a854b41dc15285150a123ba4176c3dd20d50a9602c840d0e7200b42de903f0e2e424413d86e9009e391c9e682a514b2322c47c8ffd026a054c1768ee900da0814013885b0ee641ac1818df924ae3e4c29198590bfe16ea176c40d19160204184405984f600b42de90910dd2)))) (q (q (ReplayFast.packedGroup 6 0x19bc45d898f096a2132463c4bf098a130c46348bb9176257c6b444b5896a18e245dc66f12922594308884d0c2a56e44c2484d8cde252444095b9131d19be4b288811192295c59f88c912d2259433784bf098a213445d49699ad22594440816902e225bcae68a28917725a446488811ad24a0c3ba88bb14e2130426185650d220414a0189b492d323244408d6925061dd41138965098a130426198931176158453848c992d2260c34789650cde089c6b498710f7223224c1c9650c2a296a4b4ca5b12ca35a430a89831ad237d408289650982130cb5781a1120219bc25f84c530e21ee42ef88cd1186167c0b4817112d257345114983a50661c43ba87b912a626ba4b6d43d2df125964c18a5115061fcc33b86950d7218444408a8912bf61c43dc92830eea29e44a9c4c50982130c34685612c0e1762464c4c509822c62454c6ad0cf64f9ca75822d25062b4c2d448819ad2257c4b288a912be18bc44089ad12be18ac464488192be18ac44088c99366257c315862f12da35a426098710fe64a342fa85f1146e069c7f9488191522204339895f0c5e184425f84c50b3e232442189751bb622a2440c95311012596b5785f530e1254e454895f0c5615b4530866f097e1844262862f13ae25924a4c7f31ad12206440894c915322a44c948c78cd614d44a4859e915354546b44881910229a452d8d6912be18bc3158611097e130c463896d15ea22a44578953131653ac06686710a69254e25f84c301a219cc29a48c79ad2257c3178611097e13143358953118e167c0b0952513a6264a4a9ca5b1ad2257c3178611097e130c45588b315ea14d406680d129d6254a440c95f0c562a0c4af862f0c2227744c98d690cf24f9c0b086bf12be18bc30884bf098a19b42cf88c71156220457a8974910319b44d4822914aa131426084c302161a44440495f9ad21a4c4af87f313f1257e6c78dad0a52260c25f8dbd1b8a292c4af4dc5a0f2417ca87927d09ca420c02285151dd536f66c78dad149626126c7d2830fd236b434986b92b7219843ba8d8e9b771e248324dad8d2636b43f486b90cf229a26d9c3e7263936b63f98693097e41e482f86b92a1e151c27187fd14c21c1c7e785992125363e4c98227097e131426084c30ebe14cc4568a79243221fc2b28691020a500c4de4d69930629424f5c4c5098227aa69fcac70e7d1b46a0194c50da132a654395e49947047c26990f6992719e48c441fb8d2607ea642c4d7004e137c2e04983930632142b68a68833f1a3c0da8e6b033e176a643d6070bc532161c3894c98eb13e492486c90016139a616c4e712d52f3e303873307ad2ece27284e3001651525acc4bf098a380c3d392b2967f18545444b1991e252a257ac4bf0982022c28b4ac9a8b6167a533c04514b301c40564a4f98ea1392525c4bf0986255a517c7752b19285e33d8481230a1c6c8be498388d219c43f6898293bb27744ba4983897e130c4c14a0b872210a471149eb91e223342ed49e5ab3a1d9429cc923116614e24eec675097e13144ebc1693062376a4e9c675097e13142cf89ad82d225d2426c8c30b3d080e3478229098a130c30b98930405192611484c50986192442682528407233410149839cce1d7cabf4881a9de22024b0c75f2305257e3f9898292af1d7cc1d49358fe61ae2441d52b1105080e26284c10352176a044c089083e080a482c3e7269123fe70789dc91fb153413248fb91f644b4283914a91f7144c286911c91c3238487048f99c3658f4b9648f18986131441448ef88ea2282472c6211c0656644928643117e2602471c48101d6477a467c4691cfa55c2452c8a50826105c69e48a5968e103c5ab48a39b26187c6d3489f8ca25024065486b82ea194242dcd530f4e36a2429c6970ba60982417c5492f0920ae24d842b2bb1209e11694430cbd20866ed86212961205e2e885cd200d205618c80ca902712041234811871a566a407c4a323e9201648289228f7b401c80585cd20111dce3b987bd15ea05c45ac47bd82ce05ac5e7477397662cfc0b48d3e8edb052401f806b25ca0f94a3b4745868e018414f471f875a1c7a39ec7930f791c7e967827e85df0bbc51740118022285a1d0c01107410cfe008833e8e370044c2f47158022621a387c01130691bae00898568dcb0044c3c46df8022619a36cc0111bbd1afe00898748d7b0044a0546518022479a314c01124b1004e00880128c1b0044c0a45ff80225ee22f7c0112449175600893c88ba70044b4945c980224c7a2c8c0111d1115f60088a668a9b00449c2452f80223a1a27ac0111b7913ce008961689af004491644d3802248ba1f9c0112b0d0f960088dd487bb004495f43db802218321dec01111e109ce00886e4804f0044013427180ca4d72137c64b04c1096e16d8f0083630b3c77c419790260b3c16d8f9680233714008826f04e24a9a008c9d3002209cc13781970dc2096c13889d709460d5c0a383bc832f096cc598934803f05141ab4011802213cc23c91130eb6000400f4011832e004452741978362065c52743bd9b8a0c121d4c72100510d06bd78efb07a500461be801085e3427c17890e905923cba178c2e305963bf2176c47f15310bae1a0824085bf279481642d39d620cb479d42a393d6567c85182d721850a4e333918084f7199c4028e0284b708b423d801e84b3) (q (ReplayFast.packedGroup 6 0x1fbc33384c50986167c53495cf286a26f451882290d16575a25fc59f2b9e12fc34589bc897f2944ae78a830cce12fc26284c3137a29a41148681286a21fc9f38a31118215f231ad2331be6579431a8a4113d22a1c52486498d0e5f5231ac24508c606143338611098a130c3f7863504521a2c245864910fe0684443977f043918d6af280cd048a11346f992330cce18d4b028ca9125d18d6122844d2bca29a4b9980e10c6a26d434e85c904c118d630c8a5a8b3f2a243098a828b3b0914af2844f089a039406c89468ad743dc07686810ad515f60b087a70b4515aeb998175119114d60c194512b6e19440e4809d0435130634d857f0cfe08b412f985d277e13ca003c4812aa5001600280071325112634c857f094a13cc749826508035314307423f8e360982003c0071511080e3449286800f19bc333820304521a2c00342038cde080c34c8667097e130c52889bd08f6126436c965f150608fc518857d14d2260c35488e9115e55ea11fc9831315080e33786670fde26f4ae78975047e28c4101884c847f08fc2068417147a0d2e25287c72b7508fe3f7844904071a2453c41b78b0e073c0bd90a4800b264c101834b047e15ac3378687130a079c25f84c3000a29040db822908021a8494388e913d222bc24095cb0a6910064d387e912de1ee40818a450eea254a0dbc687000f23c49ef40058d0e1b140038005098a1b0426086350fde257c20088e71196594c2ed83e1036e20cc48887ba8a7312fc26185392e6115ae337823f2fbe37cc4c2856b130a167434384c50986167c4ce89aa8b3f4f9c32584c109861a8c24b91a3034204144808a5e8b3b1a1cbef80cd097e131426084c30a6a22b445888af119621fc46288e9139a08a42ce86a103421e843d387e90d4638744d0456b8d0e033425f84c50982130c5308535115a232c43f85db04520684332423f930a12fc26284c302c206040c281830ad625b4066823f0b3e1a1c4148a610a6a22b4457887f11d208a43508983136520a62cf8687094e26a22cfc4b514fa231c532456b8306061425a859f14fa28ac4c587e90ad6220a2cfc185030606040b08985097e131426186871052167c52387ef284e1394717459f8d0e12fc26284c10b3e230446188cb11d2594c3dc86a112df1fa43f78cf1134d25b60c1818502c212d44b68a6514c22884343898b12de1fa41149713135525b623d8183030a05844c284b5097e13144cc8a7d1456167c4c587a7118a1fa44908dff0fa227ec3ad896c9333482c3258985098a130c3438999137a267611494249333125c13082072971261625a86670ce229924a6c1bd038e19424a3d46f1282172412e493992822a02497c4bf0986269c4ce89ab0fde27921a5c203096a1a041a58dd12b4203b48dc90f72e6605d4464892f110726e44c28a7d145608a4441492f82c224bc4d387ef12712326123844d12820974c2e81c1119217224a0c123023e009a49cc4c5136656644d0492f8d0e20a611486670c6a26621a5c2030cde1a1c414834a8c6b1fbc31a48298452130c262866728490d2e414834b1be6253449789a706f62672497d733135a5792414c66f105226944a3892f286a24e44c587e90fde5c4c4a049a590521a044d289b3230e5ccc4fb837b148e482c4d6c0e112d1269633786870d02461ca1a9733134a26a633384bf1352220c3d38e2f2356390a4d4c4bf098a28749f3816127aa167a4d2c6670fde2d641bd89de905319bc11486870d02199c4f581b5286a130c2628667105223a44af86a50fd2266423d94e527ce28dc0b0896e9333291c4418a1c931f12842a6825c931719b45ac4985896a1a345394883897e1314261866d0f4e220a4b7c4bf098a130c3318ac892d317249a84203840625d24a4c1232c0518d626284c30452509a101c20313251126333840188d21122101c9490cde1a1c10185cb0802294425f84c50986199c3f78469284e112431a8e2f1c6e07ac2da8e06909b119420e8449898a130c07b8449284d100623d81a9034210048be867f0ccb1a8c4d94401834206a44b78687097e130c4c2884d2b4210044d989ab0cfe199490580cd12d110060d081a9130a06ac9ee84010c1a2a0a4c2c47b031e011c4d98247092e09ba426c161034206a44b7847b03561a1c42693dd136624bc4d2867f1bf64b9c90589a1019a26144d580e1004e1aa426284c111ce23ac46588372ca602243dc8999085657ba4c2c4bf098619944b4c6a5309a14d2426c4c109860414200860d14da213435444018342005c03b807512d2066c2008a3692d312fc260896892df1fa44c24969a0a216d483049498cde25244c989690fd225bc4c2d7131379260e3f4971292df19bc4a484c1098a1a1c2ed880711d6257c34384c1134e199c4f586d11c6525a633784c1098a1a1c2ed880711d61aa24b2c8bb2805257e33387ef0d49252634382290cce27aa269c4d32729232632a889e9177048c651488188f6125c36c4635896a18d471b46a3892e09bc9f3420384061a8c4de484d9172158a351c66d098a13044268cf10f7215ac3439653100e23ac351456b82061dd467887b9096a131426084c314e61a342ec88d1101250042b5484d8cda16342e584b5098a130c3f48637109a38dc3439426909b12d426084c326a2500c53981a1020a2402337ca8d096b35a44b2858d1102) (ReplayFast.packedGroup 6 0x6600c91809bbf38946ef8c249c4b042c0868bfe9c4311f48e44dc59b8a33c270fc3872c4538760fb8eea9c331b94c344e098fa63822536c7ad14d938462bf860500f64cda707c4f326a13836394860a9c13252c3724e07a4224602700c387179937fe47487f92d9e30fa3fbc7f71035232633488c89bf319a43318bc89bcb14148364ddf8212340a6ecc6090c0a07249344bcf979e500a6ead49b06752f3e0e2869b179e4c626e3cd7901a22f326e2c5f526a1280e47488f3111a280a6dec847232e221c5014dad808a4cb26c7cd8f1b5a1414bf64dada0c6144c76e4d8fa0a241542868eda95af08c4b3e4aab808a013c10d4a9f881e5722534ca6901c6009a04dc09b15562a7c0b38ad69ad70c5c19e4d698d3e15d204cc3130131338e19e833b009a4b7266dc6c90d9a1b2c1ce929899631a2cbaa4ca98e421bdc4824ca38ea62bd60638526914b2bd44528d5898a72ce43108d2898774dcc3f24af5914a2bd2600c1d903a2009a5acc69f167f1fd4946843d209d2c663fa928c95eb2d3c20e8d36959333fc20b8b38951b50b453c4a899a7a1e9c6c14a87873a1b5415f4a858c9a515a541cae50f4e2b62540c63d20f129f622d8e5a94f30e442054a738ed21d9c1394a6994d2009a47ed2dd019523ee25088fc91cb05ac47244bd91f612f2538d61f129529b626e97c494d34b749cc4a658c9e032a530d33b298a47d252fc01d0b0e541252dc43505060284af34a4788ca5a6250ec1c9148d037e06f8a1c94af367c3108b6494ab12043268587102645f4078819a94a302b4951806b04bd292e34d84a1234609840e7854c8b1f445435345338a3a163c2994a49987e1e9c6094a47837e009a522d2dd08c1290619b833b0df253f251ec7a716d128de2088b1c946354243044a2baa124cda12dc25b214528a623694f294471a2c4068fa49443005c005819a8f531ea45b64a1d81e2009a4a9c7f911d246046d148c7921a5a7c2e948c58eee553a1b5c8f308ca5a92095cae702560dfc675412b8256550c4fe412b9b5627f4573812b06d6231424a88c7086e52e44a948c7870a0dfc62948c586e60dfc658436b9b561facb3389fd118a2b9c09589fd06d6231c50e436b856234ac1b58c9e943b0dcc6004a0388d25b4c4f94097837605d404b49fd95ce0e1c6c349fb937217fa4fbd69b26e527ae236823893d31b349f649e58cf21abc32f49df80da07924eec0450445275e1898479240e0cdc38294872d7a17124e9c75b29552736a7c96b0937b18c426f85c492db25b46a849b989025d2a4d9c0f3241925b63d38da692a71fac573895312da26ca478c68b11e126d6ad7865e93671a24bea8b9e935f4604918968e935b1fe48ca4985892e52e24bec8452511258e36a86db0efa3a4a48bc75f0ec2336a485c18101e25f7a3d4c41d1aa11b1e3d4890b0d8d22a61be8cb080571fdc4274005800a00aa426c00512c5002600280088fef00143fb46c7800a1b1a400c00510011fee00287fa825726140954835890222c2095cb6d115204ac6c343f19366310a095c575135a2f944d7812b0fe626d494198710ef61de4aa287b9092a2b9c23a8da31b26310c348808b06fe33ac23c897d0626103441a8da713722134b7883f10a5e53c405984dd122d26e64a3878d000126d63f98ae7250661c43bd896d092a11e44be831313720fc4a7889b493734b0c3e4873f0f3611844dac0010f163a6a095c4950cf21a5c6fa96af025626d435c8639250661c43bd80b507f649cc0f089372fee056c29d85c6936b1fa4b5794e71bea04ac117849515ce26d44dc896c936b364c34b86790d6e26d24dcc49508f20c4c9bd93e8936b28e449b80ad0a761e424d9cd2b2512368a4d7cae706e634aa4d6cae717ca19d46cd8e9501a220fc459875f0a6e368a4d5c69102164d924d4c66d0f4e1f424d3c48f034e05a496049a58eb65c0a454c5751152361a4d0c6f91a7d2676a5387fd23c5266682f89938d6e414a4c5c6751c3526161c38ae693071534b4f49758d122f6a4b7c7b320e9231623c88c517c9254e4a98bda918b47b447488c492db3984675495f8c765eca4a9ce6119c5251e9659824925f11bcbf14911882e4a7a478c689187523267a2813d2ead231ebeb8d2a909b35ac4268d50918b0a4c6d148a9aa4a53ac33d822d0d2a4a0cc3887f32b722b4c45495b10cbd2306250989104c206ec2a648b18cf653a48be8047115f127442980bf2479220e249842b297121d6348877702324a24920954e909b21d494543cd88fa0a0c1c883cc906711e4a0684250a5e0a3c9cb482986265c5c6808775020a553a3ddc11111d218d63fc919d0c6919be24881192fa518d600284750cea272c11c8e67029e00cca3445a38e66168a224c6e50891001631a80050cde19a41138a790d1223c4c0146c58f8e0092360c70709c519963f484b68c6b1fac33745a3a44e14042cfc077121914e623381b50d1e39da25ac58513f91006749857f0d3a10044864005896a0014546423f892e1a6c11f8a84898b029cb0c80a1004d12fe34d84f304c900160028992823b1b941d0986909460472079c0e101e6009a002c005097e25d43128a5a867f129419f44bf800a131425f8a83246637ccaf280cd14a2199c3f785390eca280a2bec68b2fc51316002861f14b5130e95885a2897f18d45418635097e))) (q (ReplayFast.packedGroup 6 0x8dc066828302c2401a9d3cb2b2ace0c4c2348927111a5e7c492880b15f608e406688a523a62c729cac22d090202629c3caa306f62caa54bc387152d4e161c38aa2a6ab2cdcab38b1ea6a72d548fcc67123f11c7e20993531c350c769aa831c8deb1bd438f418da6a22524a0181cd0ca206344a04a8d8cce5cc2419c391106611f454653598632009a9a9c16726a5208e24080eb26b2208a9c1c687310523d665388f497ef0df45fb43dd890203ac1ee5381aeda18dc3fa9078a6f70df45d05379824e15ca9b7c37f19a14da634e84a527b111162228a10a6cb1dd46e75355a93e4882559c1ab03522aca0ffc161031e05f40ff81a111f50f769a8940314720f74120526fa4a63a4a910d69b1d251b6634e86d89cdb373c3fa9220951b46743fc935490670a0c23e8e6d062a127c1c8822f28fe0a3c146852f0ba63a4c546890c804b127c23e8391045a118418a947f084a58e441997a1004a01e4937535d86da2fd2966c31925994d6e30d80f6904759746fe82410c9605ec4a08822a6b303ac240965d048225240bd92dd1cd94d3e07584270506474c94783150baa027c157958490a3214465a43d188b611441e8485190a2315a15ac2b5147d208e12f882302954d26093969131114d1e248988aa67f15fc48e4911890e122c60c46d7891624420f9c4670cd21a2c24581f30d4a03dc36b97729cf7119c73d533d882e2b6a982cca3260a149a73dc8f3090e105c73d5335a4b230f2967d2cf0b214cbe1be8b2aa63f2cac6f18afaa63b10c4b5b531b821635fa98cc37b17f94b3624d92cca61f120407591df0ed6120418980eb1c654c2e18986e0a60f0df45fe530586360d6297cc121024a009a974c37d198527b6268957c91c7126c1168481062603ac47192711c66593a0fcc37d172d07ce23381f913da27cc41c81f330d507e68bd846713da07e44f952e786fa2e52972c4412ea2413a870d0e1083e4c1a96dc31323254b665fa827917f94b56075924aa5a7069c2479212a59f0fcc71952bf8c3e09ea95ccb4f071a2d1a959c0a50609464e23d80eb0dc2464cbef52b181a603445d052adac9224f2310cb2b0c42339a955d0b719694aa6142902aa54b051c745529f985e1894586529ba0e61e1483747578eae149a94cc73b1a294a46bda814aa50b18946c64e8d9d1a2ce293dc69f0add1d5e3ab84609f5b5d947d68b5a8daf07ac36b5273882e5f62713d2dd1c4d41de00590768a73123c29c476d8eda4caa4f6c66913d928ce20e8a32a3f31fb48fc43b388da0eca1e4c3c92c7d29f623e8a7ca4db11f4ac84a37882628da4dec1891379497e309987ca4b31a24bea48e1894e2382429c49d10a5253e30b894ea49f1facb42524d86263402428c49b25b51bce37988508e9704e43a5524ba7d20c4c24a958108f24b62920c4672d9948f623a98b69cef122c73b4485890e1212917c2e124d91c6624587188d7b11f435e46bb858a1aea916c48909163012913c667244b11a407b52158cd2119c07b50fd882e43f2909c167258147e63af9730994b0df465251e78d1230f2662c315062e149a416d59d198900264168008984b1a243458c24a3c3105c66449ad881a26b28e8c5f5121943f623396ca9ed73dac29890fc9c1f039c06d8e0ea39305a469c51a389e60982726c0410295299634d857f09823934091814509a519fe1f991d2898319fc34d84c101ca61720dbc69b036e299407280d9128213cc12f4a658d3606dc0c6893909e62504532418d88fe06341204ca7a3460dcc1bf8ca6a3470dec1b78cb494cb468c22b8a6530b946fe0a08ed886070c0c1848043015941ae34c955d0f8e41aa716ce2d123910060eb87c7080126b68ce89ac83df07bc55b51bd8e5218120f7c1ef15a946ee3378ae2a34b11d4bf15195a06a0b3c76f49adaabe26b2522d73f1489425684a877c9bc3495c6f08338a31311e4ae349058e422412898c2e9059e43b2889c2e905b6430a872c54b0e193a363128d148e230f2c38883491d1938967128d2502163012852d2dd066d407621b901ca13f12641d0509188f2424284ac31727894246974833686bf4dcc1af508d886e0c22840c31301ea0c4c8f882ab0b224394534460f8d321f4c3075077801e0a14543506b86aa101a3a5c0010e961d6c99e410d821a2fc282ec4d70445413637c96d4a07f193432586069ad74d9c6b5503b8d325572815c4971bd6583c21f84b0a03b10ccb6d500ba9565f12803d28f23a53ff62bf8fcd1f4a02b27e6c045008217026b5cd6b0ef93e9603680712aad3e5e5538aee9f270c247c7cac71e893d2e99d8f4a9eb70cf4719876a83a34ceca848406812b074404a4f4bafea3d16184938306013c9618483010dfe4a7277dcf91027e3b9a774d6610b853ac614383049d5b152c19d4eaba0de0b4481a4e95a9021812710ca731c413a2618984792ac6481a0f1c1e31d863b640fc8ede9d0f192c32a85589cff1b24a0f4e7d8cb638b272dd4c53135394e189955b015e010cb184e4fb04e41d42cd90529c9708c49264e47a9fe0cea722c283272e474a721c109021a2c22720cead05a23aaa71bcf2d027e3eba719c33d0e0a0cda52ac57f14a938be9388a729c5b5c842304e27804e037c0654e25821a042461e4de58cd2187cbe047d1a3f21f421d9c38d02ce0eca6edcde5210526064c088bd1bb5) (q (ReplayFast.packedGroup 6 0x1da4375828d08fa0cdc22d93f303421a7c3d783d502c24b240208fad0c7a3c34778989717090d7e1af8a908ccb0d9c576435f894a0d7c3328477231e0c768c69403023e129434e965f26a228e418e833f294a21a2332c35f0d3e493c34f87f51ed10d7ea01811f094a1a74117927b0d360d7c23b86650cfa5a0c2bf819309be4d0c2e383bb877612c2332c4a508ee06dc33293ff97324ffc34483671302339a9ffc36719c92e661b38ba086bf0d2c93d81b70d3e2e643fa835e97331a7c927974d1bf22e649ff8d7e93ef1a7c93d87f51ad50d7e34e84a5045e040c678835f13ed4ffe66886890d4a23a43fc80fd1b054e4e279890d1ab625025ccc3671731274e5539183019a274a9b9cac72725251e252822f020633c49b9872d062e251a9fed7d5189546466c386191ae122d645f88b523221a829fdc61317c520b64168d5499a749ec11fc68127ce08fc12349b9964a1894669448586e2121467a444989be1374224446b890611aa49cc0071bfa26e40ba864f12711df63be872f0c094fce29e96829cf74fcc68f4485890a49ea53cd4b51946592a242c37127be121453c940326a24e9408f85c907065d046304485a7be0bb41b88bad06e239ec3f88b391a5661dc47488f3111a349492c848519694fe692c8b1ea7e74964657531f8cd21a946e586891a4139ee1b887f1069619a459c8d2519fe39ec8c04d6b81de11f4678810318b71cb46b54a79893a0e44b0684290386316c4a4931e86bf5a0c290835e86971294b32903b06961f1c0eb8a79084e50b29f6c31527314f7e1b8935b870e2b52419c161019a397a242d19d140e1e84546875b0ff2199c419917b223e33fc0b080cd090a397c63051fb870e2b6282ec36315993da634f85af0c7641e23f7c687090e11a43f78667082e4d6a726c7b71883011c726431d845e0fbc18e846088d708bc252810319e2500c6209350874718b482e432f8cea11ac06a832f2b3a246c492887d10160e8a720c95906b1321633e8c848ecb390416782e91ed10cbe3b280d5065e5672259c47b096543069b386c923f5111e2239728a14306f4b7e48bb8d0237f2088c11100be18d2260c8bb09810b2e1658ef721820b5c85053dd889e4fca0afc44f02bd43ae007800b03c93cce24184609883527c62042cb9e660b2c1718efe9e6743ac1648f32a4d741c477181f71f913ee6039926b0ab93b0e7e28fb903e23b0a9edc04f09cd4f66793915905ae438a8ffc00d23fd4e2e9c58daaa593054c96453d785f215740a54e9781ce3a5a9eac457062e0e829e9cf0b1a120db464053cd94721eda9e5c00b03294f26662865ea78b18cc10e41c7838e06f41f953c380f20882937c77d24dd4efe10c80a92d154eee4269246a76b0484b0953ad872e05e4ab753ab86ea0d8c62f53a9a61250dc0a553a7815246d29c5c61d1b294e162918026a6ab154480353538e8e41226d0c68f0d2236829a4d38b08154cbe22d83952c9d4c7e08f80a914b60862989c3132626279a8e0c42923814bae316821a9c4f0c4c975493981d6250449c81c11c4d4c4e24089b901d60904803817525f14c2e18991df066e5b5c0a552fb81b60fcc50e809d04412316462923f2e194baec4489790942049c0dd81c126920fcc80351b785525864926842f236d4ae63fa91c492e756dc4b997ad2cf20364947c09d004d471634e84a52dbd47066da83912372060c23f93d7262546de0928121313e009a33fc3130cfd468e348906b82322312803c0a90295296e0bb8187004d19fe52d867e9f3f10bcb7444b58dca12d27cbc283086a401a785c38306e2317a136c62d276909ae135826d10f939163af970d0ce25b22721d5590ee12c067218b3302162c0271ec46f08ea2bc26f1d51d250661c43f9872d296a3c643e44b63a36e0c125afc68d2bc52cee1b8836716452c4e346851d30951a6e34d91a296232c4c20a8b1096272c4c20d8b3a96bb19dc2e14b53ae465e7a5a6c47523892cc614191d31c8a60ac9474b2f8a5e375a596c33506092c3e09797cc95432a8427c4823a5d65aa40978e888ec706dc41146738ce61d8c06a8de32a1614da57ec52f0fcd2bce1c883d493371e1c4cd4539881e14e2575c73b16392a86c2c884c952f3c344958f0a91c32bcc5a9817116792136397933b06b50c864708b56849f093c54b8b30849f0dc41b98a9a81a72dbc5af824f2a861dc43f98f9f0ebe0c84a8a80ff1eae213406980d115d90c861908b3915230d9c5954321892a5474a94981b016a118c23b878f20f653c4a638e3d2ec62c3459592b9263e2d3c814880b091e0c82426ca9101aa2a52127c24f10531fb45ab424f96ae093c5ae93531236249c90c888d06e22cdc4268b63238e2a84414984f161520a61b88b3706fa0e0c3488b2910522c6a426c371166e1d7c2348b4d2d96291c1c3837d2b1e2d145508b29050611f4189930b066e608457c424f849e2d7a3d4c14f1099093e5ab938515d6093ca6b951d1619093e9c2932f29ae122c234875f1cce000448d8927070647048cb888d095610341cc8105049e09540d0868f20d61ea2575cb57270a19c42348e67124a249c405888d06e22c3c59c951d160a5b2c1be841525f62bfc57e847d0506559c92e94cd15d52c3e493888d06e22494405846906fa0e0cbcf840d274e2cbc58f9355161e291c5778f97165a) (ReplayFast.packedGroup 6 0x172c34f863724f6186c0ef89671372306c0d58ff493735f1c5bd49678cce4e0c474919d127a461c5fe47f78c42121401087f712ce0dc4583866f16a1259e34f924f06e2186c93d88950cce4d1c9c18b7511d223b4be384750ff246744558c27046e08e43e787cd02c203343ad87a11cbe5a8c5f684cf18421466047873b0a3122568c3927a8fef1884242802116761e8c34f924f0cce4d1a3bec4912bf236ba310c48500421fdc3108967264e2254621927b0cce00646b481390efa16bc5378a8c8efb1df45ed4967890a18841b38cea8efb568409546218fee4c9c3fb8b8517f212143f586208d8b1b1449e8b2a8d8b1a2cbdf86c51302460c3b08cc68d8b2efc5cb83bb1775188693d95a102721a6431080ef2b0226e408c86c50c221df452b46c58cce1244bb981a10d8a27c4bdf8af712ce2a324f8ca35151a2ef24dcc6670d3249ec2488e150c2226e43bec57f0cfa29c43be49b98922199c70a801914ad1df62bf869914da1b943be93208c4349ec24886210afe19f45928c5302322e6c4f889b91519314e333868b04aa38544238611169a2e82592c68b2fa92636345898c8c431244345866706ce188470a86a5023223a45cd8b252ef633825fcc4850fd6199c51191ba970b1fdc9938b849727028c9474b858fee00846b48b0d0fd64cd45c2927b0cce1a645c9857f0cfa4a7c35488e90ff246745a689cb154e46cc0b080cd0f42486c26e84df17fa560453b4b938fd62e1461f884113012e1693d95a116f52dde92c8b08964311d43458e152ee61a9445ec8bd0f512c7e33395f506c604646724a438cce12443458e150d4a5dcc08c88e9178e290c3fc84750f512b26334866316ed1fde3f587f6951b19a4248868b2ee63854352805f021e23a48ce91c30c691fde3fb887986e212123fbc48510f235a43fb8bcd0cd2281e00c8d7e935b57e4944493fa30230f243cc021090a0dc461547f785da49ea3d1c37106ce2fe2242c19119e90eee30f8994871f1fac94343238c26187c688431d815256120d9c48f0d16199c35297731c2a23a40d987f90c6a02e455341af872211fc0c195b7129a4efa0d6c48b08d21a2c11486670c26497c913977311ce23a41ba81b5035e46742118a07151a21e43d18323071d05be334848b0d16239c47491970ff21aac12a917b223e017c0d6816f077508063fb8e5c83230644993820103220084602868b127e342c234837d2fc632d468e8dd301de2eb44d6831d1a52062c7cb8484935b11f4245868b0cce1a9490a89ad11d11ea602f87a9046d24fe9ad8d0a8fe3296c1114485870631821ddce5d01721fda18ec61f1a2906460c88cf48563186c15896f483231fac010819116723a346b4927b2b422eb43348c050d1611dcbdf86a519fe60dc47442b1a46224fa0c8c0211ad2080493d81911a160ac473483bb16710ac659c8c050562314c602868b0916489c2108ac9269e31820c8c1910d3e1fd46298d0b180a0c74694848b0cc65efcc458ca5251a34aa1ddc2b1180906460c88d0b180a0c740f9834b86fa2e4a18ec37d163d0ac60f98bac84031fc468540fd916a2492010c485004203f467a964d1a1503f601084851ad233d493d8d0b092e463c23b82ed26a2068407e834b231a12c44fb93a5081a2ce43f582b1175a4c7c4758837040202047458c6081fb2ce465a8b2105da2eb42388669092e463c23b80fd046e39ec0b0831d0cfa500c08f869d08ee125c117968327264d0c26f83bb24352c86421892712790ac630d8d2a80432c8401084851a7a2e141588c6986da31ba5c2c36719852c8693d8021168e00845c28ea3280604149a895a10d3a2c8423c96fb0fd232f45dc8669094a12c408f822f1ad6174cac983fb07ee3a4c9b98c690cfa137c6a4918127e623a428d87f9233a274c32f4c698d3e066431b976d2dba3aac6344d6b80422e1475193512b422c8465e8bb90d3e4f3493786372dba353265ec4792806047c34e84a52c1e1a6c81593a52e06029414287691a7e0c12590cb851d465684a01811f020a4d44010869f1ad64b245908cbd0cfa49bc2e980e909be1fac33492110d124fcc477851b3059484665d8d45127a48449c1526f8cfa4d4434e84a5279a24dc778852124de4ffe36a96c4997b2c8434f81990c6e32f2964c0211d462e1434e9403020a2c843f595a11ad619a411792c92d06146c6a493f38d121ddc8c088b90acd4b26ad093fe997b5b741b38cbc96430d9c5904ef18d3a129433e895f126d3a8e1b9802115b135ae1b38b948f3b1e741ce4b858042121469e4b1788e6330a576c309018a4a8a1afd67f2f99008624284a5004247941af45a38b46501c749435f894a581434f835f06ce33424a3d4030d3a1294751949f22fe3a4a1afc47d0fea251a1a4c37315b9008625284851ad20d7c23e834b0042463c8c684b1069221a24fbc69d094a52549b98e9290d30db458e4349a6a2129434e965f03c2056c9328a3907ba4e94117869f24f60d2433e865f12be0f1429e97c286931a7cbb686370dd65b7481a834920e64dcc7558c9a8dd70db45c8402186be0d2c23e8021128d0d2e23e9403023e4d4434e84a5045e06dc93d834b1ad6383c4fb869b274a463c14684b11d2e0cdc206876908b63824b2c8e93296a1bac43493f30d3e1ebc1ea92c900823eb431e8f0d1de22c5a434ce9724f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f92575c68b2bf92abe4bc8cea91932e844648cd09527372c92f8b9c93032a4c592898095271bbc26cc4d919a129be664866714dd135626c84d4950357fc6cf4a71999229be24787bb19c925e63098ce689ab260433384d50dde29bc4bc8d5894df5c64505802c89ab1bbc26a84d915b92806b008b7a8f3f0ee45fe44d589aa1366ada802c89ab260434586670d4a239c8cb802d09b2135450086ef0f3e35fa500c18308fe0e44214968a89ab260434586670d4a239c8cb86ef09b226bc26a968f140258045ef4a0189aa00b421984770d16199c35288e9140237745d04a018cce123c70a810507b2125422d962889ab00b421984770d16199c35288e9233a2804b0097b70f422f0c26a97c8940300b4664839109aa5a2a4d7ccd12c022f3239ac3b90e69260637788ab877200b439ad5b518551bbe377838106f6315a377c1931585136601684d9085210cc20683b90e6a184437781832372086c33081a1115626043428d5893031a2c2348e768ddf1bbc39a802d09b210a4219840d0cce2604333868b0c2211a4bcf8e77111206843fc821b02c245ec55697cb17bd1cd6377802d09b210a4219840d0e691bbe01686ef09b126066ac8add12f326bc6bf48ab956e4c6461541938702064a3ddc10b19611cd6333868b0d4a239c8cb87351afe2b743cfd68f1ab11cd6345848b24491bbe21983b9155d1b160da8e768bdb244c36282be8b5f2d3447444d5872254b426a8a5a89b35a8401684d90446060c1dc869f0fea3bac82782e514de210456195fd18ad136601695b50c220ee434f87f51dd6413c55782e50d16199c9fe95f5027e0df455c44d584664b321e1d889038206ec4bc81270942028c0548a928773613c6b44345841a4d42164c34505920de456643078b223902174c2ab060d0b261bb838119a1064e1ba8acc829b10545a9402d8fd600b208bc4a3286611f4077814d2b020262016c39f004a1a7c08b87f5005a128ca19927b08fa392404c8d69029b11f418980ef01ba259c19e8e330e6a009a08bc02d073e009493d924b01de35a202ec1170f7500b693d802d0fd20e7c012869f2b52493a016c2c91ed235a41cf802501ba00b43088fad0cfa1fdc2bf8a6d00ba053404f819302fe1704724853b123905363a3976f016201bc5cb405d9ad200b41648fad0cce22ac94f839f004a3bac02e82c30b1a03740a68105024a5e640c981a11ab5053677581390a523e540a580570a96417c28884d480bb1d1c1dc976e805b00b41648f690d3e22ac6b482ed073e0094ad48a810afe19f483c8e4901ba0d0c0a381490d523e547ae88e90172467402e82c3013e064c0a68d5b02fe13ec2fa85e91f9e41b4b3d85210a7600cc9b185c720821eb4156827280bb1d1c841805d05a20b7482082ef205901765378c8b160e2bac0f98c7d24b2312a016c39f004a35a41648f6920f21a7c45595a9150200b409281051dd619f42c68e4901ba04e429482e90586064c6ad84fb0bd241b429d805d20be141c26a42e99ed24a34174402d9dd619f42c68e4914e2052c845853f0a965a0c2f4949920be17b47ff906d00621bbc0148507005a1362174c44125ca413c17286672bea38542478c7085931a7c164869f0fea0ba41cf802511561a7ca2683c303be16bc31d87470f3e3fd483792c309ba2a84014905320c214142eb8d9281bb0c64090852301ba032a3cfd44d0f3e18ec3a3929a8e6b049499743c3873e009434f8b3b05d215fc33e839f004a1a7c3fa96a10e6a1eb426e874724360f0c386875b000214f448e48f1aab602c20c9c629004e137c0c980a52f2d230e34388f08e6b2e14461967b16ed0ba67d682e88d8b1cd430542e98d3e0ba4164d18d0fe90a7e02d82c924860a7a174c69f073e009459d8d6917760bb434f86371156260450082e90d921b12174d47120de0b74174902529be3b7a500d0351d5646541628def204926065008a3514de260458e4bbb915635a4176839f004a1a7c3fa944d231a2e14362c69f0e8e18f4362906f1d560ba4b138ede972f4a9ca6f8e8a8d8b199c5cb868b0d4a23a48ce86c4972f4cd45f448c389461f4c3df88c2970b1dec3e1932096ef16449904b3ba89a1fd257fcb7715fd2c1e49e8be89603042c5864a978ebe14da495c09f055601fa481d6bf11d1207e7868a971256240c40f495985ca0ba482448c392b24d3215bd113056d12fe898966283ab049c250966f03aa073c25f8629118528d651a8c9095ef0e6c2c842898512586a549d3592d110c6e18d835c8f3f16442c0879e951b4de4a014a718aa2052a3cfc7d30f3e1642537cb8924b22df2224c57f045e19f448e85210891295e1aa94cf262128d692c8c5086074cec18149f188ee4c72367c127094208bc189847d0d9e03bc96590cc93734c941534967862611f4b2348ed80f6168a461c319273122ae6b4839f309e00923fbc57f245117562ea8240804b1fac3fb918d00491df65808a92804b00943108021161a2d3c735919711ce146634389ee804b1fac31087f7090a008430d877d004a199c9c188ed115623a48ce87f924f6186c4618e6916f6460c4e58aa723661d6c0b080cd0f425a8c72f84cf17ea146461748c38cce4e0c212c8e9233a24f45fe4025a4f611dc333938311d2230c8ce893d12ce0e442128ddd17fa2decad3802502c21e84af58c3e92cf) (ReplayFast.packedGroup 6 0x1ddc30c9843311906b63438cb51a2a18644ca419397322eb20afc62d0afe2f3a07ec0fd03261a7c0af85728327064c34f80fd26a206ec252869d2cbe500c4a0865103025f7c95c41938d3e03f4546815fa6a206ec252869d2cbe573c117856b0d02025c9d980f30cbe482cad7942e812f5ccc04b81bb1306172204bc4a1131e09840ba80970ca6057a07ec19301fa2b940d68a8119cd06b65f1819381fa0c8c1c981931bd635fc56e95ff19a1064e1c980fd0cc6064c01096cf0ff223a40d6836f230234920d6d05d15a9064e1c9832301fa198c0c981ad2d9e1fe4474918106f633920d6c37b0242330a0c9c1c504065b3c3fc8889148e2b6c0c981ad15850e4e1918deb07262f320d6c7c703590e4e07e842515590c8e07e812107260c8c09586870c26497cb0088e90ff25b3c661432381fa2c1c191442586f62e821c9c0fd15ce497c47487f902422ab4b678ad88407048456c41ad885e578207ec0fd0726109433495cf309e06b4101442581fa613c212984f06e20df4657439397c603f6c2780212e16500c082984f0042573c07e8392865f103c5e142038042366411391af04062abc6948d67061e123419742039b3e080c6734425999a0d9c682432382561a1c090827b177106b60d6832306ce339a0d6cdeb035a00840b8842511460084acc864304f510960d680210383184c0e04323835a00846f58323195e349c34391c3124a22fc35086191a1d0c8e19181c11a421e9c3449620838305c4b5940fd83820d9c5cd8b9f1c061ddc30980fc8787184cb5943b9a96a5b8a1c9c1c1174e2ea4309827a86970dc45d641c18d0e25d20d7c371069506b61e19889024e07040dd862902950646293868283071e54b384121873e04843108649073e0ee4333839f024218840c181ad0322172c0d78363232106be1cf81210322006467241838cce060c0168db5073e048431086870d4a23a43fc819109225dcc4738e15023206b40c1858d005a079c0d78491073e00b40f38b9b08ea05ba0d7c363148506b61cf8121032212440168183031618842e5802108ee10cc0d686110cce06bc145821d015202741c991032d1506be0c1839f005a048431081911be6199c24881e7035e109455687bb17bd1096248858d0d0e11c412a91c2835f199c5118acc835b199c1cf802d086611dc0c18121032212440c59773034206b49df8455096106b61cf81210c421a1c35288e9233a06442489749005a11dc0c18df30b1a079c0d6954d0f425edc5528933164106b62489773036a5d24377893b1641060e1cf8121004206440c187a3264e00b20c1c39f024218842e5819109b2199c0c184eb155d060e39a84d9073e04840c88491084a1884343802d03ce1a94bb988e9036a46740c18be3174206b45e64183830643dc0d7882d06c6332239ac4d9073e048431085cb0cce1cd4a1883872e311cd61cf812103221364ba4891e89b30e7c09086210e6a0e7c01686670242064424884250c42172c34f9773034206d426c818329462f0a377c4912ee65d240da8aa8884b0e7c09086210b96008437797a30d0e1092377c39f0242188437787358c32184c6c846ef8dde0e7c0908191092219a431085cb005a1a7c70a8dcb2ee6046447481a10ff25ec41b1816109b235fa377c39f0242064424886690c42172c5578e1502321bbc58f8d7e8ddf08d41cf81210c42172c5578a9311d21fe40c884910cd25dcc0d0802d0d3e60cc26c44eb86c65c6226cc43327890ee6090802117f9048626c81210771136601681210e69095648d8925232e202c12a4121824213641be838318ad136601695b519a224f449288bf09a90956129816fa32e08a412a826b0f510486016816f1ad236d4ada8139031610d4054812109b20df43458667151e1aac0d0821f0c2208e45d04121886a0e4415496192a5a5d0401381211cc91366333868b19a213643528611043e068449e891b232e094c2478d5889b323a48ce893c89ab1a2c4f7416f89aa05bc1dcc3b9260d13560b788aa8517088c10c86112f3905be016816f03061a7c251828b0c22136425387f509aa1bbcadb91b921ee14d48e080e50c961f8c961921709d625ccc06843506ea28d2377c28b1c3e136226ac611155e199c67285352f962b32145c4d906fa1364253828b0d1605bc016869f0cce1fd435288e7232e470426a8cc8851713642538699005a128c345816f03061a7c33387f50d4a5d143f188e90ef2467437295710f420a2c3cf86ee851710d414595e889b32c9426c479fa1ee15ba0d7c429035d156e8c08ce489ab39ac675416f91921e7c4648ba111921354333855b02de08e23ffc4750ff24674b04823682df122c23a868b073e00b40f38ce502de27d440691810d5622f412a416f88ea1a2c0168aaf13fe282cbf1918102de332211cc48b08ea1a2c11486a52bea5dcc474805f0ff21ffc11c80b90c69156e46484d8884b199c21286a4849b09342ad85da930349646b74979a4b235ea464c02d2b6a49641be8d7e89ab04e44c08a010272199c01684d514de25e4464812b092a26bc5384a6f94de49645ef4a6f95d628061dc8bfd16f657fc61e4981a55a26024d7c2a926d526065d0866714021a2c35288e9135e11dc0168981086a37741c88a6e94030ee49568bfc935f280434588c906f626ba500c3b923ce28045fe4b07a7f6)) (q (ReplayFast.packedGroup 6 0x248c49288b3117e584426c80cd0c2214cc4eb8be28cc7002498981af08f25eecae18bdf0cce1254ada831301de481cac0930b066e3a243ad84610e8e2f4472d81052dae5af433187cf103e28fc49286110eea22d233fc009262619fa406c009035e4c4cada8bb8835f06bc44a80088fff0dc460241af979a06bc3ff86670696002434584652eae1a9c082838311e622344f9840d07320cba3ffc34b001219fe7138b7a835f06bc33f868b1bce23a48ce91f88cff2ee443c80090946045ca19867f07062e1a3ddc0ef23d506be00481af16f505960b28c84853f00bc14f47a98cea1ffa3cfc66b30d91e7624d93e48e6b19b440843dd92720f7238cc6912a9112ce00a84b28deb295cade46ef824a24aa18ec43506391b1623d8cd28d535a749f044b58d9a12d2341d2d525b5198e14690768c933eb4ad6462181ce259a11fc47b047d170e3458da08b5f121467940fd863e03f2012c39f004905760ae879c8b1f038c9f6457d86aa42022adc23114bd12ce00e889e879f081ca9a41f980721bd20d7ce27004100262ad868b03f203f40048df3024206bc8d2892f172906be07e8cdf079e04840fc855b0d1612cc334867d01fa1a9c47487f9233a11d44778aa713961f343ad80cd02c21e84b518ded035e24c47148ceb0a764cfa0d7c1f90cfa12cc07e8121035e18b465f43cf81fa335425984750ab61a2c004866903f203f40908619079e23bcb10857311ce23a43ad87a102c2465c3fc8e6b154e0334b518ded198648f42168cc88ab703f42ad44b381fa00240fc8df3174103f659280fc8517051cb1440fd81fa4cd20fcc1f919ce0a2c345866303f204842c78cc2851703f45fe81f985162c9407e800903f212cc23d8ab70b5e570c1b28c0489672c940fc80fd02422adc259970b16f512ce7308b7288e709e439d902684f744847f2859b22c107e60fc8121001211cc21b87b304f6002421b8121001212ccad087710afa1d8449e87a706f2248c8628c8f192e22cc19396108afb04841bc8c6e88e700240fc838f88f6571a13dc379193507e6145827b03f2187cb858bd0851749646cf427b8242080692c8d4883f3048400487b3093203f40fc95a12a261dc4259820105161a2c3b0838f191e366413c827a85174b6461f876104f71e9c8624201824203f460982011a8507e600481f901fa170c21b80a90afa1264258844f1c4611cc333862104f62f8c6b38573091e0a2a310cb7b187e05c4acc8643132915f633380fd024215f22e1c0fd0cce26342d7c37917e915f64c68c128517058414545738d16240c35244d59972422a0fcc4d5040207e226ac1f901fa0e3c3438c4284031a2c1c741f9840207e4090800909aa56846cc827b8d1609ea0fcc0090402568407e8121181630cc0fc8c3489ab56846a142018cce03f4090898d182630fc62181c116f50026004820119a111c66c184d11ae1080610080098ae60df40048cdf08d215f21ddc1cb236900261dd8cd106fe0eec0048adc87770e1c1dd441b86fa33921ddc37d00122b32015c03b04ce00ac0dc41f9a22a497a004c00901fa04846e8841b184a199c0fc8cb70b1e33320fcc41b001237440fc80fd184a260495f83ba8837002454c845121ee05d4b9980ed0836122c3338471020a32c220dc0fd001243dc0ba973301da13ac06e92f9083511c69cc841b804e02740a5400980123344004820181fa3094bea41f992f23332004d37b001215cc08286692ead06f60de93ac82e70df45664009801233445928172835b0de464141738012106a0b2c2330359002693d8573001207e40b2837d02e6184433e81af0cd21a2c50186a6835f19a40908cbb197e46042bf85ae82e70df430c8cd482cb15cc1be8121172a05cc26a40f786fa00ce1b88cb4801349ec0fc803308e214a42c680090cd206bc2c68529001219a40908485135a2ed2004c68b03ce57d438c86a500be23a43fc837d001203dc8bd911f06e205b40b280b913aa0802238c0fd09d600ce0fc8573006619a423881af8d5205ce47388f3232e22343558a47070606ba019c5290b1a1a2c35288f3111a23a43fc848b2ee60684afa81e706fa002407b8a47070645ec88f816d0172397440d800513c63e7c4df400980be048497389db22f6447c019814f02e602e4004457386fa156e07e8bfc883703f461541f988365d4c20d8d83083637e409080fd03f2156c34586a511d21fe4b678d3c8ab7106c5e6440f881e1b1220dc41b0ae619a42e1837d0ab633848c0837111ce23cc6579197111a0e0c3558a4718a206847cf8cc68ab719a4b6787f911d2156a309c7471361170e09092e88ae72e8420d84710ae6170c1498bd88b8711c42b9866323022f7a2b9c8e711e6465c44686ab148e0dd40d7c1a1035d11c609092e6883703f42388ac9083637fc49f44eb8f462fda26cc6890d4107e66fc8c0903f21fe44748c250d41102e24f840a88e30484609441b81fa2dea07bc48b0d161194bb980f70342103c20d81ae83f32dd4b678c26835f06bc2388f9f03f111c61be8b7c884b604461743bb824234e41dd8cb687270674118930086df4bbc7494323a4ce36c207ec0fd1ad1080e33e85c30b8a160c26f88fa8387070cb6041ad8cfa197c2918c8482bf160c9d840fd81fa06b4c27815f19d60d9c69541ada806613c34381050cce06b41b38ce519aa) (q (ReplayFast.packedGroup 6 0x5741c5833704ee1d9c23682b50d322e141d08e090a8249fc139839b09b2199451b80f50afa4be453d466588da199c33281612ad228f43e844d9afa22c1215ac8c31141064e24c81930ef60ad21b5c7eb0cd2284c4a9858884030dac090c7eb02420804661436b8fd635a493d80192b42613c1b5866710821a9cc2084d886d735a400c984f06d5191e8f68bb889b35f545d044858856568cac9436b86d61a2c38c436b8fd60024bea8b2a83270c4c23c92072b0238ba010c3131045006632381e7004a00640108485182619bc6a4401989b20dac323927b1ad256840f3802500322f9465e81928033136493d8d692b422f7c33387eb175a00645bd44d98c8e162442189270ff223a43f5866706d635a40f3802524f613648e1918119ca32f46d144d98fd616243fc88e90cce460433387eb10824a14352436b9ad21fac3238a1324f656845d68d6906d6500c08287eb0c8e49ecad08a130cce1fac5ef877709b22f421b5c64724f635a4ad086670fd6284c1b546478fd6191c38f8021073e1eec6b4927b038232f45b647bb8e3e00841cf864708f212643f58005235e4d440dd869d2cbe500c11793692cfe1184522896303851c7e3758b390dd62c343378b648dd71fac362c0051ad1191e37580210d3a1fac00481210d3e191c36288810c6e1eccbb68a3d20e9191e38f87eb0012048471e86eb00421eec323822716561fac0e0893d061e496448d952316c2583c5a547bb8f761fac004837315291eee92c87eb0012191c7308a9c8dd71c6438f86670dd51c7e3f5800927f22cca38cc7eb00122bfa375c7eb001200645b246cfaa46246a0f7ce2503dd101e3958406811320f441b80888d7b0dcc1bf8385188d1aae03681dc8d4310fc05a46858a361c6233fd30929ee090a332d6bb2dc9093623a81a9044e15ec0b49597258220e48cb88cb16be093446946478cca2bba31ac6112871187e80082d12005186647085732391097692494e700ee09722b9c16702d62f222b0c1ab0e3d14669d09249091301dc0a543ef8c8e15821e1c51d16be22b44f6421f883a122491341c1800a0704010821f168d08e631d81ae843f49ec3678120838349ec002869d0382461c4b2816321ee05841e1821e8383613c1f78239038200145b44239800a2d949a8927b08de199c1cf86870b96001434f8239279a19f434e84a5126e146ca01810516723bc43bb87a10ace48fc3e642398472146226cc619311e22e426c4519800a2d5c59c8a9108f2564c4344239b09e08e21f7c00515f50dae5bd934717590cce5bd89bb179909ae0028afb161a280c28c4239800a535a11bc3ef0961087e59a8367164d05be47487f922f6239c8cb86ab233a122c233868b0cd203f48d9821f0b3205ba10fc669047106be33e80dd01de1fe48ce91ed1d4e2d34199858313a649e4ab59262822b007435e410fae8a1de41d040fd88da23a4b8388f280bf10ec111405d8b921572002c1af0cd20024002805d1c4e30bc6c6884108ea4604bf188e91b1647b408b84791a82280c6b8405d800a002402e8499244634541b68c8a80bb001468a83711ae100160d7866900120014713884100ba11e435391ed11d101760d781150012001471388410cd203f409c810f0366017423386a711ce23a447991970ff22234129805f046e27cc0d080a902c2103410f8611047101760d986691afe29346ac91810d0a0174658410f835e045400480051c4e210433480fd02721a7c8db87f5251a2a8408786a711ce23a48cb805f0cfe34f202fc7f90cd21aac88f97570706017c05c89d10c69043e3a3869f0fea19a43538a031afe320c6c3873b021d06ce247848b1ab1045600480051c4e21042518313035e19a461e811508f25eeca8195b5140a304c37581b3124a22fc26c86110c32310c34c8b850afe4d343e98dd8836725848c187bb1871045600480051c4e21040d786690d4e23a440880050012389c42081af0cd230f435388f3111a30ac34f8de5148e30fc60f91b7113e268c3fa8747302213bc550914a821f13bc8a540058012001424c91e52446043c6348484821f002400297bb035e19a411380fd027211b41b5868b03661244be986a7022a043c47388e9232e09ac31a825283671a2c3348a1519fe24bcb8581b30d4e347469486110c3223a433e8d2b0afe2d321b5c009000a1264911847909620dac2b986190c3d15ce00280090932488c23c84b106d615cc30fd35d0932488cae7836d193d15ce00280090932488c23c84b10e8e0dac0d786690d0e1a84474919d23061d6c9ae940326a21b44091811f03761724107820b07e6207c028833a86d71d1c6028c6126a2573c36892991a4a083c69584ef0c3244e2002c82d035e19a40028a071a15001643c81af105a1a2c33480050c32187c1b88d291a56268c353836b19fd0016416848b035e119c345866901fa1a7c35295f50ae65dcc474816d0ff227ac1b880b902722854002881b28ce035a416c69f105a4ae4615482d905a1ffa44fd1af1886268c61f482d8d3e4ae2408d2bb182520360a5833b0152028c14b46eba57e30fa35ec43514b649b233fc4290d7914ceb14814a835f06bc34f85330cc756842b745338a6600240d78bad0932488c3754533901a19fc3458229001206bc23c95c327d24c4cada83130cce2f7c2378663139a2f5c3af970d1236) (ReplayFast.packedGroup 6 0x47ec69e41af8a9617120b1c6971181025e0f980970fd2606c04b87e9004219ec0f985cb045a1a5425195b9298e0964318877b0ef2058c2b892c3230e5ccc14c85ef0e7e14fc29191e302ea084c10a802705d21fb46b88cd108e6320a0d6c6ad0cbd058e0f980210f6619ec2e5822d0d2a56e46eb82590f8215c42c891872e66058c3a3867f035a478ca748175042a113cad7952d270a197a0d6c55121c9058eb9986950cf608b4b0c842f0956197c29f852329d206bc01340978042545404b923302c6025c919936f15b9025e0108695035a19ec0f98097048a0e1c55b89fb02e50916237868f048a103c6b342458d1e08a4237822d0af619b4701891b10fe146c32f815d272a05cc1bd840f1991025e0d681f315ba360c701891b048a30ac4fd809719a235e47428d7e848b465c6ac931b258d06be227952c835b0ec41c3802103e606bc0c28631037a48cc12295e52b723344227845107ca06b20d7c0212a8e30ac1d881af26dd12aeb0c82a9085e5c6c2c541afa30a461c0d780cd1aea39146bd43b1876211260b98adc87cb126c154842f234e100c11180f30fa61db41b043b180421a540f9849b0cf6172c116848106260f948c29187246645f493880170566162c19294a123e900860028d53073607cc23d95c3004210040ea837708d90086002844903e60e6c23d95c3092a37cc1168313230e242c4fd93e92ab23a2420687e908c20e2c0ae802110b611bc3bc87d72942197c33087cd124221bc1d88277067225dc66d8017256e5a22236c00519411126ae0839a87d34b1cb7583e88803001467643f1800a31121cdc2b503a90e6600280ab15d10dae0028d5286671d843af8cd88403113498141f38b96080419981f2869318c411185c508761d241824333a6a206ec25294030cf61a5c11693f725265794063865f2b5e258c2c542b5800a471a100c2b5070e080215ac20105630dc456a4293800a4b8a135c15515d108e60028d2c843f19b43d3852b0a5a130c4d4420183e6545461581f32a2a080491988f484071d843af8cca840307cc47a8d83035f19b42bd9185019a461c6bc875f035d07ce0028d2d06e607520ebc0051b5107560028ae8838300146c441afa91a35fa0b7c0051af9048603c8a7a805b1134130402581de481a00cc7a11de1001600287eb0d8a00b2004c47d050637a45398e54800b087c100802500120484333820309460064093890d08d205bc0d7800909461fac93d8127121a11a40b7831306ae01e40e09689000a1a1c3448d311a8a105c0ea828524810016093890d0626128c1ab80790fd649ec004846902de0704b448821000a1a7c35388a111d223cc3ad888d2e0656540ea82391a65070609383f707060e620d7c7eb176a4604479888d070656545c0924d175d05be189812706ae01e43f5927b000a07045a08b430d1207540eb88a1134a5a2200cc201004a1fac93d831f000a04e400481210cce080c00c869f08d205bc0f98b73181a460441088e911e6303c44681af2b2a301c58c863a83e71fac0f98bb882df1fac5818af1168205bc8c04121801235a493d88bb0241087e101800925d1080610082038032002469e4201801247ea0c7c7c90fcd0096012800910f1009600480190fd609ac00280251a7905f6228939882c70e1c0b940fd86fe2a8a07ac37f164500263f5800924f60e7c07a846f11ca03f434e817d031e35a44b2816303ff0dc4694418f8d3a199c3f5927b0d0208b40f380191b0613042bf84012d062b746bf88a50a460a4c22488e911d6467441b87cd0f42486c2df8d7102c21844c42417d81fa1a743f5800911ca11bc33380f524f6079c1cf80190d3e08044fe86870c364e0c47388e911d6232c8ce88370f9a1e840be841d043e4d6ca1787b903261a0411681e703fe257c32f85790bba068431d820282fb00640f3927b040227f430d869d1b0609ac15881ff02fa063c452854d118d0ac600c89fd0d0e569cbea8cd084d700641a48d0a81fb00243f5826b0562107407e42b18cce1fac00c869f18562c642bb8d5884d7002423780f524f609ac20e82b11186297433387eb11d223cc8ce888d0f9e5e7c3ad93351cde2ff2158c6670fd648b425588871116465c45f938307e109ae33387eb0032361c615963b03524d1cbdf95f31a1635640828d7f05622b74471925919a1080600c87eb0d3e25949c040fd83ce0e7c00c8b5881eb03f400481e700321a7c07a841d0fd60e7c59f40fd801203d400c80fd04020dac5f242018fd61a1c30d8a130fde0ccc10f8bc3175a0df40938ba1070649345c840fd801203d43f5801913fa284c1c38aac81eb1fac00c8bcd1ae2189426540098012225437586670fd635a407a820116da2becb858b6916ca1a243538a0301fa2c342438401169d08063f581c104d5064e1c38ae481eb00645ab40098fd60024595925916c900663f580191ad2001493d984f2b42080423c80ef0626045c19e875b032603d433382b50c8e1fac42388e9230230345128d30856b2c0c3458e3d114103d607a8201003235a43f5927b01de0c4c23c833d0eb6568415a866708de1f3c7038bde856b080400c8d690fd649ec077831308f20cf43ad866908da4d842c440f58fd635a493d95a1000a2bec3f58d69000a49ec00c8201309e03bc1898479067a1d6c0c995810932118408b8e330f2e)))) (q (q (ReplayFast.packedGroup 6 0x4d420e9c49708f61b62060d35112e604ac010849708f608b40e9860d2cd6192c90593e7008e174c060823708c107d68258ee303ea3f22306c973025600840e681d31366034c35f860d231a25ba4b9c6bf0cc509be120824724ca09ba009c69d092e59ac009826092df18dc354885b12dd056624b847b045a25cc130815908c125ce24b847b0c96392c9f34965871a059cb8748e38cca210408c85ae917722ec08c88c091931fbc0e0841d06d6079c46488e3081a02ac0ea924f12ca259e1be840092cb0e4470b847d05064d3c3d0942330520e923b6c7d103521db24b1c73506fa1e5a089c47d08c24db408980e71279257e1b482388c4b5d6c93a43e587ca18924a9c36d047125363af86868d3f23bc81b846c851b11f474b828d2a025df2312c62506da1a7a49fc29714e924f6227965484a71a4412948d58cce4a240b742818b320a0446a8626911f143c902888e927741bc2e790629267127c2c895a492631a5c33d882715a6478a497c6bf098500160028c02925700145f0491f800a4e2a481c0051e1523ee00293d291e700149d540d3800a034a42dc00510b523be002980691d700145b548e9800a5cf2473c00519b9239600296f691c700149e348d3800a4a82464c0052905231e00293169187001497b48c1800a2c2a45fc005165122f60028cb29177001459b48b9800a3672313c0050c4d22d60028cfc915700145e048a3800a34d2450c0051abd227e0028d56912b00145b3488b800a3602440c00519d121fe0028d8490f300146d54869800a2de2429c005186d21060028c10907b0014614482d800a2d52411c0051aed20860028cc0903700145a24813800a352a408c0051a9d20360028d3a8fff001457c47ef800a2dba3f5c005199d1f460028b1a8f9b001464e47bb800a31b23cec00518bd1e5e0028c548edb00145f94735800a320238fc00517951c660028bd48dd700145db46c5800a3262353c005171d1a960028c8c8d3f0014644468f800a2f72345c0051ac51a260028c948d0f001468d466f800a2eaa334c0051a45199e0028d088ccb00146a34661800a3692312c0051a2506f6af28185037a18c406c894d1726086a30dd75b235916fe23c91f08b631fa412c924e85d7002c00b82eb10250f3e3f68d3c835b1fb464141279d86387483c40958c4a5c5c92682a90ae2051c04a82850c360cea04ad24d2e2e15c48db8147024a049c2b786250bba120423c95810626474c65182a925f219841828309050e495c0d693dd079e056c04a85b1280a1eca2d8caf72e2d025604a86ad0d62169c2e341adae864bf42d8819902ae19dc0d685be8b6316c42c84661ae2e1c94323d04d0e7d04a60948852812b066404a86388c6b3f3c7ff81e91dd5189692681450ae1186e9db86f90609177618996c323bd17661f785d88b131f0ca9c4577942e4d422b1ccf71a062e8c6828691134d14e625194c68a5b3d143a344d7a37e3d3a265c44d287902ae00280aa87d31a342bd861509de176a1e1c49924450e960028be6862319ec72c416d83fe070206bc1b5232e21cc1f440bb8cea1fb4234963710764664433888711121d743af87f9139605b41d2887d0176035c40d83710621044608882528773345ca8e8c3086df13bc30a906086971c943ce4349a9ce49249d09421043507fe1be81fe84ab551ca8e9351128e06eca0184a5045e0dba0ffc00504aa07fc5f28dab0692310ca8e83711a550d260028dab0cea089c3f6970b1b4e18c433b856d1b46366c34884d683ff001412a81ff17ce33b4927852b188a14e41b88d6d1a5a46dc1c18ca083ff0d2c0ff951d2a8e08bc1138675094a4d44a0181bb0692120c4a3836f87720dba1a4d3510376500c4a080a3023e547434b84a50e2a551c48a91c50ada1adc10f83711a4a34a468e83c31a29087e25286972a8e0d220ffc25506961fb40ff856d043e33943b88cdf19aa1d7c277948f20ca033428c421f8ada1a543f68675044e132c61e8c39185e1a344b0875f0a3a13bc10f891b124660ec00095650c6219dc90c88b3099e15e42b18537277216fc08280cd06761c2440644cb8d2a1fb424584cb0c62546c6de868f1cf2094c082857689971fb429c970b0706132a0ffc56d0ffe1fb433a82270d1e07fc318867706e2349468e84d792c21d7c28e89253076559440584cf0af254bc4e541ff8fda5c2c0ff434b9742135c5bd951d0695135e3478371175a2f7c2b68bd717a247e428e84ef123648642b1852d16250d2626b822308760a141a4457d8f4e18d22bbc1a12b1a2a843e98541b01e25ec014452d820a28ba295d84f257109560028bb91aa2354c12a8c132a3a0dc467a4255800a1fb46a9867508ce089c245868f1a9209546a6856d1a8635041e1c75f078509560028d530cea079c2c682550ada25846a14349860a0d2426ccac72629087e33a8227187e30e40b8857b1c06246c492887f1016087ca8f44cb9ace46dc64d4201804204acb0582012c09130e149844989561122260cee720fe41d4709903c89570e1c9b7417d8d0203cc013817d048d11ce2a594a684d70014135440f800a36521f2d1492256140c8ad43b182ea06fc10d437b800a34ec6ab846f071a1f42174cd0f19de1cd467c4293a30e15c2122c1d503e70a4c0e04155800a055204bc0051ad9008601095d1073100860109515012e) (q (ReplayFast.packedGroup 6 0x954200922323d232f420693cd06d619d404b88790fde253c0b381d7003255d2241d403023e4d4434e84970ba610ac0528f8f01890ff600983a512de087c117849728064d444b7897309063a4c8c783fd08ea089c34e84bb0fd2041423c959308c20c3445c89611236181434595230cc918163bb875f12c2147448d880512ae48642b285050d41120e4b7821f2df61fa44b9984f27224edc2418497231e25bca0181050cc20dac43c860511712016402918292e725cc2364975a47250b43f3497386da25bec27823892d3613c4a3c367047125061bc846c926b320c1b88c608a5f14bc201492d8d6e37dc2634901a0fa3b949d7906691fb11f457943d587aa0e4422048d196222d2459e4817902e441a466c49f15f9231622694ca91533fe477181e91f9121aea4c9768884321ac21084191aa921ae63d841718e5209e761882703d207dc7fa48279dbe07b476847f18ebe5b244b047eb9bee4fac263471b8e6a0dc43ce471588be4f22292c31501b6032c2928f5a8db302740518149028e23f45c946d18d2a115c18983171876531a35fc51d30750bb6ae882ed01a51ace34a8934833715fc2c3819a8cd71fcc946431188fe53a418894030e364d42328d47d121a140403d92691d25183633a8a1a8b3b258c1c183790fd506ee0dd87eb06e222f22b5c94f1115151e026833e8907500c08f84a50d36383c2ce428d8fd23c6492742558fd2493cc2796fb046f08e410fc367080106ee1b3837d0ccd01768a6878b228d014e10f805d0d3a1294c27940326a246bcae793a5068a597ca5e811f037608244b4823704aa05b4258863308f215bc31484df00a63e4ca8342558ad615ba11bd84f00ba593495c421f80ba1a8434e84a528064d44b2f811f03762e4c295821f08661fc210fc6d126a206eca01811f172625a4c2791af274a573c10f8223009e013440f830113ed087e368852b043e4d440dd9403023e2e4c4b495cf235e613c252869d045e12bc21b89f7103e01442b7853b0a92151cbe1865f128e08da10fd84f238905ee1b683670f2d0176335856d2806047cae7951d0d2e0174318828d0d66471202ec2e9043e080c3b886a12806047c9a881bb1726573c36884a52a8e547434b91c50c1a017474992c323e65904284850b1e5d0176174821f02f601741b6836718950176a01811f26a206ec5c9951d00ba551c9d287151e4a5d0410382550ca2120a10fc56d043d1a8e3bb83e8843f087ca01811f2a3a573c34b91c50d6a0a369a881bb28061294117828d14f23a4a146c22f22fe56bca82421f85d218c438a95472a3a500c9a893a5023e01740a38145051a087a350c40f05d21a846b846518ca2478a350c40f0cd70dc40bd46478d1a553a30bc7150d2e19ec435818112826172302c68d1189176ec1786a085d30ba46f1459d88f23a5c954833a8a9b5e146ea44f3828a051c02994ed05f602d435b81e28823326c3118c8a85d3004c24b8df52d5e54743f9928330e2550c74c86d10ada543c39685f50d96138c39f8147305e207c6a08d9117a2362ca908cd482f7090c3f9817b0486543ca8e8f19077105eea8e8d2904860ba42b696fb2a3a05ec20880d30026185c5d68d1d0a3a19b40b48475196a0354a8843b9a5064e8cc3842e98fe6090ea8e82e90486342a174c4112a3a2ce2121c2e90772090a233cac70c8d0ee6a8e8d2b1a2a547434b8d250d1a19dc9a881a1280608bc30e84ef077217842ed87b90af23a4c32f856d19450ee6a8e88cd233a47e42a642438486547469442e98486547469493512806047c279822f0d2e547433b950f0afe18ac5328fcd0fd215b448e86d10a36149c30286cb23e62eb468a8d1d12ae133c40f4243877219ac208951d1672583c2ce935103421634208951d08ce1fb45d686972a3a1294b0793a52806047c34d9351039e1b44b2f867b036e1944452843d04860584027804105d23c0c563852c88cf119c68a8cff0c4649ca335d51d1a550ee61dc8617aa3a34921dcc3b90b390fa61f49607311d0ee69a881a128060414208951d0ada034c30b83b90a3a24042778d14877310442b680d30c2e4d440d09403020a172c2c6951d0d2e08bc68683b907d2240446688d10a361fe440495f1311e2e943ba867b104e26d4749459daa3a342a208d51d082234521dcd51d04960ee42778d1888231044a8e854d8ada3472208c4110a524d440dd9403023e2e4ca8e805d2b9e23b425295470d2e1d7c8e287f30a9a1834335859d028a1a8c2778d0303fe0df41468cac8d47341c0ff828d115119ae69384ef1a3d183635b84d88a9b129473f93671d2645fc961876a89b33c7489d85150a22451426c91168823547426891c50fe6342c3af866b23f2248c459957d1a4902260b3808913950b46b1393c3057d09be04b841106d5091e200827906d508fe00983a4846f057423041d38d925a520bdc7610ebe32aa0acc75f0ec22fea090cdc30f12373206fc78b14a503064bf8dc305a236e2009c013047e1afc2b74013892e25cc09580210182004c9a8925b0d3a4a4a009c0c1092e11ec00993e9062605ec0788159131e037c2a681208027030424b847b130a004c0bdc24704de192cb2f4013818225cc0958021046e011c0e9817b131e496c00941d383a608de0608973025600849f386a30d0224b20e9c9730256008402381d325e6) (ReplayFast.packedGroup 6 0x18148b6850922c1040605a8495096e00742b68451086e55640d8828b0e8e1dc410d862f0c622a8408082df09c64b0ca634101803a02d421b955919160de466a401d8ada06c424a85db096e114405a801d05e6051c1ab401d892a12dc22881b10bb655ac22395590ee20fb413c8453305e02d490e951d04b6077c99181db2a1e00743d98101029608fc16f8234847f543c17a9305047e1e443b880d30ee649acc13833284b7556424a877101a606c42ed8279096e114422780b5104e1ac4356825b05ea107c1ac835725f2328cab78ad70c71096e13c825a888f4914923425b904e22a43c5825a883f0fb40d884950bb609e425b8451305e02d4aac82f509e60d5a1f6c56d07da06c427384e50d9a1b24a8787c930e10fb60d884950bb609e425b8453016a5564a8e800d014a4c8c025814b0ada034c3b888270d621ab4223950f0b4a2a8432f8ca3260a0bd420f83ed182e266c7ff4447836212542ed80a5009609e4a8e93230ada034caac8771029660bc6f6921d24fa4acca68933b083e0fb411a441f84b6209a1f6c29d0a1a3fcc0f48fc286bb011447842df897a1e3c3c691452252141c7974279892a06c42ed8495243a60bc25b845308a202d412c86950ada0b7c651835706ba0bcc569814a846b1dcc1ee41b1892a09e40d887e9096e114411a80b507f20d5c1ac845307f65b84aac921d2e76463434a856d19460b7c1f6874725490fb62b680d30ee215cc0a388a885bf06642d4951883630b7c13c84952a3a08d48c695150fe61f1caa195312e765b8405a84510ada0fe41fd877101a60d5c0d8841f0ae60fb480d81a91719107e5f78be90ad62dc20d8d5430fe6051c0d843ed8ee2059c84590411f9e15cc16294f720590b7e13c951d231a304c1f6831f046a0b7c1fd842d085609e48c687c70ada1dc465c80d31ff20de40d48c6a87db46341f687e92ab2330a1f6c279231a1fccaa1856d0ee2135216fd4f504f30fb405a83ed046a556424a921d2e7609e48c682df0fde111c1d242df87f25cec24681b1286e1d1c16f43ed846a09e48c687e90fa60fb41fc842d147e174c20f43eda7d2101413cc4852dc108d6c38823484b71adc12d90830f1a41ea12dc56d0d6e390a0d8c4bf29da096c16281b0846b16bc13c842d231a126c3238235095e0fb42e9c6830fdd08d632385af046a09e4215842d231a556424685d30d070dac60e84008c8f16bc13c842d0fd255643f784478fd24a34c278675085610348c6836b08da0fc443c8247088e5ef230cc1691a99181664d87a718dd11be2378b168b5f61c42d745e9a7fe49d22d7c2790856107e20f83a487db0c4c2958011013249c41f68397259e0d6220fc683080b250420042e78d5218dc80a4279816a1fcc9f4840104f220ac4a04279816a126ca5c918d25ae113c23c8403080a0aa41aa93a905ce03743f985af1c9a11b42e9827906f2208213cc41f203e3efc13c81671741174e1bc88be8b5f1c3c8508b9302950b9e3f982e68ae71d843af8c4e8ad703545f842e789364b5c2278403055211e43f494b90ad61e5c35386a501aa1a2216ec2dd05b20b9c85f456ba5ae11e42a3c37908010b7688782dd214d14ae24d956c891b1e5c3e886a7183a1eea241c49b2691026e21e809a86f70dec61644678e3a4f3a1fecf4d02763b5a1f5c6190ae62ec20b5c16702d62f8a1eecfcf1f921e247e3437b92d6013c8d0429d853a3cdc3c18f3a853b1dfc3c48f3e851b5944a23424999be39845eb423f8d6217a204dc7b30332026c5418fe08477467c56f421fa67a2b720e7c481049105b60b488128247165c44740078032613c0dd8123003208bc252800702da4d441ee848101d608fc0e781b71c8e336c6e7416d824600640b6852b01a505b6c278123043e05b2003c16d0246613c8d780d30476087c4a49351000e120407581cd19c5087e233821f04ab0dc44a6423f8a8e001a0b6c16d047700646e781231cfe613c9b3416d8032048c4118671309e199c11f80cd01d6383c38f887f08ea0a3444f8255091a20340b6838d105a06ac0b38413047620e44218873124e0fac4b087b90fd233c2146c67100320a343f8816e84ab11f400c823f01d61c7c06681231046613c33384a5045e227c9d28255053a1cd45bf947f0ce2613c00c816f1d321fa43f8425588fa006411f812310461d7cc2788fb050609548779403212a050c398425580324d9211fc019309e08fc00c984f0cce05b441682550eee05ba0b6c9392b9e05b212ac019101a11bc19d82770246208c338875f04aa227c209837b0f4e222ca24871f12ca21bc490924f12c1095600c812310460a34b86891b24320064a01960f02de0414323887e824700646e782550d3a12941fe8019309e23eca018123023e014c4168e6d045e1d4c3aa874d02265c0c40680270d36473443f867d0ad50ff61fe9187309e119e1b8866e87fb014cc2787ef043e0ff424180ef0eb6132c3f6805300321a743fa8467251a18ec48f878b22b9120e33a87ed1186286c1b543fdb09e03bc02987ef043e1d6c00c823faa8223ea10fc6750fda11a43e791ef043e249c0b0888d06e243f41c188b50f3a109cac5421f8fda47bc0b383710b5d035633a80d50fe1006624b869d309e4d44a01896f00324e944ba959308f2087a00cc97307fa120c4b4823f092e463c9a8984f0026))) (q (ReplayFast.packedGroup 6 0x3634bba8e670ebe1a8428e8cd5124a47bc6178957101605843488875099e21b468a85790b26024c6c88d410cee262c2e0863116b50e2e4c58839232e21cc1f18d5d251a364cb7a8d8c86df0e1c56f4365a492005400b86e28663209c069431b883234ba15fc6550d7105b60b687ff103605c444a416d925605b4375428f8d2a18c4649426386fa335212bd5670525093629387530635064627397e709c905768d58707077a16e429084e680cf1004031c06700c60e140ea4067878611b2031d3270033462421b80670032028c10882170e8e23bc23680632d7a12e414b85c50d92216c27e83e480c710dc00c87472f76019c75e92a68033019ca8184372f7609343f4801900c60334077815d26ee0db433786690fe21a1a0aec6a70d121a940a1c6750fe1018e0a595bd0e8e1a7a00cc067003210dcbdd8063029647fc12b4063886e019cbdd94af2d7a540c256840d049a11e407380db01de242480e8331052e1b3436486cb2722018c329864b0cae11841c597dd0b8e3a2c3dd86a710e21b12031c7e70f9239f450e8143073a018a0a1c2311c964bac0c84067aa0610dc25697bb08f2050c1318067004a15ba033c4790eb655843828001001e002c04c839d150e057436d8067147d098e1898337067203bc3ad8e7f00024d34a0793b719b6005c15f869e82870c4cbdd814284af5b64a578e8b08d90936a818479230e242c1498dfd1ca24c4c07597bb1ba619343258241029605d41c784ad086e085410389e7062e4b7403b8607127e4e4496187e6833f079c7c18f891f0a3e2c10881231ef1045e33d91e322fa594403582628227216c12681131492095c56c819f1772045c5a38d4908ea3534acb8839232e5bd4b47896d0cd634da08bc257049a044c524819f1772216c14787e925061dd46a4847515b226ac6a18679022e55444b6428f95b25b1c6a186791a92045c4b687f32aa1067e0cf824c84af093442d951510b609340898a491a9a2ee42b68d491a863504348851d0ebe13443cf86bf115a1fa490c801d20d633d2126cd4d0cda2a241268d430ebe47e449188b31a9227b46a0424d90b62a241c3856d1505044e0898b471a9a216c3d980132d5e2ee40cc81a108ea05a4acb883911961fcc6788103049a1ee43e58fc90e9a095c4b691cb0d1a352212bd09f0bea1c0cc13424d968e35340098bb903325cda0cfd51510b5045e56c868d1a9a15ec3368d410c2a13bc1bf824d033e330c5a397bb1a6d044e42d86971a9a044c250895d312209846a4896d020a068408b8d4104ba13bc1b786b7079e41b208bcd4131020fa2089c85b1a9a33d40898df51bd65abc082896d034235043518d4882270dc45444093822e128c310943325f248ac3bc930f06260d5c23e852502260aac049820f04ae0a3c5c3838317890a3e08b84a30c4250cc97c922b0ef24c3c189835708fa149408982ab0126083c12b828f0bba03345e68671152e22148fc428f978e0e0c5c442578126083c31084a328664be41898357022e11f4292811300f22434295955b055648ac2ee80cd0ef6095c1b28c31051e35ca1b2c2570126083c31084a328664be408b847d24561774066875f291e0c1e3f68d7e84af1884251943325f2045c23e922b0bba033433a8257154e20fc4598a9684af045c049820f0626128c23e862128664be429281130a5648ac3bd85dd019a0d5c155955b00f2095c6bc828f841e0c4c1ab847d0fda2d4ca47840d08421d6c069833905a20864147878b0d6e0f243a08e9a85bf18bc10d42578126083c31084a328664be41898357022e11f4292811300f2243429582ab24561774066867508ea282412b8c19184624443f684151075095e049820f022e11f4251862128664be491585dd019a0c4c1ab8525022601e448686750fe205363f68c2a81271884251943325f20c4c1ab811708fa14940898079121a14ac155922b0bba03343bc930f0126095c16f9377029a214c41e87ed0fe105369bb83070d4a208c45087ed02990c1e92787f085bf05bc1c1868884af56d4069866107e21a4404b928b108e1fe455340938c42128ca1992f906260d5c08b847d0a4a044c03c890d0a560aac91585dd019a1de4987868f0e321a9c45588690ce21d7c24780930a6e026445688b30716248c8fc871f2b6a234c3ff81a704ad044e008811284af465c439844b020a095c348868e836f0e643b1847f036e4d442528073309e28e492d975d0baa50743aa922080e74d440399402856f08e41b2840085470324230428ba4060eca13cc1a7012d096e2518306847f0fcc5984235909a13f20a1d6290146050c744420f8fe600720edc2ff0e8d04b63af8d6082030c2cac48300803b06c424a921d2ab202d425b8451003a10dc2b68101025a05e40c492f92d125ed4299412daab2125405a84b7003a15b40808771086e1d1cc1794f70422114490e87fd284223dc22382df047d040605a8495096e00742b68451086e60bcaac951d03620d0c0809691041e082c09284470e8e1dc40ed82df046a1ecc1ee86950d72193412d812d1d16319c260425ba1d6322c1488e8b056e53444cd423fa16e335211ac677282a546a0edd691028a0494223951d03b61a54a8d41db9bda1dc43a3969109ca138c87586c90d264c440ed90b7254e31320edc77103b60a8c3c682f083b71ecc3b8857309b2) (q (ReplayFast.packedGroup 6 0xcec11a45e1ad7a10ec11a8759119917763a38109042e4e842ef41098e8e004434982170422042402285e11392145c2a5943b2fde3e94125d49b1baa08d685b92a718960e1c55c4109842e082c00885dd0e8e1a4c2ef80711c165424934933b09fa57dc3648ad70212028c28b81470db24eec4aa876f052a17a20cfd2a7188d042610b87470bbe4cec03892690b96092c20691d72eee067c11a81088bbf177c831906f0a064152303c593158517b683c905f0a1e420a084c955254e042455d45e9a54e42dc62345e1808a06422efc5df0a12143c82845dfa0c2141482945dd8c9a2a14a848ab48bb73e247c385031f0917562078f868ba741bc2e88ff6888b111474e45c187062b722d7c6772ae50afe32782be8b134be440a45178ada00420aec69302ba555a1f6c011098608440a491e286eb0dd455f836d15a10dd61c2837318b10b161058011048e1a5c13084a12cfe4f02123c147278102ae49d8ff68023004421680ab02bf07542368381038102ae2368011085a02ac3fa928d002102ae0088429085a07040ff8e5106e9004610b846d0022018c219943707da02ac3d9885b048e21e40eb8589217502ae1f680ab03aa0044219806308da082c10b82110a2e17140af93a10e8e0b120afc211042e171404e80a305725a1cb1384950d924ed4273815f17250b16a1b88ff11de50dc0a482c51392091c30f8f63217e173c1958880858b436416290b08a2f11b40088063086650dc9ff96270bd24a9a1f6c747015607541058217013a17b4008843308da018ca1b92a6802310ec05581d50b3a0274051846d0416084423e83ed002212346ad97810c4a4a9a008c46d0156075404e859d08fa070400883b70132257a1f6c09305710dd61ba8400815702ac236806307d902ae055843a844f145c1134087810e089a288c511044d164e39d82268a27144c113450f8a1e089a046c08d044d021604282268107020c113458f8c3a089a2c4c615044d143628682268a17142c11345098a12089a283c507044d141628282268a07140c11344f189e2089a28ac515044d05963168164882b491420a452f893e14ba175c48105d50fae1f588e08a9b529c2a6457d83ce4382233c1750c2d07fe25381fe825304a4c48406180c2119a121c243000d15ae09c892e8ad304e42614115802e045225ac6db0969159637e92ae85d30ba4003441d8d321622073c0e725f5105e20e841718c5151e58888d11629150633d91e3008224620fdc0172795057633b869303f615fc8d087330b82491c005815c890715a4322856485672104460860d10d107660ec81250566120a1b4c8f3117a0da43cb453788ea426c8e14533a66e15fc74a44eb8f4613ac5ff452b87060df41b88c468a4b1d7c63d451d8c46089a279cf950e7e1be43c68f8c82cb15fc7089337037e0592277c5411e1d04363ab865e821304240868bea821304240858c5c8117022c11344d9b11e089a26ad2572f4e55542d587ad09ce3f348d844d18afe4e3432f44c198c20dcc56140a5814a027c01344bf8b3241ba0f1c22303c6034a25ed7670971056e0ab815b0661112e026844b188112e6113873f09f2207a198c21b066112de2a28527018e052a246c3f3214912163da924688ff05a46c144778f22089a225c0e724ba47fa210c5830b8d0c0e021807127421adc181847d050602bc058856d28a21494013430389fa1b24021829705f24e8434980712a124614ac0841f08421ad43499269230a112c18184772bee0e4c10e4477943a163c2b8444b8ada39fc223c4cb0fcd108633b857f03f6629c2e0441fa4ae526c29d96828833089c6ed905e82ab05549274415a7a24ef41ab415589321fa400c846d2b561fa40aa81d5000e00642369517093248741b583f1074a19843f7898b0d224b4c41c8097232e06c49448238881f13bc1134019881e12640aa81d5243a001c1b583f1074a19d400c81b1251a5cec11c88791e0e1fba00cc15503aa001c1f8840f0cc21a441b58499243a0e9404b92d30fde00642a3440f82aa07542a3809312a50fb61bb840087d7079c1f54327864e3d841948f6c864f0c9c19590b287d315fcab443e5812e1fbc209836a82db192431e87b30332216c0b68fe68607494418143e3938a009a1eec21f1545023e0478226879b247c3f743c99b1e089a1e1c81f044d0ef626882268767178432185de872b482c261438f81a25bca1c5c1df0c76247c80b436f8f1a1e2c841411186fa221c44491970d22122c0888e74851f0c4c4db83951c41098e45884391db108ee21383cc844f089c11d86a115bd08ee207823b1ae21fcca81838e84770dbc3508227844e08ec6b84227844e3354207951507162f4211dc263044f08ec1138bd08477103cab395150475089e1478d8b185e103c1138adf06de35c4941877508ea26ac6c64227881e550c6b887ed044d0e2e1478d8b0ce63632147c40f0ada08ec20786790d2a1fcca8a8bd107162d6cae6828f2aa2324c6a08d910afa364a1c5c40f0fe62b7c6c68c2f07165a3cb7a8d5d251a04aa1c5cc2f081e54545e887f330e21ee456f838b1a82126442387f91cc62a9c66a80cd07665a8463b92068767103ca8a8bd1108e1fe455380cd15be398c66a8c2f0fe661c43dc838b1a8211dc62d9282873b179c31c438f86fe3352113c4750cea089c207856d1b16) (ReplayFast.packedGroup 6 0xc6e8318dbb20d90c66226938881eb4e1c07a8a9a8507151c1418c7108263192141cb490635084e79a850f1e2d07ce2878eda83871d1c1e441838e8e177a0c0cd7f021630aa0a7cf2d1e6a142479141419dba140c76d4107827a0872033c0670386041c09c83850981041e033810729e904f68d0978d16b9041e033954300ce00ac0a78107086e004424a91e50f6604f401580c502723b9c77d814129864b7c7ac4107886e0044083849523ca04e40c081830f663b9c77d814125fe3d620c1c0670056053a0c0c067092a00ac09e814f8cee1aca09ec43723ca04f2083c067092a479401581391be611eca9294eb030252e414987b32b860044083813d870a1812083c1391dce41d477d92f10a96144482d4101908239ac451402b80560404031837f0801040601594f5027218bc0158631018a10b410b8437250661c4a9886950e5a4b0cb4d84530d624e3c2f78ad31d6a04bcc2c84e907910086010812a80cb030c28b402b816e00ac0328435027a041c6538283133e1804080413d856a18bc09e814f016e019421a86b7298e14e42638455194e1c948d68e16829f4b0c8f9413d816e019421a802b133e12aa032c0b700560a3c08380650955041e21782a92c4a14b439387252bb5019614782b50c5e02dc0328de90e7e4b0c35b853880cb0ad43178631016e1adc09c8e9f06de1a546f495d30a7201943bc86b10ae24b0c15685ef0a7a421a07dc955047102de1c283871905019629c818304b100ae0158065071207cc23e81390946394a032c0650c6200ac06281390f6603ec05b91d71f2102de09e8f5908e6382c3a380b681f718141c08a88816f416c834850520fd01961bb802b856a029c0508217041a084c09c86310c5e15a44fe832f0d621adc3568319068a1d2c083802b027a3e0c7ca84a91b8d00ae1618351213a24a417e90331f863fcc8228f53204601940a780fb016e00aa1a8c3511eba1e3c7aa435181f65c4406183512ed2197a1a8d04520da12a42388d78820f1d2c09c850506a204f40838f551fee03ecb8885d7018626d40144107827a0b0c09c909d05fa041c7a38fef1fda03fc18f97f0820f13c42eb80292666041c825902f1386407a083c13d06a6041c7e489c31f79041e0a7810686a740b43c69028820f04e401581b9016e041c4279701026a38147a643518a0a0b0c7bd8f791f063e2c84e82fd1f023dfca0d91a903710d1619786ad0d6e1ac409c862f13fa085c10680c52fe60d141c3840f1afd0d168228f8720da38d409e84a91ea6377c29f96e90cbe14e412c92c30f32164218cc0a1065e1ab435881390c5e27f42b48631014e085c10683192fe60d1420790511f0e152c09e8f52868b1adc1a2813d1f063e542548d7e868b1adc30883452f4a152cb228f1b1eb90d164cc8f510aa21e3482b431982721d2cb568f851fe204f47a880fb2e22030c32f886b2b5e607a07cc319062603e2197c0c5014218c4317923b02721ac435b86ad0946531c90791fd256e26d215bc4350021058e2528697068a52f47c940c5818a058c147c38706e6342a0f9c139070e0dd20b1c0c502c60dcc1bf8cb482c7550c062816300c607ca0b1c2b7018b0314033c37f070e019a062c4a12c0a03140b1828f050a029c34b82612a8e04e46f4832f25861f2408087990f2a52f41038b5d097215c44179702865f03142508163051e0a1405386973122551c09c8e9329a20c144d097030ae10ab61c38a88818b0a3c06281c38fe6545a062c28f0ad60ab446d84a12c0a168c0b1869703860312156c4a12c0a058cc489547045e0ab41aa83511d26494c3e494e10f363cca062c0a7060a0314ba08ded297a177a0e1c4a10d2e0984b0281633122551c1178ac70e7e1b3496186fb1d2653841a981c2851f0e2446d84a12c0a1774aa385a331221bd434b826102c615ac09c831329b20cbc1478570865f1d1c09c89fd08761784308863100b2166474584d70af6181463785a1065e2e0a2f0c5df009e27722eec4a12c0a058c34b825d0e8e0e2418993e908f252f42ef8de10096137c2a48dd487130e141c444d789ae3b621bbc13906ed135e04084d7208a012c28390428387070c79945d3870a320a2ccc387070a31fa1bbc46d03aa0e041bb806780ce07022c4c4350e8d145e29f8526884b1a4cb41441b8d9213f2204c27107ce21921f6c7bd07da44042eb910c87db173c40b43bf8cf60084aa8812a876f2b845568ae52a422b32162c6410c7e5bb215ec8d51079092e95a950d2619091e28e8d8282bb106c6bf4099a51a3322008c2170416004404c815d25061acc9f1864d1569057604c8011042e057411ac6790d65057604c80110ae261c4216934525061fcc00e94b48133004410580992782091c162947881331d1c04c80110416085c10884251c763f1c837823502ba310c05585d3081200a211ac425187e16642cb907f30264152084d80d1c9d032e3bf906681331d1c00880cb0d2a0262065c5dd008a5d3c4e4810907da004410b8211013a145c0a496ad09ce495c19d90b70b5e1b2438386590b062e4c2c480cb057a5dac95381ff189502662ee89c9008a15c4bf7854b0496085c00881090bba15c433c86b904164e844fe84ef015614ec2a580452fde5d3c4e484dd0132286411a409989ba1f4c32d85e1046a37c41df83b7013225542c98c60846b))))) (q (q (q (ReplayFast.packedGroup 6 0x414202dc6fd05fe00ec76d805b0c59051637e86f920ad016e28583a10dfa00ec4c987810a160e8437d86fd0dfe00ec02d82c3028a42ac1f490ac828b1bf4017832913c2213c09a8e05138e0dcc0ea8f85028a413420043a180760bfc37e8edb20a21be437e803b20ae00ec37f86fd20421bf401d805b058600bc4f0884f026a38144cb83430f1a4e4489a405b85ea40c201dc03b0a0e0bd4819803b0a0e1bfc16184a900b6419c1d091a9132d016e254803b00b6141c37e86fb07d21e3483643e98d6e1f5c3e985750ade001c3fa8437086210acad08a270c7a585499187b707d112a637c84a900750e864e7902280b700ec283851105ea0bfc37f86f905860e8486b90af139e016c4278135132e44f42f6914327221f4c1a196e7228117b637c82ff0f1a0e82034c64309b500ee17f803b1db9011e37380468077140c01d806905fe0bd476b40478c7a16342ba85ed09b500ee448884f00760bfc37f86f90d961b9c16186430c3e00f44e7827f28c6136c793839f1d5e163410a8a2103325c7402380650c7218f433d80270d5a2b5a30fc2ff1da901a616186ff05fe01a4281803b026a38149a0834327223bd41d6c03d05fe1be437382c327223ca479b8215139e215c44c864309b6163431e86b70f1a3cfa01dc2f505fe1bfc37c86fb0586191c01d83ad0c3e3c8477f8f3913c24b4442781351c0a4d041a193911e79191e7648ec71d8a3b2c034803d13c2213c09a8e0526820d0c9c88ecc875b191c2cd82ff0dfe1be47778f1d075a0ca432188968c8f166c01d82f505fe1bfc37382c30c86136c448889b026a200c3a18eed00d238149a0834327223bd2321c5290bda15c22f5d7150bd617946fb86430aea15bc25187e30fea10dc21895a10c7a07ecab446438d6e37dc29c463fa6ea55120a8c31902a1189614782b185622b72156c2ad150517b63af94670a52189421a86f905fe1bf471f85ed09721a5437f86fd0df21bec36586c92e2a51f4923896b002a149cbf489f92d5654ecbc18645298d17b629482ff0bd91896312852905fe1be436586c90c7e51f43af8e3f0c8615bc9239481002a149c32286470bdb1adc2f646478d2638fcbf495768c8b1a4c6fb85f7075627e4948464385fe4134075856f0df238fc37e86fb0d961b244b5924729020194a1097e91152086c069463f8ebe18b617f86fd0df212e2312c6fd0df21d7c17f97150971188e35b862087430e8478e85031e4d188626385392721187e85a85071ded1876bd7918e8c2f1adc2ef461588865cd2300d3db0b7617be3648389002a491a2f6d0711dc61454288850b20f6415cbb090648bd31a448c1884525150f561ea84428b3f1fb46bc859f19a117767b590868b47141c8a545a1881e41922cfcbcd0ce635fa2ccd1f919bd15ee1e1932d098115ae71c8e310a2207ca2a3d4e70785145e89191190a163c4a278d3eb2a8a1f9a26bd2c50121130626084d70a12143479344d79e3a145489d44c19e5e4564285914489733b8c82b84a98a0e419223fceeb20be11f6283906c88e311c47938f110a1e3cba238c4712242145489444718a2614448ac42a38546197a209c4131e3a3c9c2818f1088270e84890850b222d0e86288850722750e6e1c0912887131b2c26e852686c7013c19f431d9dbe142476e41f39dc207cc76f42b588fe2f32159c6b50bd90abe2838f08847f41148218505209104560e0836305660d8c0e08903048a0ad40ea83a5085e0e2418e811502aa0abc11f4389848a0ad40ea81c1163207fa1b1c1c1056a07541228b1903fe024c4b342b386c608e20b7c961123648648d1816e848b0e6c46482b3048a0e9409c984f02aa0fc43fa8661209e110c154904104d2070408896368567055446482450732024c3fa904f084e1672122c2b3000e0912159c15507120e9458c83a1107a001415943a18cea0e841d9c37104710e864168667101a3c1c43f4389874a05540dd823b11f50d8e1b184008703143c281914484f3001c13c83f086ef56840758a40865f1b6ca69947e85d323b42cf85a281fb03f4174429f853e1fba174c7ef01a615b43f782350fe65abc0ca8b2a853f15b406940fd8fde034c2b680fc846b1fbc11a80d30ada04aa11ac23516c909ae0ef925b092e0ba434b9292846b08d413542878cf2606211ac611079a08d4069426b84d60a7c1748286853f09ac20794e703be0a7c0d88fb90fe622ec31d8fa8853f09ac143c7f30ae909ae0d0840f04d6034c14f81550ada05542078aa316020a1a14fd4e720d909ae174826b1bea0414143d28330e21dd43dc84832c0e0eca004c31308fa4b2c0044195aa06034c33c81950aa214f43b48767053e04cc3be8286853f1a5412c85390ef656042f74195853e5564414829f01a619e434a86b90a7237dc0ca906d1c920ddc09581df081e0cbc7ff43779ce2128c1d085e7123a14fc29d96ff06a50a7e099877d2a060a1e4148f94832b1a5406986790d724a3431c81950a96560453141959bae1f0434a86dd251a4fac09581950b22540c3be81330baa0dda0cacdd70f821f1406986950dba4a349f5812b07b2461c3739391068655641a98009249a0aa414392b706ee5c0cbe68195081e0f248d6829e86ef2d441c38a9c853f3f0c76e90692066408c1d6829e86a702cc0e143518a7616ea1a2c5e725850cbe5a581b51611) (ReplayFast.packedGroup 6 0x1adc85b80e30a3a163c67380fb92d633aa071d121217244ec7d597f121c5021684590b7128a3342030c15503aa02a403087f511924442030c56f029252ac05481472b4202d430e816d20165a8c24c863b1c9a12c4307831901f5015637e86f900aa4cec25c86ff00c215bc01881d50df25f0c03ac7610801018602a86fd00c2184435b808501c61e3499d807481c71e344cc40858df24cec37e84b880eb11f4775406180aa4cec37e86f908261bf402a933b00c21e34115821480c3015499d834680ab00bc14d404782c63d0201dc7ed01c62b72018c02f0dfe1bf437c86fb058604e42ba85710cf200c402a80610076011c03a81172e2a52040428fa30f963e82042c6cb0282021477f87cb1df90216042808b027614447b390cb1cae434c84c900500ca4dd440c83e121a9050636590351c560ff40329498822f05048184075808e4cec3c684b8808f04e42ba9041267608ac71b802b016a01d201dc06100620bdc82086f90062018409c857505ee01543c68fa10076011a030c031027215d437e86c90d6e018417b84fd206a40cc281903080c31adc03090351dae144481840618d6e1fa499d813e80ab04e42ba86fd0d920f5c02a87e90d6e04fc1d08055805e04e402a86f90dfa02d417b86ff0df6045a02ac0550d920f5c018806102833b5c283903280c304e42ba86f90dfa018203ac28f1dd5015601886fd0df2015481881390aea01862b88679017e25c403a810300c1015602a81390aea1bf44c940558d920f5c0828031027215d437e86f90c2205041d487e900aa04fa1d4c6110ae215d433c80bf07520eb4035828700c10eb62858eda87531844868911712e20bdc3c0851682831b241eb8031027215c4294802f0dfe1bf437c86fb0dce0b0c281814105ee0e8486f90dd0f96436a0a0c5110c22050409a43a1820a015617b8054868f1fa437e813e8283140c2ca8eef24123c1209fc13f1dbe26642839060827f0504288850b20a104d609f8134864b0f7c01440bf818e02fc2ac4163a26e141c8aa403d807a611a08bc5750ae219e4c0486b900d601849cf8163243e0f4c08b42f5841a425c951429b8d923d12147c08b105211f44cc4289807a136a13dc7ed1ab108ae115850b0a224472115cf230a063c5a09fc13f1e2a140c79042159dd626640a2c507228504fe2858511223504d6892913f0a0e3caa071c02f016900c614d802f0062015405a8139301215d437c86fb00aa00bc37f83010ae219e435c802b01c601acbe68b0f273e0a2408bc28d022e11aa071c6c909e5018696f920f0ab1015609c85750d6e00bc37f83010ae219e402a806b00c21acc25540618aea15c433c86f90d964134b8180e300ca015e1f192de80ab1b2401786ff060213f437e85da80630a6c09c85750df204140238151006200ea023c1051c4a37d4147403b805e1be40a883192d6e12aa018c7f3095500be37c82ff00aa011c017813f1dc500be02a8031068e00ba018c6f9008e0bd481c402f8df61be40239087005e0b0c37386fb0df21bfc17f803b008e520432197150b960bd402a86c9248e005c02b80610062051426d8891026a08ac390827a828b0b0c37d86f90dfe0bfc17a803b005e015402397152902190c3649247002e015c71f86cb0b1a166c0a290111f76085451096ab0c7a0f04bf4806529d10516017859b0b1a0b0c37d86f90dfe0bfc01d80472902190cb8a85cb05ea01543649247002e015c03086fd064a051485c8fd71bee17ac10a8a212d56422421383c107ce2b3c54c8cfa864b213c09a827104f742246fb9070828b163401886c9248e005c2e586cb0dce3a8413f839f0f4a01a484485fd1bee17dc13d8f6f00ca0c92034c721081101867698f391e4e37dc844805b8e421e4c20440579c7e1b9c2888ef31dfa3b4c79c803d068e165426d8891113604d494a880300c209c405c874304fe3cdc8448eaf1d960e7c56987db0bee1f4c9ba83251e7619dc0aa404780aa00bc01d82f505fe1bfc161805b008e3b5476b89cf235201a2023c05b00aa00eca3e82ff0dfe04fc3c68047205a38a435b856f03aa052cb8a853f0a9e5262023c055027e1e3402b802f0062016c16189cf0742213c42b81e7026a226402a802f00760bd4161806920821adc02340698d921b3411587450e420f6442c802880b7015401782f50dfe0b0c02d80690a22409481a89cf109e1e0409a83a920e501a601782ff0dfe1bec37382c31daa3b7c0348ee680b7016c01782ff0dfe1bec37382c30f1a3be47a08f2d00d300f44e7859510ae2264034405b805e1bfc288878d217a0154017851105ea04fc3c690e700ae00eca3e86f90586273c19483a1109e04d43c0874522ca4e44a4086430ca2054480b8cdf034e10042b68ab080ab00bc01d947d00aa14447c4803b028a51f417a8f810f02016a0a2d47d0df23e3202dc03b29021b249238055005e51f437f86fd0df637dc2f593911f323df47da832919510156017803b28fa0bd417f86ff0dfa1be437d86c90dce0b0c75c8eb71d7e3b0401e89cf109e215c09a8899248e190c02a84db0de64d042ca8eb3075a17ac75d402f807651f437e8f85028a016c17a86ff0dfa1be41619057204240c401789e10f02213c82c813507531f4c1d4822a874300bcb1689e0828b0bfc37e8eda80b71bf482f878d028900ee02d86fd0076)) (q (ReplayFast.packedGroup 6 0x3a40a59251026e3a1c10a81550fea1d24b518046842b12540ec41d19cfe503a0e5c2c30e8d0576b3489ca800f04e400381d4804311ec6f98020827304e42ba40e186020c2402695d480434834a0888dd01c2054c979802703920082088c77111ce421a07bc577280500ce34a8469094e1fa401980f702e605741b8937b06fa2cac4ff8cb5070604442518c5713e602a42068f4b03b20f24185856d24ad03de25384aa80671fa401981d101ed00ce1be84a700660d0c0e5815c83a3122c23487e9108e465c44389f306fa0e0c264840d23c22e846618c570722568c6ee41cb88d21a4436b848b2bf64dec1be860d1992330c67583830f8e214203fc24315a901de03b928d05061fd4a15844f1c4501de94681cb0d2618bc35a807700fe092c0e88a0d2aae2ad40208a0b0cb20e4c1ca84730536177a03fc077251a1ad431781cb04420eec10d8429085a1d1c26189a328420a8c317821b0d262ad41e1865915560e4a03bc9a30c5e15b40e5807f04361ff403b407fa51a1ad431786930396092c5058147014607445068ab50cb2161c1c984b3172501de0e5829b0c5e4a349d3856d0d6a0854110821b078610a4216829705460054005942100ee08b412b867f055e126c126807e855f1dc42388573059614ac54442a3a4d240ea14dc747085e00bc131429787f252da147c5150a2244b2109c2131e590a0e21687f484c708f4203873e849710bc008423d8e8e00bc8f942159346282c3d94201a01e17448ab410d83b21d1c01784a323e604343ef41f583964bca0eccd3f036f00bc3a340cfa562335c0678bd2826301b4098418d8e124bf203fc1d918024dd403f416381520e8a0afc31314c20d5a0a8cff31fee14147f840478f66216c0234141a2120abc87f411f8d221982086c72529b9039633b85b50b4a16ccbcd40d98546043205bd12d0b463cd2016c02d000e004c0af802d805a004c2b684c2805b02dc08f82570d2e19ec100846723c645f407280d90b9200b208fc141016f047c05b8399031a06da08fc311016d03c61b286d509f102de00980b7023e058c0a881d51586033400982db05ca07d4078861483eb0b9416d88af08722564b6c901e82a3058c040811f002603ac072930902a219ec4578439042a0394457984f0496036433d869701d6034c226823d0d3624dc2a2857303e9085619f917c82a3613c0a84163823e034c0b180eb309e08540a8c36902a10856075930901ca613c00988af029210e476c824b082e0a0a0b1c0d3002607540b18215090220d41318abd050508560ea81630ee22b2c771411f851e08548c2811f01a6004c3b88acb088615f4825428f802602da10ac01302be047e003956701a6004c08f960f0872085208fd1e30cf61a5cc2e811f29d2113436f8041009e14640e14215894a1a5c9a8940312ea047c009857d0cf61dc4039867f23c6536c269836319be1ecc2ee86130c09063e29d804f0b765e920b1c16300da2644b2d91e282c71a5c9e0826100d61134b2b4151802607020a0c0072b9e008209dc38306e904c633b80ad147218ac7fe41178e4a03ee08b874681f303e407d8725022f00bc39f40fb8e8e03e69f180e3a0ae41ec2829064813f13f436493a1029201c402194df052e02c418194510c5e0afc36c406180c20e041cd8509222d018689091590a0a44ea02bc3d314fa385a02ad0570a06419201dc78122a643d4864913513863eda01bc78122ca454c281913480631e04847402f806200dc01d8acd0df21bf437f802f0062015417b80370ae2075401d809f00c21b2c032867900ae0544158409f94fe2b3201dc7610075018601d86ff151600dc018904d159900de01b80550292413401d80610fe601d2030c03700aa0524826809f0152051c01d86ff0dfa1be437d87f50ada500c85b8cdf01a61adc03089930a3a163c07d833280c305640698531077a0ccc4b585c5122e4bd42c781a91e9100de02a80a9028e00ec36484fd05ee00bc37f86fd016a00dc0aa88c921fe03e4884403780aa0524826814700761b2427e82f70dfe1bf437c82c30ada0184071878d022e428c7b28f9b0e4614c4195803710bd045e194803c81f3433c85489c31f4d038e1938cdf0a623d4a030c56d029200f4194832b1ebd00f63af8cde80771b2402a84fd05ee00c401786ff0dfa1be437d8061007a453c28f90c521e2140c8b086b722ee00ec0a381491f6229ac7ba403d8df61be437e86ff005e00c402a82f70d9213f403094f5007902168af914d0a0644ba01ec6fb0df21bf437f802f0062015417b86c909fa0184042803d220a43ec281910b0d6e00ec888403d810a1bec37c86fd0dfe00bc018805505ee1b2427e80610d9600f4032803f0ae219e402b862509460d5c26180f880af00fc05f806b00ad00f637d86f90dfa1bfc017803100aa0bdc36484fd00c202142b886791d0e156429180e300d6483c0988343094200f435b900b04c22a0ca2983d2807b1be437e86ff0062015417b86c909fa0b0c01d90f322664544863803d1c09038e04285710a521bec37c86fd0dfe00bc018805505ee1b2427e806101c600ec87990c71f661aec7bb40e38ae23a1ca5586c909fa1b3435b900b15060f4c9cb97af28a60d5c55a97932722063a042c6fb0df21bf437f802f0062015417b86c909fa01842b68147029202a482680d3010a) (q (ReplayFast.packedGroup 6 0x941f8866125120464423884b0ff220241628e1a804b011c002813903aa00640f382450362018c03a8239074a055400388410cca00944be918280c701d400c81e702d9011e002849f00ea018c00c81e7000e04e40ea848101d6011c0d8888329725f7c11c919305d65124aa5845b012e1f1c81d91cf0816112c0fa409780ea216c00c81e7000e4bd431b86a9202a0db43b687cc808f001403a801903ce05543fa8b19008e1ecc42d86370d52459a023c13903aa5124031400580ea00640f383e5000a10f4023400580c6126400291e8804b001c09c83f100c607543ad875f117203bc012867d2b0208e4330933f0eee1a12002c49901ae018c00c81e700ea04e40ea8005074a05b413c8097017e1d6c3af88b901de01d400c81e7087e018c23c800702720754903833d06760c549eb40bf80ea055400c8007074a0fc48c191ef1236059c8cb88a3023e4a2a04bc0970afe018c0aa813903aa540c05f878b291e183c06680e98e5e037606a9246800b01d400c81e7087e126406b869900c611e4003813903aa08b407595a12fbe4874175944914aa48d4197930f04722454031801903ce001409c81d501ba4c843728eb1028e18f43248f9c81bb49a430740d780ea018c00c81e7000e04e40ea88eb03be035c07594b92fbe5124aa5885b05cd035e003801903ce077c4758097074a05543c59183123624948cb880b00ea0064003898b0202204206ac071091102fe0028ff70f0a3fea03ac56f00c604e40ea80ef00ea474c22b918f00c604e40ea80ef00ea474cb9380bf00c600640f38155000e1fd49ea88eb071502fe031813903aa4d3c08a407580ea254c2364097800a3fda03ac0630272024c0ea4063846e04e40ea816f0362018c1d280750032055400383f10cc217a404b406382de04e433181d480331fbc0318019000a001c09c81d50ade3744a1a97330d0203b48c390f702ea035406b814b25f243049c884e90b3a0a6405f8b6281af04e406b81d481ab006409c81d50ade50d46e8806301a9035e87b81752e6602740a3817c81ab00140aa87f510b61ecc8b8878522f1018e00c813903aa56840699327027200640ea95a101a6018c6f987b310b6044200cc7ef074a001c474814100c604e40ea8401003206c44a3401980c601d400c84332b6a4e6c09b846c8033001c1f88097091e055403184012386246c23a836b071a14dc43e8239061a125404b836b071a001c1f8848f02aa018c20081392386246c8cb81d500ea000400280190cc2035445c80dd10f210540da92c701ae0414137846d06ae549c9aa900701520aac3eb8ad3081e13042a586290a9e403431982090b4e108206ec09706d60e340aa8063080204e48e1892110de11d40ea800501ba2504054843701d20c2c155827702c6075c42d817107690066a8b801908d905060a0816f92ce07020a0c115000e23a41d2831f028223940e088c7000e04e41f880bb06d505060e0813903aa024c1d94137800a04dc15d82b90d92074c005829505b904de00289b1143e5e3c2c990e9059a443a074c00502720754054908c808f1fd40aa904e800b001400fc72b01f500163a3802f02720754002873f0e4a1b4c11e80a905fe011c00381370c760f340a080e9003e14ba0a0c00711d6077c80491891191011e00280070282011c202802f0e7e08f4369872503a604dc47581df0c760f348088781202504de70c93210fe9011e002804701d2167409c813703a903a601782ff04c5011e0028141000e03a43fa849f02de00bc17f929d047a4c84023416f8272075407487f5026f06c40bd823881d3068407481370b3a001401782ff0e7e08f41a54141827207540548746826f06840dd80e9800e04e40ea81b1092616dcb9d921d04720e9494683f101fa170c248836724262082023c403003f0e5c3554005827207540e58047003e001411c80e908f611b417d837702720754ad084310856055400383f108020dac04b846f117208a418786cf2b3903a60e5846d074a011c0028475003e08dc0318239081a001c09c81d5085610c41f8836b0fde025c13c838d13160d3441c4005803e06ec023801f081a072c0aa800701d21d6c09b83a52306246c8cb82bd02aa001c0028866826f1be409c81d5090203ac09b821481d304e40ea80e9090203ac19d8137a9120902074c7f50272075407497c305f61c6a074c0e902aa095484540e9874a05540038667107a05bc411401f808e04e40ea813701d20bec0a0833b1b920c4c00f414182821002087c4a3021d050609b81550ec2422c3b080e9005e011c09b87f5086e1cfc09c81d50362001c5c2863b11d60f340ef9010826f1be409b81d12826203a09bc6f903a237a439f4047808e1be40a0813703a3074c0e84137828204dc6f4852c83a327a412d414183a204e40ea81370602011c37c8243066a5614142814b2c8a51f43fa81550e7e08f40a0872524ee2392121c1bb03a3011c8c481d30a5904de02381cb026e1d6c39c815512c607441d2880511f61dd440741d1a30e074210ac13903aa25dc18b86e0826f4624b4b8047808e0c04074c1cb08d9011e09c81d50dfe15bc02380ef099603a439f823d0e4a1f82074c13903aa03bca1f87f4808f011c074939b0e8d03a63fa86ff02aa1cfc39280312115011e2b786ff000e04e40ea94ed1bda0a64070800d0016) (ReplayFast.packedGroup 6 0x414c9178325206107fe7e38fc50a1e3f020e4c1c91fa23f542878fd2839340848138123204900fe021902300823f0c0a0809d038e072401f804100ee07fca9b90510dee05ec81990611ea60b1c2cb81b917162b0442b80d111320a220ffc01102821782057c141013a02ba0e4c16f0282027409c857f1f4a3f3405741c782de050404e81c71f4a50ea0e3d49b028202740de9023038e050404e81bd002241120e3c565028202740de906302820274022801128be0b840a0809d037a0814a1d807700de3fcca309032837b011403880ae8377003400a80ae831b35846bc8bd71b322a7c6a141878e5203ea0c2cd972d8e2f7a0bec09f046647720bcc38f115a22dc8cb8843088905de0b780fb047a46f2096c57f05b503c61db8ad881db03ec11e8e0c81cf0814108816f028202740208a4b04be0d04b39819c817b0f7c211404d828205bc04e81c9044203b4029933b00ee50840be8255017a0c1402640bd8282014c06a800b00ee0a442a9804880fb0274238820700a614d4bb891d90782061c0bb83c70e1a02f48c5848d08be12d403e40bda54e15ca03ec4f701aa5ed46e492bc80f301e404e8053009203b411081e7249213e428c86c9290e01f415597b51b9202fc278407d89f21b4c924800b002e067411680a3017e03c203cc09d00a601240768221030a062c02f92490a325ed40eb843a80bf067c026c11f08750126024804d01d9012604e8053017a140403d8437086a49a499d924729ce0c14364816f037e07142fc9257044a017c14c800d00925e540a5865f0aba16c4159405f87e6111a026c053013a088421a843700be1b5436487330e6e4f6c1828471009a0a640be87b100f207d40ff81bc80f30d240ce816f02b6182202fc053248e02741108437086a10340b08053002e002c03e830504ee495c23884f900be06740be8cb9040604b4232838d075e21bc490837d0b31017e0b781f5031a4ce2029c09d0786495c02f830b060a10d4217843701ce130402987fd27b6081c0c281790d9a1b2400d81ff0f92080c19d8dc907e61bbc9c880bf0fcd014e04e83c324ae017c182830b085e039c07680530786495c1828079037643ac0f284e502b60b720ddc3c30322012c0a594d1027b1304b20878b0f02451c2858f3081cf02743ad932d1cfe20bca7d80eb0002003c0058aab246e613c09e81e501b705bc2dc405f80be02741e1925701b6078c3fe93db29f646c436484c101ce4c342b940e7813a08840f181530676372407381c723d207fc1688a1f0a49036e04e83c324ae06ec2a6827901de0c3c06d857b09822aac270804b276e39fca56876b0296391c3a8844d06b2014c8ff40db8a9a04e492b875b0676243c06d870707120c4407685ad0b761c542298de086231d6c19d8207038e54ec21d430f813a09e407783c30376153409c842d041e12bc0298de108be331438a85bb0afe03b4875857b0ebe34741b68c8e84f302741e181bb0a9a090e05f8242837b1d7c6bc41bb813a1dc4260857306f200f202fc09d078606ec13c81851be606f402f430d80c21e343c5914b22ba140c89640f7803615fc10282dc800b03dc00240338066001209fc13f00090c26322800486070eac00242ed8c460012175c621000904c6098800485bf0b7c00242e78c2e0012072c0e500090ace159800485cb0efc00242dd8b5e001216dd40500090b662128004827b04f4002426b84d60012166c6b300090a1e1438004820f041c0024195832a0012165c54100090b165ae8004857f0afc00241918322001215ec37b0009083e1078004803b007400242bb9262001215cc92d00090ac63f58004855f19ac00242ab85da0012151c6d100090a6eaa88004852f0ee4002428586220012094c129000906f60de8004850714e40024279933a0012137c9e50009096e4de800484b3266400242579326001212ac9f90009093645780048497131c002424584b20012121d51b00090906c0c8004847361c40024237ab72001210ac98900090826516800483eb25ac00241d7aa8600120ead1a10009074ea92800483a35abc00241cbafd200120e0cdd7000906eeae88004836b53a400241b1a9d600120cfd50f000905f6ab3800482f7478c0024175a68a00120b8d283000905be349800482db1ab400241638c5600120aac631000905063178004827319dc00241378d2e001208fc7f30009046635c8004822b1adc00241118d6a0012080c6b1000903be3578004814719ec002409f8cf2001204ec0050ada02a400880a3013a027c82280ef208d027e002809d0ada02a404f818313924fc42af409f800a02742b680a9013e060c4e493f120ca1e2c831409f800a052405180a9002214240c196ad13924fc492b84e70cee409c85b833b0e0e135416c8c4920fd02769d780050ada028c054809d000a5d3c0a493e3267613f49dd8e7f013e255485b833b033d03be284850320864fbc82440ed843a086c054801081d71d3c25b40d7800a1b743a68b2e817f1a540024097800a1a5425181d880eb15b400240638d9213a2023d07b1eaa14c482a40258afa0c8200cc2570009001ea8a8005800a01d400c81e7000e04e40ea8047074a09140d88239004a0fc4248806310224d7c42588090cca238c3bb84d880c719d400c97bd10f1009602380050272075400c81e7048a06c411c83a5000e)))) (q (q (ReplayFast.packedGroup 6 0x1c0407141f783ee08469c880bf009201d4272800d00164a04001926904220c0c32f801d020207ca108c07509ca003c366858b041e07cc2f382ec83e701d4b56854d24fa20bc0f984c106fa00f2101d6810ae5057e99d815e83ef045c2ef40e9809203a20f9c0750a9a5ab441782030981072e09c81c5817e04620ddc137060a0c2c160923682b738e42848e3481bb012406e40478092011c071815b0a0a1e0482c415b9ea614c482841498092058c28c83c8827f051c4aa40e782de04e493040c38da61b2474988cd246901360b6804c816f05b4080800d0016149cbbc40a78092052c03a87270e523a4c125809723fe1fa408a93ef027d012e3c38078809301240b6804b029205bc053971508ed029e024816d0096052403e404980960524024810108ee02860c3807d83e606ec289851520a50196109828f22ba144c893404980ea0124a50807d0572012403286d30292012c07d83c880fb01943698149009601f407d83c280fb0afc03286d30d9601d40a480c300965e5427c807b2bee47cc0e240798142145c28180a680930124025814901f61ca423b804d822a0432024c0e703ee196c025814900920a7c0268115079213eca4c84f924921b5400b858b0b520dbc45440778f1a1e2c05b404d809605240e281188093039c0fb804b029201d40e5811902b60f0c108804d009213e4a7393eb0d921b4c46680788093012c0a483c3267601d42fc807706620884024807d08750136025814907864cec03a815b0cb64234112857f0bf20cc4110807d095a0134a5d4225809605241e1807502b6162c92494e71be601e4bdd97b484231b342c085850979072e08a81cb0f3207fe12582832969072e0a08155009605242c5801724920f220dfd06d037e14142868f1681cf072c03a80e6839701d473f804b0292072c27c83c8839701d4049811903ee196c025814903960f220fbc65f03ee1164025814903b215aa0fbc65f000204543c68e48809701d448794a724ae012c2aa86cb027201940ff816d0b4a197c116845308be07dc4ec41ff80ea07fc0a48123029201d4a4881ff040f3b84837850b20c507fe48786cb00ca1b242aa9257294e491c63a816f033e15fc181822d08a6117c0fbc3392f69078e03a815500a506fe79a8507225905161159127028a3cb2049c115012503ae00695ec812715c40df8e7f01f61dc427e80eb012506fe73f80fb0bbe1d6c92b978529f64cb46d681e30662003c00585710126039c73f92b30002491c1fb81bf00a65a320f1d4fb1b5a078a0ddc1bb03e506fe088811501de4ee441740eb87ae4cec596814a81270454077875b0e8e07fc0df81e70ae239fc029800101d64cec92384f9060601ec06a857f009a088444982ab08664a9cbda8093126906fe06981ff0e8e04540df8ee120de07dc0dd94fb1f8d06fe0698571022a07fc091874701de1d6c73f80eb00020f5c27c933b0606052c2bf8e8b0aaa10440df81f283ff1d1c08a8dad1cfe071e27e85de838b07cc0dd8515037f144c12b41bba0de144482a4123863a1454286906081ef41f483985151dc9039e73f80fa815f05bc09c8ffc814f141c79440a1a27a145c2888f1e813b00fc2768141013e00cc2bf8fcd0036072410a4033813a047c019409d82820274057403380ee050404e80332a6e03b407d874700da06fc0e28725014e15c4050841d026500ce019803f09da048a050ca6906b623d2019c03f09da05bc0a0809d008a5ab4ac1809f023211cc07b8033130e004417987d31baa1f54ae78057a33623d2019c0f72d5a027c0b7853b0282046456b80452356526c2b2809d038e072410e8033004e5ce4050806f09861f4c0ce87d513624e5c1b089348067050402296ad02de027c08c81c701ee14ec23991ab2936560c2b2803f013a06ec01985090fa65902019c1410392087404f816f15ae04640a0809d0986039c0ce8057204e41ec7aa832d19a200cc5fe41c982de28742fd817c838f03dc02291ab2b06159401f84ed0282027430582050326071c7e384bf20fd071e284878b20e103deb5680bd813e0504166403f82de050401f809f0232047c0e3403f817a00fc053814109ce139420d80f6838f00fc05080bd09ea029c0a0809d0372560c2398dd50282027401f80a7014202f427a81b92b0613a436484fd08e6526c19384ab159906e60cf857f0ae2060e29d826e80bb01743c287812289032e06590628213143c3c2912e817b02f401f8183028202740dc81c9038e13f40c9975b0211064e0c98d828393029c0b78141013a10dc10e8a1d0bf205f42b841b982de05040e4864d0232047c05381c9038e050404e8587267606e422441c9840a05bc0a08a30838f05040b7857f05b6081451541b9852651b40ce4183817a048e0a085de817b00fc017873f0e52414401f802f0e7e1ca411e82150e4a0504076820505ee0bfc17e8077058602f40148fc3206641141ef85971acd02f686b9101215e3f8c89e9141037246a415040af8536027c2b8403f807e071c0a08071030500fe0e380110282079c0578041007e02f47ed8fd91fba4ebc2878fde817b172c9a990430246411a01fc141002202bc020821d00ee010c0e385cb03ce00fc4898603275e07240ff8207017a26c40dc885511ae41bc2cb8626817b0e9c09182e1252e215443d9035017a00a2103c1ff20aa) (q (ReplayFast.packedGroup 6 0xaf201dc0151e223cbc37e8729006a197427340358dfa38fcb8a9251001613a429d82d8802b38fc39c80151e2200d40018f2700763ce42de8ecb00aa027c29d804b2676422477e803d0b9605bc20f865f05e217e46d98ed280ab1c1c36084e7001a002c63a979501b500ee71f803b2112014e2fe804b0e665514024924700160642025c09f0a7618fa01dc0351e4e000c39c8e3f0f2600ec04f853b26763bf401e85cb02de107c32f82f10bf2016c769403d8256539c2e88ed280771ce471f92571de62ecc2c6933b05e207e47658c7502de012201ac04b0be600d4a4988a9007500d6025816329363bcc37685f31da617c484485e502de172c39c8e3f0a863abc99d80351dfa0bc4138885d24aa09fc1cf805b1e724d2c2424015a0ae005401e804b98ea011e71f8038807b00f471f85f30072524c4544015a0ae145401e808b0106021c00a816f1c7e4cec871804724d6012630087fc808f05bc2e58515011e38fc04f853b0cbe4dd42fc9089202201a40f487931fca16f48b04015a7a2438c38b94e718ea61649f590110a963eac8af8f6f069e02e400a403d8a2a1ce401e804727a24f649e890e329ce551463a9859202242242a58fab04e2135c7b740478a2a00f471f816f083e42e41718047027215fc32f853b0bde139c006800b2f29011e5d9933b21c611cc7b7816f0b9638fc04f853b0cbe4dd42fc908920220f9c138886110c620c427f8a0f01223f947d5804f00c60f5a01ece3f007200ee06981550282293a01cc10102da14ec029865f0bca492427c80172ecd00de7e488a903ce00dc0b18ff903d6412c00181db025602cc83d81ab05860bcc17c903920524ca401c885d24aa0f2c46f8f57063e5cba01bcff903da41c200fc0eb2c89007608b823d0495005600a81a3034a26e200ac26910021fec4318825054e069c08d400f80de4fd2001c01d0272012403a8003001e13b406e80d50a324f8ca84803f02de058c2bf93371f9a030c16e400f8006051c00e8139009201d400793f1008a27240f184e70d9a1b2400f819f01024e4405f82eb0fba04643e4801500a62054118845f014a0d7200ac075008a139c0a3801d071200540648d010161007e0018075001e4fc44e48115003e00c6b20805d0a1247da00fc00f00ea000c00e89c90092495c19d87d3042a42dc6758ce5007a1682007c00f05ce007c08b8003001e01d4049814700920d6c01886c306764aaa018c13f0005008e2bf8176801f003c011803700ee0202011c0751cfe03ec011800f801e000400e819f0006012403a80f91cfe04249b386cd0df21c1405482eb0946078c3e48771127a21dc04a844301c5003e1b781170006051c02380fb0d861cac3c6803a800701d402580030092052c02a8031009a003a03bc16d021900c6018809300f1003e024814b00aa000c00783c280ab0074024807501ba14644a886d315ea039a007c00302920072001c04b00061b2437e870301ba04f408a80808007012c024814b003a01d49ed84e7001a003c005800300ee039c0298c7500aa029c07d407795ea5e54af686d300ee045407d8081836a011c05b4077af6646b409e405580ea0cc4025801d0272078c0ee81370232024c09e4053827205b451d404b8092052c00e807501d2328c0258747285a014c92b80550212139c19d800b0006495c09c80bf0cbe169410184c080ab01d4651801d027213849c892f9017e08c49bf405381d2070c025c11701d201240a5807500a60d54182925700961c14084405381d201240a5807527220424025925709ce1cc400581bb23fd012e1e180d9022a01da00ec053022e007403a8e7f01f6014a018c04b02890076029812500620454029873900ea0074271807901020154480878120c9015602a878120b2140c839405580aa41c203cc4130f0201e2018c0850f1a00c2042d0850f0e422a01bc03702e21e1c0424171a2a244cc2819162806f1e3401b412580924ebca3e814a80a705c4092805301d247da0b8c075003a138c2ef812500a601d400e84e3022a06d40b8807780ee3cbc8948507228906d6023916f0f0e45aa0b8c11500ea0074271812506de03e2092c01d0212266c02980750126420a029c075003a138c06c80931cfe04243c780dd0f0a014a084c075276d036606c878b01f211c408a80e90f1e06fa06cc78b016e04540849640816f1e3c3c2917481531c14848877080a744d42829152808f1e349be40239336106200ec049017e007436480530fca113403a82eb036e115c71987711ce6036405481b502021b74122810302e21b2c96183450282197c05b829f15ea13940a592ed00ea1dc427580470b3e008c2b1404780ea0df40238cde81b31b2c364807507ae13f4aa292472fd60c22054c30d24fa5ab409e405382e201d408a809301ba03ecb208053053e14746cc875f03e6018200ec01d022a02a200ec01d020202a607481f6803b4e4400e812500ea005494082eb002e128c05f86cd009202a40fb814b2ab6116c228845f01b2179c2c540a9a6764fac1ab845f26e900769348211022e0f2408b939124d207dc08a801d0422084c054821701c710641b781ad01c6164cc058705204d084e0a38117272249a40fb8115003a0bb408080490006084425180bf0d9601d431c855b251a179c165865f2cea149c064835705de227411f836f114a) (ReplayFast.packedGroup 6 0xf22046c0030255018e0d481ab182a0e1c55940518f2a05d2024c0bf2f0d005e0158048801b0b0c9b880030a92005c03182c3011a4cec50f890f001a526c0288295078a0b5493c801f09960b140ea865330b2539c095881d04ca59042c7821b0ef90036031890f0a760b0c04684cf001a4cec04f8db706761d9419580ab15420d6c0b796830cbe13a42fc9839025d02ae16186bd06da2b12031d33b05860234364870b248e0f5c0cb807b06b602ac0e881ee802f4cec161808d002e13743858db708e6012c19d82390591005e934800b002e4fac0b7933b05860234274806301825a0a055c2c30275023600181bc810b02340eb8085000e02363f68d78810b000c07f80850ee21e347ab408580060c8a02fc5d100b5015e1058010809b0814008402b809a050408a82b1022a00ac0aa83c9105e005401f8057004b1f2c0124057822a1c1c3d7921703fd00fe01f8eea80570834015404781b606240b780d4806b004401080350586164c3a38ee1011a170201fd0830a1a41b201ac011008e017c01a8219007e05543d98057022a424a01ac1410069017e01084c30022088410d840d02c200fc02f8ab715ba2ab456c822909160df405d405f80420e1c6418c2b179a35fc21781b32a7e3a7201fc021086a00fa02bc0210559011e3f687e905ca02fc008802115ba320c6158bcd1afe011c1108119085e10d409c809f031a06cc51483ce808f00840a08155056227f400e840f079220bc18d4035822a18447248eeb006a096423f85132e2a420a01fcc83070e2b0a008c01109da00fc9d04011804600ac0019351004203bc0888571013a27f402f80ab09de0b9c3e989c90a96056c023821d00220be4179833b0faa015a02fc0030ae2027401089fd005608f427740478a76197c1a895b080570454011c0030046011c02e809f00be03640aa821702da00ac95792c301ba50ec03797cf010900ae023823d042e4e84001802a81bb1314b0c95af02f9036602e80cf813e0712053d07920da173c7ff40678402450a02fc2830047000c0114047828200fc14d84ed207d00ae11f8419004200aa011c6250043011c011842d00420a5a011c023022a545c24a95bf041e017c03382170169019e0118155022a008415887b3022a0f24417801500ce009683f90690a1a0092033ca830c0a0234012405f892a03ec3a381170e56476cae14023a64e001c16681d70272027c001806701e10086993805f0e8e10dc0a080ed02ee03ec39585870046000c2b8803300420c04752822280bf017c0538046817b00fc276814102de04e4013857f04da006c1028ee8814f10dc008405f80be050405e8df30762029c0e940bd80ce000c0678433017a2b6408f81d7033e0eda02fc06701ba036416f80cf02820f0c21684370866017caa580031226075ca7b895b15850376067842d086e10cc02f8605019e10b421b81410786244c74540d98282036206dc14102de04b426f80d4819f4c9c06781410442088c0038153033a013c06cc3c30c0608e2067c14102720b32053c04f023e001c87c4055881e1a346438482804f090c02e805509be13740aa8003031604e406782b7043a029c03684f501de14ec2a585490cbe16e42c0858307a2397c013939901b2036c2ff88f481b70554083893302650366a26964d0265033e0c581550436090c061805d00aa137c07780cf01ab07240b240cfa9ce032609182068187055409c8589038a015402e818b02aa46c410e80a705fa01b41e984f50b56060a02ac18b02aa0b6c2e28055025a194c3d680c3056e087403680c9022e1cfc11e86d31d2623340f240c98186062c0aa812d274204e416d865305ce0462061c155031604b4111821b086a1d1c2a340b9805a000c08a82e526a237146788285120e5d0c07040b78b0a160431c40b1ad5a02be0b180ae80eb15fc0bb8074815304cc0f785da814f000c111804528bd00ae0159356814b071c03e40938b021e541624087b0720d7c4864085802e002c27484e50d9a14ecb254083938200d2040c2f7161e0d6a03cc04514a101de207808b1db901d60b1807c80d307d43d5857f02c604e40bf818b14da1fdc0b780031ffa05dc1e180630ad6197a031c5210a4609cc27b802680ab04e40bf8274809318e400fc01f02aa000c0b18353022a0ac200fc11502aa058c00f80fd000602cc0b6805d0a92298c3a380150242022c3038e3a804b3bac3c48ee0803f16d42d285b302aa000c0598163027227f40b6805501a6495c012844308820f546fd88fd08a603fc024865f18ea007c00a8edd1daa3aa4207832d019e2b3202ac16d02aa000c05981630a92298c3a380150242015472440258006055405980d301ca00940248ed880bb000c2b84055835a023c01e4049811e022c5614047823e02d200ac0151dc6011c0244035820205b4a49804f0b6a152c29d8a770cbe1b3401a81570282162a024d0650a1a41ea023cee3002a0134832850b20e100f607e88288077063c1524035809e055c48c97aa802b00340c38ee30a2641ea006c00d002a00ec99d9057006a43a41678047267643a404f8e3f0006456429d804b211200f4a73812b0ba2406201ec7211c7e172c0b7865f0bf240641f3827110c220c446c8a0f0e7a3fa42de916c806b415c01a800d9c7e415c63a816f00920644006800b248e5e5436484e30b72))) (q (ReplayFast.packedGroup 6 0x1f9c22c81b8802302fc00887c3047a007c04f81191c1213740524011817e004411e801f013e551402c83f50232009c3e9853b0b72008c05b4011804a08f40084025802e551428087ed03ea003426e8e08802302fc00f809f02321f4c00880c90047000c00f80af00b215240184011817e000c00f809f02321f4c4a587b904b6008c00880bd009a015c0d0806d15ce016404982c528be137413985790b0637a446689df14d2041401b8055002e129c3bb807e8047032400fc003004600945668017094e1fb4117802b1546007c5728a3315b20e0c1b88ac3001201fa00fc003004600945669187155a19d40158aa3002e129c3f6861102c6007c573802f0eb6010456c85610c4a2b6cb8181288083000c33a802b15461844253823b07ba2b6c24381ab119e20ecc4b87a1106500be00184a7291e47bc066816715b20dc4900807e804b0df400b4023802e1fb400180bf15c62adc348801700562a8c253846906e21b5c56a8adb09460764011816309e20092011c02f022a4a3200bc00300462b7405f82390f8a0abc08f8493013e0b3400b84f903b25bc402c84530051008e011804080cb08e408f802100c9008e010811f0472008c032c22f03a20a1c28085f504d600a404b80508047000c56d80211546008c05f8003023e00740038aad04721ee433a8ab7091e008455188f915b212ec3ba8ae30d22094c4d392c11096212457281611012201c037812b00ca02bc0ea85490a7616e406f8014810302fc001813102c606e403a4079815e01d2037c40f07de178a034c2e708310026251800880973754025406580d20192033c021046901960b1812c80bf028c0e7405b80560902029c0210ad1013e00180210985012e04f8558808b06641f587b315123f2a020c00315b900fe7e5828b0c3100e66bf8e8519a1003e001800e806f000c571402f805618e2011c00315b6069c55b401b8a923ab2007c28d0159003600680110006003c551838706fe0dcc5ab8b2b2ab22ce2007c00f0006006c0068fff03ce02cc017802305e6079c05982c308324f8c038947721064104816908f0e223d72017c1e7001e000c00d800d005e010452c8418805f00dc7ff400f800600347ff800f005e079c05982ff006d00be001800d002202cc17f80b5005e05b404380b305fe02d40ca8080805f034c04f8119026e00ba007c00d009a003c00180b305fe0104be6890d016a00be0ca80f4801f0034001804d01660bfc01782fd00822964be6800f003602d4827905f20da41047ca902d2fe2098c1bf821e806f413c0f58fce8037000c00d402380ae0be4059401b801a008c0068a67003615c404f811902de029c095401b801a27240228fff005605b4533808300f2006c05880d327de495c272812b015600dc0d484cd02b1006e0068045005602b403780b305864cc47ff801b1c9200a629d810102da00ac531839d0cbd006e0b6802b1c92298c31c85cb208200a402d9092801b003400e9082801b00340158039010618d40698739003500e601c9083030e11fa01cc00d0c223bac2898258803700fc7248038801b3ffc00d8065009600347488f2d22ba14348a1804f22d2017429d85490a964cec00a8f7121ce0b5c138885d10c6495427f827d012242f47d7949b05b26162027cf2d0a1a450c7488052801b006c006804f029e1454285914a809f013c0298064809f373428a8e9a801b012c00d806500063ffc02f85d101b605bc3058609266e1614a4d882f08e6005400691ab00164cec934804f053a3cd2027c51521863dcc87686f1065a2412006c05f0ba20194006804e80bf3d0c28a9172809f013c28a8f411df23b3c1698280809f45c48618f731fd60cb4140400d8ffa003499d804f0a2a43b402d9170809f3d0402f8f008097006c03280031ffe079c09385bd009e012c2c7851d03e204ac79a814f1b9a3d040b7841f00a659143748ef91e86182400a82670e261e4c0cd875d073e1b1a025c06500063a44796916722ba143404791432c8a00543bf91650aae15c49f590e70096172c02d91688037000c03384ed028a0374093804f2f4a006c095858f01a90376033800301ba03b406d80d581aa08f48b440dd80ce000c7ff85cf01da036e4fe80d9804203f2033c003030e03b411e80670255035e05f86dc81ab175c2e69016810300ac04080b2819f011490f40c18562009205dc7ed1799020608b808111e902de05d80b70a1214346e040bb9d1e370c2858e82816f3a0428a8dbe8157009400189fd00b202dc41780ab019e034a05bc025039502ae2c7906f20f21e24838402580b200ac31c85b301561fa400189fd016e20a40a681a901760bd401240bb8f123fda05bc02b0fd2000c4fe816d105205340d480b7002a152438193b70ed6035cb4d824a816f272417a8ff8815700ac31c8059000605b408a8e4914c615c202cc05900a202342ef81150056000c1e4841905ea20a40a881a90299018e001862480b3016402885df002e000c312816d093a098408a800305522bb41fd81c080b301442ef811502da00ac001806301ea093c0ca80593071018e028808d0bbe00ac00180ab03be018c0a840aba6a201662ef800300b20f22028c5df02da00ac31c800300a208b40e981b10b5214fc2b840518bbe005c08a80b5086210ac01581010c72000c11c817500a202dc2e381fb273a) (q (ReplayFast.packedGroup 6 0x14346823900521ee43ba801d007e163c207954500a2133c11388a72432232c2ec4005800600940eb8ce48007001400487e901760064001814d000e0214005803500661dd406b81b28017002400284750175001e04f8003001200042e587e900160712001c0090fd200042e58003007a016c04f8006800700640f38002800f002400280bb000e0122001c0010b960ba400487e9003a01640018040800f018c00080090fd20a8c0818cf10e5a129411785cb000e1f243cd846108c600640048005017602143c6802e800f002404a802303590016003802d00121fa41048013009e4d441428cf1000a500c0399743001a07341ff800f02f60934079932b2ddd003e0398005002600e405c400d800e01cc00487e902064d44104804f0002172c0f097f70575001e000803b000e172c00487e9001700740604001811a003c004878d003600940118001001a005423c80090fd2001c11c8029251a1efc5e18d6518f233fc1ed800b0021003600487e90131000600d802500460034004878d07b2000400a8bfd000e019400b401580121fa423c9417180a5c7c0044011a3e20212006c02100121fa40698b2b16722c742df810e8003009400d80090fd2000467295591a4900060d383d900121e1c011801b0f1a00843f48031004e1a44423884b10921fe440488372a9e159c00380850a36190404f803f0002386c00a801102c6010c00685491dc5005601f81690a3a07f2000c0090f1a0004011802500361fa45d68ba1172212544f88479062638b2007c009001e005405d4019860e002200ac019006d003e046801f00121e3400487e900960074007802b013a00542a48025078633443b487670239003e6bf80090fd2012c946827b1052003c0a68691033e269c022400f80121fa400e810319e21efc3968047004a3344539801500d6003a023c0090fd233c4117809f121a011c2fd8501123a14f429d806080970024042801f0ebe11d40178d7e809300243f68d7f1af219cc6684047a3a233c201dc0090fd208da017c02f2a1600ea001c003019d011600181928087000c057400b82f2002a020c077001500fe045800a80770e3c005403980064e7a01bc4ab001500d64d5800a806753cc0054031ad1e002a017ca11001500a605f84ba804f042c005402586fe002a011c3850015006e1b9800a8023353464d89f11a510026008801f003630ac01080091619006e00f802300220024012801b1afe00845b24025979a008457d401b8016000c348810b0022002400d801f004600945ab80271af200ac01a81a104a2211c42587f9233a20245539183019a00a47c487a91b06011c4fe94e70ba900a605f80030eb6027c015812f026647542518233018e076401487e70eea531426c804b09a227f2014c0bf0006027c01581190fa6072428089fd081e032a012c0030022002401080d30052047c0ca4023803e002c0298007002200245ab4011804a000c005802f00224634b07812b092e004c011858f17be35240448e61192e590c6724011805e07440098021045e00cc0088021033200c40b5811f1f9d00ce05f800b000604c404580811dd604ac08a858f1dbd00c63d9802103322ee469b81130cea00fa017c1d10042034c033960f00c900960058025003e00bc0628b56805f007c252800b017e022c0f38d7f179a08bc13081a1005e583c04082b5048e0572017c003004627f2012c00b003e006c0098d79230e4dba004c00b004a00248c384ab000e002601281e7003e0024013800b00520dfc5d04029801602fc001809f1cc233945fe810b023e08e425d82cd1c923e5439683d7161e03ec01481be804f002c5e68e6119a10026005801f03ae060461583731a16174c05f8003003e2f34251802503ce07640af8e9f00d2002469e8045131606e441c967713f90096005801f003635e400381d70491008e2c7825d081e41b408a90608037006c0038019001600e400fc3870015006e005801b01a214a40a181848037002c294875f002e075c700401780061dc407f83231ead004608f94188017002c02e400d800601e2005c003002e05cc05f80030016006c0088017094e003481d801f09fa01c4a8480332eb61f9c056939d07ba010c02f97830135007e017801f0142006a006c01b030e009a005c01b002e1fb400680110fb249a4005802309d2057c9c8402380361cbc00f818701490036006850100f649a4125401b817e000c008801f0046006c3a381d90c36115422684571c2e2a0c01881350d860092018d49b2ebe1524462401b8022006c00b87ed00d1008e00b87ed004601a4017c0110037526c00d4023817e1d1c0ec82fb089a115c0124011817e008c3a381d9089a115c00882fb004b0cdc2a88dc8802302fc01181d908b2115c2268011022e3a4c02480fb0e8e37a400f85332e2a009406193ff005e17140d78942805f02fc001803b015100960018ae7003e005c25383dd03be0fb2011c0bf0022007c04f8023004a0464013805909ba152429d854b09961f9c01785910b024b8422e826e805f000c9ef8016804f02fc9d084f127d6128c001801f01ee2b8c3bb8ad4804b000c00f801100462b9c05f8023004a4e8402c853b0b7213d403684ee804b02fc04f80270bbe02dc0124027817e027c278807d08b200962d59496804702fc001821502ca3844057926900ea) (ReplayFast.packedGroup 0 0x10b96000c06c80090fd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h80 h88 h100 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7307,(R u1 Z3 1)⟩,⟨(R Z590 u16 16),(R (R Z4358 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1407,Z5229,Z1407,Z1407⟩,⟨Z2234,Z6154,Z2234,Z2234⟩⟩,⟨⟨Z141,Z3594,(R (R Z7477 u16 16) u80 80),Z141⟩,⟨Z908,(R (R Z4662 u60 60) u124 124),Z908,Z908⟩,⟨(R u93 Z1534 93),Z5368,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6574,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z298,Z3823,Z7698,Z298⟩,⟨(R Z1036 u88 88),Z4923,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5532 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),Z6817,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z496,Z4138,Z496,Z496⟩,⟨(R u24 Z1218 24),Z5075,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2115 109),Z5733,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7069 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,(R (R Z7401 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z616 u80 80),Z4435,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1430,(R Z5258 u100 100),Z1430,Z1430⟩,⟨Z2255,Z6270,Z2255,Z2255⟩⟩,⟨⟨Z175,Z3645,Z7498,Z175⟩,⟨Z958,Z4746,Z958,Z958⟩,⟨(R u93 Z1593 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u40 40),Z6690,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z329,Z3876,Z7749,Z329⟩,⟨(R u24 Z1096 24),Z4953,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1905 109),(R Z5560 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z512,Z4203,Z512,Z512⟩,⟨Z1311,(R (R Z5099 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2159,(R Z5823 u103 103),Z2159,Z2159⟩,⟨Z2946,Z7102,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R (R Z7422 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z718 u80 80),Z4519,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1464 u124 124),Z5298,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,Z7554,(R u65 Z226 65)⟩,⟨Z988,Z4792,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5438,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z6745,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4007,Z7780,(R u24 Z365 24)⟩,⟨(R Z1147 u88 88),(R Z4983 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1956,Z1956⟩,⟨(R (R Z2676 u120 120) u124 124),Z6882,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z543,Z4254,Z543,Z543⟩,⟨Z1345,Z5133,Z1345,Z1345⟩,⟨Z2184,Z6002,Z2184,Z2184⟩,⟨(R u127 Z3038 127),(R (R Z7192 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R (R Z7454 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z773 u80 80),Z4595,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5337 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2329,Z6438,Z2329,Z2329⟩⟩,⟨⟨Z282,Z3739,Z7612,Z282⟩,⟨Z1004,(R (R Z4873 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1758,(R Z5481 u103 103),Z1758,Z1758⟩,⟨(R u113 Z2518 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z459,Z4078,Z7824,Z459⟩,⟨Z1200,(R Z5030 u103 103),Z1200,Z1200⟩,⟨(R Z1998 u40 40),(R (R Z5677 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6950,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z562,Z4320,Z562,Z562⟩,⟨Z1370,Z5173,Z1370,Z1370⟩,⟨Z2214,Z6082,Z2214,Z2214⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7245,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7346,(R u1 Z18 1)⟩,⟨Z595,Z4374,Z595,Z595⟩,⟨Z1411,Z5236,Z1411,Z1411⟩,⟨Z2238,(R (R Z6174 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z158,Z3615,(R (R Z7481 u16 16) u80 80),Z158⟩,⟨Z923,(R (R Z4683 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1555 29),(R Z5377 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),Z6590,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z308,Z3843,Z7704,Z308⟩,⟨(R Z1040 u88 88),(R Z4929 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6838,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z4162,Z500,Z500⟩,⟨(R u24 Z1222 24),(R Z5080 u103 103),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u109 Z2128 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2851 56),(R (R Z7075 u16 16) u80 80),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨Z35,Z3410,(R (R Z7406 u16 16) u80 80),Z35⟩,⟨(R u45 (R u29 Z634 29) 45),Z4447,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5263,Z1442,Z1442⟩,⟨(R Z2266 u60 60),(R (R Z6294 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z184,Z3653,Z7521,Z184⟩,⟨Z967,Z4756,Z967,Z967⟩,⟨(R u24 Z1624 24),(R Z5421 u100 100),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6716 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z340,Z3881,Z7754,Z340⟩,⟨(R u24 Z1108 24),Z4961,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1924,(R (R Z5569 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z6865,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z519,(R Z4215 u100 100),Z519,Z519⟩,⟨Z1322,Z5109,Z1322,Z1322⟩,⟨Z2166,(R (R Z5844 u60 60) u124 124),Z2166,Z2166⟩,⟨(R Z2970 u60 60),Z7138,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R (R Z7438 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z722,Z4531,Z722,Z722⟩,⟨(R u29 Z1475 29),Z5314,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6346 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u65 Z239 65),Z3715,Z7563,(R u65 Z239 65)⟩,⟨Z992,(R Z4803 u100 100),Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5451 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6755,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4032,Z7784,(R u104 Z392 104)⟩,⟨(R u24 Z1155 24),Z4991,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1962 104),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6925,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z547,(R Z4274 u100 100),Z547,Z547⟩,⟨Z1350,Z5141,Z1350,Z1350⟩,⟨Z2188,Z6018,Z2188,Z2188⟩,⟨(R Z3049 u124 124),(R (R Z7197 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R (R Z7458 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4611 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5345,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2333 45),Z6510,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z286,Z3759,Z7618,Z286⟩,⟨(R u24 Z1008 24),(R (R Z4895 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1762 u100 100),Z5494,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,(R Z4091 u103 103),Z7832,Z472⟩,⟨(R u24 Z1206 24),(R (R Z5039 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2002 u40 40),Z5693,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2779,Z6965,Z2779,Z2779⟩⟩,⟨⟨Z567,Z4327,Z567,Z567⟩,⟨Z1381,Z5193,Z1381,Z1381⟩,⟨Z2219,Z6098,Z2219,Z2219⟩,⟨Z3264,Z7278,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7378,(R u65 Z22 65)⟩,⟨Z605,(R Z4392 u103 103),Z605,Z605⟩,⟨Z1415,Z5242,Z1415,Z1415⟩,⟨Z2242,Z6198,Z2242,Z2242⟩⟩,⟨⟨Z162,Z3632,(R (R Z7486 u16 16) u80 80),Z162⟩,⟨Z930,Z4733,Z930,Z930⟩,⟨(R u29 Z1567 29),(R Z5390 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),Z6650,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z315,Z3856,Z7726,Z315⟩,⟨Z1065,Z4939,Z1065,Z1065⟩,⟨Z1833,(R Z5545 u100 100),Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6843,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z504,(R (R Z4178 u60 60) u124 124),Z504,Z504⟩,⟨(R u93 Z1281 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2144,Z2144⟩,⟨(R u56 (R Z2861 u40 40) 56),(R (R Z7079 u16 16) u80 80),(R u56 (R Z2861 u40 40) 56),(R u56 (R Z2861 u40 40) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,(R (R Z7413 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4459 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,(R Z5277 u103 103),Z1450,Z1450⟩,⟨Z2281,(R (R Z6310 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R Z191 u100 100),Z3674,Z7533,(R Z191 u100 100)⟩,⟨Z972,Z4769,Z972,Z972⟩,⟨(R (R Z1653 u80 80) u88 88),Z5425,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u104 Z2472 104),Z6730,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R Z349 u103 103),Z3986,Z7760,(R Z349 u103 103)⟩,⟨Z1127,Z4968,Z1127,Z1127⟩,⟨Z1943,(R Z5590 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z6870,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z528,(R Z4224 u103 103),Z528,Z528⟩,⟨Z1329,Z5116,Z1329,Z1329⟩,⟨Z2175,Z5962,Z2175,Z2175⟩,⟨(R (R Z2994 u124 124) u126 126),Z7164,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R (R Z7444 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z746 u16 16),(R (R Z4543 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z5320,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z262,Z3721,Z7588,Z262⟩,⟨(R u24 Z996 24),Z4815,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1723,(R (R Z5461 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z429,Z4050,Z7790,Z429⟩,⟨Z1186,(R Z5004 u103 103),Z1186,Z1186⟩,⟨(R u104 Z1966 104),(R (R Z5640 u60 60) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2714 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z554,(R (R Z4301 u60 60) u124 124),Z554,Z554⟩,⟨Z1356,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1356,Z1356⟩,⟨Z2199,Z6034,Z2199,Z2199⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7205,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R (R Z7469 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5352,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6534,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z290,Z3763,Z7624,Z290⟩,⟨Z1019,Z4908,Z1019,Z1019⟩,⟨Z1774,Z5514,Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6799,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z4104,Z7841,Z478⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5057,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R (R Z5714 u60 60) u100 100) u124 124),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7021,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z574,(R Z4337 u103 103),Z574,Z574⟩,⟨Z1390,(R Z5200 u103 103),Z1390,Z1390⟩,⟨Z2223,Z6114,Z2223,Z2223⟩,⟨(R u56 Z3284 56),(R (R Z7297 u16 16) u80 80),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3366,Z7383,(R u65 Z26 65)⟩,⟨(R Z612 u80 80),Z4422,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1421,Z5249,Z1421,Z1421⟩,⟨Z2247,(R (R Z6234 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z166,Z3639,Z7491,Z166⟩,⟨Z934,Z4738,Z934,Z934⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5398,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6666,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z320,Z3868,Z7737,Z320⟩,⟨(R u93 Z1082 93),Z4946,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1844 u40 40),Z5553,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2586 49),Z6849,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z508,Z4191,Z508,Z508⟩,⟨(R u93 Z1293 93),Z5091,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,(R (R Z5799 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z7091,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R (R Z7418 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z695 u16 16),Z4494,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1460,(R (R Z5282 u60 60) u124 124),Z1460,Z1460⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z6322 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,Z7547,(R u1 Z195 1)⟩,⟨Z983,Z4784,Z983,Z983⟩,⟨(R (R Z1657 u80 80) u88 88),Z5434,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6735,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z353,Z3999,Z7776,Z353⟩,⟨(R Z1143 u88 88),(R (R Z4976 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,Z5601,Z1949,Z1949⟩,⟨Z2628,Z6875,Z2628,Z2628⟩⟩,⟨⟨Z536,Z4235,Z536,Z536⟩,⟨Z1336,(R (R Z5124 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2179,Z5978,Z2179,Z2179⟩,⟨Z2999,(R (R Z7173 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R (R Z7449 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z767,(R (R (R Z4578 u60 60) u100 100) u124 124),Z767,Z767⟩,⟨(R u93 Z1491 93),Z5329,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6414,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z275,Z3733,Z7599,Z275⟩,⟨(R u24 Z1000 24),(R (R Z4835 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1736,Z5474,Z1736,Z1736⟩,⟨(R u113 Z2514 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4066,Z7818,(R u65 Z446 65)⟩,⟨(R Z1196 u88 88),(R Z5014 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R (R Z5660 u60 60) u124 124),Z1975,Z1975⟩,⟨(R Z2731 u125 125),(R (R Z6943 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z558,Z4316,Z558,Z558⟩,⟨Z1360,(R Z5165 u103 103),Z1360,Z1360⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨(R u127 Z3246 127),Z7238,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R (R Z7473 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z894,(R (R (R Z4639 u60 60) u103 103) u124 124),Z894,Z894⟩,⟨(R u93 Z1528 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6554,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z294,Z3793,Z7691,Z294⟩,⟨Z1029,Z4916,Z1029,Z1029⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5522 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2549 113),Z6805,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z489,Z4128,Z7850,Z489⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5068,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2083,(R (R Z5722 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u127 Z2828 127),(R (R Z7038 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z581,Z4350,Z581,Z581⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨Z2230,Z6134,Z2230,Z2230⟩,⟨Z3318,(R (R Z7302 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7314,(R u1 Z8 1)⟩,⟨(R Z591 u16 16),(R (R Z4359 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨Z2235,Z6162,Z2235,Z2235⟩⟩,⟨⟨Z150,Z3595,(R (R Z7478 u16 16) u80 80),Z150⟩,⟨Z920,(R (R Z4663 u60 60) u124 124),Z920,Z920⟩,⟨(R Z1552 u126 126),(R (R Z5370 u60 60) u124 124),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2381 u126 126),Z6578,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z299,Z3827,Z7699,Z299⟩,⟨(R Z1037 u88 88),Z4924,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1820,(R Z5534 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6829,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z497,Z4147,Z497,Z497⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5077,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2116 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2845 56),(R (R Z7071 u16 16) u80 80),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R (R Z7402 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z617 u80 80),(R Z4439 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1437 u60 60),Z5259,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2257,Z6278,Z2257,Z2257⟩⟩,⟨⟨Z178,Z3649,Z7500,Z178⟩,⟨Z959,(R (R Z4748 u60 60) u124 124),Z959,Z959⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5418,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6694,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z331,Z3877,Z7750,Z331⟩,⟨(R u24 Z1099 24),Z4955,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1906 109),(R Z5561 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z6855,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z513,Z4206,Z513,Z513⟩,⟨Z1315,Z5104,Z1315,Z1315⟩,⟨Z2161,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2161,Z2161⟩,⟨(R u62 Z2952 62),Z7104,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R (R Z7434 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z719 u80 80),(R Z4521 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5300 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2302 45),(R (R Z6337 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,Z7556,(R u65 Z227 65)⟩,⟨Z989,(R (R Z4796 u60 60) u124 124),Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z380,(R Z4010 u100 100),Z7781,Z380⟩,⟨Z1148,Z4985,Z1148,Z1148⟩,⟨Z1957,(R (R Z5622 u60 60) u124 124),Z1957,Z1957⟩,⟨(R (R Z2677 u100 100) u120 120),Z6883,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z544,Z4256,Z544,Z544⟩,⟨Z1347,(R (R Z5135 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2185,Z6006,Z2185,Z2185⟩,⟨(R u127 Z3042 127),(R (R Z7193 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R (R Z7455 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z774 u80 80),Z4602,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1500,Z5340,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6442,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z283,Z3741,Z7613,Z283⟩,⟨Z1005,(R (R (R Z4880 u60 60) u103 103) u124 124),Z1005,Z1005⟩,⟨(R Z1759 u100 100),(R Z5482 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2519 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z460,(R Z4084 u100 100),Z7826,Z460⟩,⟨(R u24 Z1203 24),(R Z5031 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1999 u40 40),(R Z5682 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u56 Z2750 56),Z6953,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z563,Z4321,Z563,Z563⟩,⟨Z1374,(R (R Z5175 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2215,Z6086,Z2215,Z2215⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7258,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7351,(R u65 Z19 65)⟩,⟨Z599,Z4378,Z599,Z599⟩,⟨Z1412,Z5238,Z1412,Z1412⟩,⟨Z2239,Z6178,Z2239,Z2239⟩⟩,⟨⟨Z159,Z3618,(R (R Z7482 u16 16) u80 80),Z159⟩,⟨Z924,(R (R Z4698 u60 60) u124 124),Z924,Z924⟩,⟨(R u29 Z1556 29),(R (R (R Z5379 u60 60) u100 100) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z6594,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z309,Z3847,Z7713,Z309⟩,⟨(R Z1041 u88 88),Z4932,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1827,(R (R Z5539 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z501,Z4163,Z501,Z501⟩,⟨Z1254,Z5081,Z1254,Z1254⟩,⟨Z2133,(R (R (R Z5758 u60 60) u100 100) u124 124),Z2133,Z2133⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7076 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,(R (R Z7409 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4451,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1444,(R (R Z5265 u60 60) u124 124),Z1444,Z1444⟩,⟨Z2269,(R (R Z6298 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z188,Z3656,Z7524,Z188⟩,⟨Z968,Z4761,Z968,Z968⟩,⟨(R Z1629 u16 16),Z5422,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2461 u16 16) u40 40),Z6718,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z343,Z3954,Z7756,Z343⟩,⟨(R u24 Z1111 24),(R (R Z4963 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1931,(R (R Z5574 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z6866,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z522,Z4219,Z522,Z522⟩,⟨Z1323,Z5110,Z1323,Z1323⟩,⟨Z2170,(R (R Z5854 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2982,Z7153,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R (R Z7439 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z724,Z4534,Z724,Z724⟩,⟨(R (R u29 Z1483 29) u61 61),Z5316,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z244,Z3716,Z7578,Z244⟩,⟨Z993,Z4804,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5455,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6759,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4038 u60 60) u124 124),Z7786,(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1158 24),(R Z4994 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1963 104),Z5633,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2681,(R (R Z6932 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z548,(R Z4276 u100 100),Z548,Z548⟩,⟨Z1353,Z5143,Z1353,Z1353⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨(R u62 Z3169 62),(R (R Z7199 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R (R Z7459 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4612 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5346,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6518,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z287,Z3760,Z7620,Z287⟩,⟨Z1009,Z4904,Z1009,Z1009⟩,⟨Z1763,(R (R Z5496 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z475,Z4094,Z7833,Z475⟩,⟨(R u24 Z1207 24),Z5042,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2003,(R (R Z5695 u60 60) u124 124),Z2003,Z2003⟩,⟨(R (R Z2781 u120 120) u126 126),Z6989,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z568,(R Z4332 u100 100),Z568,Z568⟩,⟨Z1383,Z5194,Z1383,Z1383⟩,⟨Z2220,Z6102,Z2220,Z2220⟩,⟨(R u62 (R u56 Z3278 56) 62),Z7282,(R u62 (R u56 Z3278 56) 62),(R u62 (R u56 Z3278 56) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z7379,(R u65 Z23 65)⟩,⟨Z606,Z4402,Z606,Z606⟩,⟨Z1416,(R (R Z5244 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2243,Z6210,Z2243,Z2243⟩⟩,⟨⟨Z163,Z3633,(R (R Z7487 u16 16) u80 80),Z163⟩,⟨Z931,Z4734,Z931,Z931⟩,⟨(R u93 Z1580 93),(R Z5391 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z6654,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z316,Z3857,Z7734,Z316⟩,⟨(R u93 Z1070 93),Z4940,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z5546 u100 100),Z1834,Z1834⟩,⟨(R u49 Z2577 49),Z6844,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z505,(R (R Z4179 u60 60) u124 124),Z505,Z505⟩,⟨(R u93 Z1286 93),Z5088,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2145,Z2145⟩,⟨(R u49 Z2895 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3428,(R (R Z7414 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4470,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z5278,Z1451,Z1451⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6313 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩⟩,⟨⟨(R Z192 u100 100),Z3675,Z7534,(R Z192 u100 100)⟩,⟨Z979,Z4772,Z979,Z979⟩,⟨(R Z1654 u88 88),Z5426,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2473,Z6731,Z2473,Z2473⟩⟩,⟨⟨(R Z350 u103 103),Z3989,Z7762,(R Z350 u103 103)⟩,⟨Z1139,(R Z4971 u103 103),Z1139,Z1139⟩,⟨(R Z1945 u40 40),Z5591,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2615 113),Z6871,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z529,Z4227,Z529,Z529⟩,⟨Z1330,(R Z5117 u100 100),Z1330,Z1330⟩,⟨Z2176,Z5966,Z2176,Z2176⟩,⟨(R (R Z2995 u124 124) u126 126),Z7166,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3491,(R (R Z7446 u16 16) u80 80),Z87⟩,⟨(R Z747 u16 16),(R (R Z4544 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),Z5321,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z263,Z3725,Z7594,Z263⟩,⟨Z997,(R Z4816 u100 100),Z997,Z997⟩,⟨Z1729,(R (R Z5465 u100 100) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z6774,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4051,Z7793,(R u65 Z434 65)⟩,⟨Z1190,Z5005,Z1190,Z1190⟩,⟨Z1967,(R (R Z5644 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z555,(R (R Z4302 u60 60) u124 124),Z555,Z555⟩,⟨Z1357,(R Z5157 u103 103),Z1357,Z1357⟩,⟨Z2204,Z6038,Z2204,Z2204⟩,⟨(R u127 Z3242 127),Z7208,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R (R Z7470 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4631 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5354,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2338 45),Z6542,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z291,Z3764,Z7626,Z291⟩,⟨Z1023,Z4910,Z1023,Z1023⟩,⟨Z1788,Z5516,Z1788,Z1788⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z483,(R (R Z4110 u60 60) u124 124),Z7842,Z483⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5060,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5717 u103 103),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7026,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z575,(R Z4340 u103 103),Z575,Z575⟩,⟨Z1391,Z5203,Z1391,Z1391⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨(R u127 Z3300 127),(R (R Z7298 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,Z7391,(R u65 Z27 65)⟩,⟨(R Z613 u80 80),Z4426,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,Z5251,Z1424,Z1424⟩,⟨Z2249,Z6238,Z2249,Z2249⟩⟩,⟨⟨Z167,Z3641,Z7494,Z167⟩,⟨Z936,Z4740,Z936,Z936⟩,⟨(R u93 Z1590 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6670,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z321,Z3873,Z7738,Z321⟩,⟨(R u93 Z1083 93),Z4947,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z509,Z4194,Z509,Z509⟩,⟨(R u93 Z1299 93),(R Z5094 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R (R Z5804 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z7094,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R (R Z7419 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z696,(R (R Z4502 u60 60) u124 124),Z696,Z696⟩,⟨(R Z1461 u124 124),(R Z5286 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6326 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,Z7549,(R u1 Z200 1)⟩,⟨Z984,Z4785,Z984,Z984⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5435 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6741,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z354,Z4001,Z7777,Z354⟩,⟨(R Z1144 u88 88),Z4979,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1951 104),Z5603,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u56 Z2647 56),Z6877,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z539,(R (R Z4242 u60 60) u124 124),Z539,Z539⟩,⟨Z1337,(R Z5128 u100 100),Z1337,Z1337⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨(R (R Z3021 u60 60) u63 63),Z7183,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R (R Z7450 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z768,(R (R (R Z4579 u60 60) u100 100) u124 124),Z768,Z768⟩,⟨(R u93 Z1493 93),(R Z5330 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6426,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z276,Z3735,Z7600,Z276⟩,⟨(R u24 Z1001 24),(R (R Z4846 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1737,Z5475,Z1737,Z1737⟩,⟨(R u113 Z2515 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4070,Z7820,(R u65 Z447 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5018 u60 60) u100 100) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1990,(R Z5666 u100 100),Z1990,Z1990⟩,⟨Z2734,(R (R Z6944 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z559,Z4317,Z559,Z559⟩,⟨Z1362,(R Z5166 u103 103),Z1362,Z1362⟩,⟨Z2211,Z6062,Z2211,Z2211⟩,⟨(R u127 Z3254 127),Z7239,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R (R Z7474 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z904,(R (R (R Z4640 u60 60) u103 103) u124 124),Z904,Z904⟩,⟨(R u93 Z1529 93),Z5364,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6558,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z295,Z3794,Z7692,Z295⟩,⟨Z1030,(R (R Z4918 u60 60) u124 124),Z1030,Z1030⟩,⟨(R (R Z1813 u100 100) u103 103),Z5523,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z491,Z4132,Z491,Z491⟩,⟨(R u24 Z1215 24),(R (R Z5070 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2084 45),(R Z5725 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2831 127),(R (R Z7053 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z585,Z4351,Z585,Z585⟩,⟨Z1396,Z5213,Z1396,Z1396⟩,⟨Z2231,Z6142,Z2231,Z2231⟩,⟨Z3319,(R (R Z7303 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3331,Z7322,(R u1 Z11 1)⟩,⟨Z593,(R (R Z4360 u60 60) u124 124),Z593,Z593⟩,⟨Z1409,(R (R Z5232 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2236,Z6170,Z2236,Z2236⟩⟩,⟨⟨Z154,Z3613,(R (R Z7479 u16 16) u80 80),Z154⟩,⟨Z921,(R (R Z4664 u60 60) u124 124),Z921,Z921⟩,⟨Z1553,(R Z5375 u100 100),Z1553,Z1553⟩,⟨Z2382,Z6582,Z2382,Z2382⟩⟩,⟨⟨Z300,Z3829,Z7700,Z300⟩,⟨(R Z1038 u88 88),Z4925,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1821,Z5535,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6830,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z498,(R Z4151 u100 100),Z498,Z498⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5078 u100 100),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u109 Z2121 109),Z5738,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7072 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R (R Z7404 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z618,Z4442,Z618,Z618⟩,⟨Z1440,(R Z5260 u103 103),Z1440,Z1440⟩,⟨Z2260,Z6282,Z2260,Z2260⟩⟩,⟨⟨Z179,Z3651,Z7516,Z179⟩,⟨Z960,Z4753,Z960,Z960⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5419,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2458 u16 16),Z6702,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z332,Z3878,Z7751,Z332⟩,⟨(R u24 Z1106 24),(R Z4958 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z1917 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z515,Z4207,Z515,Z515⟩,⟨Z1317,Z5106,Z1317,Z1317⟩,⟨Z2164,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2164,Z2164⟩,⟨Z2956,Z7106,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R (R Z7435 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z720 u80 80),(R Z4523 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,Z7558,(R u65 Z232 65)⟩,⟨(R u24 Z990 24),Z4799,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),Z6750,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4012 u100 100),Z7782,(R u104 Z383 104)⟩,⟨(R u24 Z1149 24),Z4986,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1960,(R Z5626 u103 103),Z1960,Z1960⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6886 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z545,Z4258,Z545,Z545⟩,⟨Z1348,Z5139,Z1348,Z1348⟩,⟨Z2186,Z6010,Z2186,Z2186⟩,⟨(R u127 Z3043 127),(R (R Z7195 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R (R Z7456 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z776,Z4603,Z776,Z776⟩,⟨(R u29 Z1501 29),Z5341,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6446,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z284,Z3756,Z7614,Z284⟩,⟨(R u24 Z1006 24),(R (R Z4886 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1760 u100 100),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2521 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z465,Z4087,Z7829,Z465⟩,⟨(R u24 Z1204 24),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2000 u40 40),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u62 Z2754 62),Z6958,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z564,Z4322,Z564,Z564⟩,⟨Z1377,(R (R Z5180 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2217,Z6090,Z2217,Z2217⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7273,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7365,(R u65 Z20 65)⟩,⟨Z600,(R Z4384 u100 100),Z600,Z600⟩,⟨Z1413,(R Z5239 u103 103),Z1413,Z1413⟩,⟨Z2240,Z6182,Z2240,Z2240⟩⟩,⟨⟨Z160,Z3619,(R (R Z7484 u16 16) u80 80),Z160⟩,⟨Z926,(R (R Z4699 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1564 29),Z5385,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z6598,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z310,Z3854,Z7716,Z310⟩,⟨Z1042,(R (R Z4934 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1828,(R Z5542 u100 100),Z1828,Z1828⟩,⟨Z2574,Z6841,Z2574,Z2574⟩⟩,⟨⟨Z502,Z4164,Z502,Z502⟩,⟨(R u29 Z1255 29),Z5082,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),Z2136,Z2136⟩,⟨(R u56 (R u24 Z2855 24) 56),(R (R Z7077 u16 16) u80 80),(R u56 (R u24 Z2855 24) 56),(R u56 (R u24 Z2855 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R (R Z7410 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4452,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,(R Z5271 u100 100),Z1445,Z1445⟩,⟨Z2272,(R (R Z6306 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R Z189 u100 100),Z3671,Z7527,(R Z189 u100 100)⟩,⟨Z969,(R (R Z4765 u60 60) u124 124),Z969,Z969⟩,⟨Z1639,(R Z5423 u103 103),Z1639,Z1639⟩,⟨(R u104 Z2466 104),Z6725,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z347,Z3974,Z7758,Z347⟩,⟨Z1114,Z4966,Z1114,Z1114⟩,⟨Z1934,(R (R Z5578 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2612 113),Z6868,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z524,(R Z4222 u103 103),Z524,Z524⟩,⟨Z1327,(R (R Z5112 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨Z2992,Z7154,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R (R Z7442 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z741,(R (R Z4541 u60 60) u124 124),Z741,Z741⟩,⟨(R u93 Z1484 93),(R Z5317 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z247,Z3718,Z7582,Z247⟩,⟨(R u24 Z994 24),(R (R Z4810 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5457,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6760,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z406,(R (R Z4039 u60 60) u124 124),Z7787,Z406⟩,⟨Z1160,Z4997,Z1160,Z1160⟩,⟨(R u104 Z1964 104),(R (R Z5635 u60 60) u124 124),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2708 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z550,Z4294,Z550,Z550⟩,⟨Z1354,(R (R Z5145 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2197,Z6026,Z2197,Z2197⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7200 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,(R (R Z7460 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4623 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),Z5347,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6526,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z288,Z3761,Z7622,Z288⟩,⟨Z1017,Z4906,Z1017,Z1017⟩,⟨Z1765,(R (R Z5500 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6793,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z476,Z4095,Z7834,Z476⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5044 u60 60) u124 124),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u104 Z2071 104),(R (R Z5699 u60 60) u124 124),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7004,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z569,Z4334,Z569,Z569⟩,⟨Z1388,Z5197,Z1388,Z1388⟩,⟨Z2221,Z6106,Z2221,Z2221⟩,⟨(R u62 (R u56 Z3279 56) 62),(R (R Z7293 u16 16) u80 80),(R u62 (R u56 Z3279 56) 62),(R u62 (R u56 Z3279 56) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7380,(R u65 Z24 65)⟩,⟨Z607,(R (R Z4409 u60 60) u124 124),Z607,Z607⟩,⟨Z1418,Z5247,Z1418,Z1418⟩,⟨Z2244,Z6214,Z2244,Z2244⟩⟩,⟨⟨Z164,Z3635,(R (R Z7488 u16 16) u80 80),Z164⟩,⟨Z932,Z4736,Z932,Z932⟩,⟨(R u93 Z1581 93),(R Z5392 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6658,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z317,Z3861,Z7735,Z317⟩,⟨(R u93 Z1076 93),Z4941,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z6845,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z506,(R (R Z4180 u60 60) u124 124),Z506,Z506⟩,⟨(R u93 Z1287 93),Z5089,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,(R (R (R Z5780 u60 60) u100 100) u124 124),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R (R Z7416 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z671,(R Z4481 u103 103),Z671,Z671⟩,⟨Z1453,Z5279,Z1453,Z1453⟩,⟨(R Z2290 u100 100),(R (R Z6314 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩,⟨⟨(R Z193 u100 100),Z3677,Z7536,(R Z193 u100 100)⟩,⟨Z980,Z4773,Z980,Z980⟩,⟨(R Z1655 u80 80),(R (R Z5428 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u104 Z2475 104),(R (R Z6733 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z351 u103 103),Z3990,Z7765,(R Z351 u103 103)⟩,⟨Z1140,Z4972,Z1140,Z1140⟩,⟨(R Z1946 u40 40),Z5593,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2616 113),Z6873,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z4231,Z531,Z531⟩,⟨Z1332,(R Z5119 u103 103),Z1332,Z1332⟩,⟨Z2177,(R (R Z5970 u16 16) u80 80),Z2177,Z2177⟩,⟨(R Z2996 u124 124),Z7168,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R (R Z7447 u16 16) u80 80),Z88⟩,⟨(R Z748 u16 16),(R (R Z4559 u100 100) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z5322,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z267,Z3726,Z7595,Z267⟩,⟨Z998,(R (R Z4823 u60 60) u124 124),Z998,Z998⟩,⟨Z1734,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2512 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,Z7795,(R u65 Z440 65)⟩,⟨Z1193,Z5007,Z1193,Z1193⟩,⟨Z1968,Z5654,Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z556,Z4313,Z556,Z556⟩,⟨Z1358,Z5160,Z1358,Z1358⟩,⟨Z2207,(R (R Z6042 u16 16) u80 80),Z2207,Z2207⟩,⟨(R u127 Z3244 127),Z7209,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R (R Z7471 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4632 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5357,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6546,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z292,Z3765,Z7629,Z292⟩,⟨Z1024,(R Z4911 u100 100),Z1024,Z1024⟩,⟨Z1789,(R (R Z5518 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6802,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,(R (R Z4111 u60 60) u124 124),Z7845,Z486⟩,⟨(R u24 Z1212 24),Z5062,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),Z5718,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨Z2787,Z7028,Z2787,Z2787⟩⟩,⟨⟨Z579,Z4341,Z579,Z579⟩,⟨Z1393,(R (R Z5205 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2225,Z6126,Z2225,Z2225⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7300 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3373,(R (R Z7398 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z614 u80 80),Z4427,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,Z5253,Z1425,Z1425⟩,⟨Z2251,Z6254,Z2251,Z2251⟩⟩,⟨⟨Z172,Z3642,Z7495,Z172⟩,⟨Z941,(R Z4743 u103 103),Z941,Z941⟩,⟨(R u93 Z1591 93),Z5403,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6674,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z323,Z3874,Z7740,Z323⟩,⟨Z1091,(R (R Z4949 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u45 Z1873 45),(R (R Z5556 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z510,Z4195,Z510,Z510⟩,⟨Z1304,Z5095,Z1304,Z1304⟩,⟨Z2157,(R (R Z5808 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u113 Z2939 113),Z7100,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R (R Z7420 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z714,(R (R Z4503 u60 60) u124 124),Z714,Z714⟩,⟨(R Z1462 u124 124),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6329 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨Z218,Z3684,Z7551,Z218⟩,⟨Z985,Z4787,Z985,Z985⟩,⟨Z1659,Z5436,Z1659,Z1659⟩,⟨(R u49 Z2494 49),Z6742,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4002,Z7778,(R u24 Z356 24)⟩,⟨(R Z1145 u88 88),Z4980,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1953 104),(R (R Z5605 u60 60) u124 124),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2652 u60 60),Z6878,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z541,(R (R Z4243 u60 60) u124 124),Z541,Z541⟩,⟨Z1341,(R Z5130 u103 103),Z1341,Z1341⟩,⟨Z2182,Z5990,Z2182,Z2182⟩,⟨(R Z3023 u60 60),(R (R Z7189 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R (R Z7451 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z771 u80 80),(R (R (R Z4580 u60 60) u100 100) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5332 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6430,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z277,Z3737,Z7602,Z277⟩,⟨(R u24 Z1002 24),(R (R Z4856 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1755,Z5476,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4072,Z7822,(R u65 Z452 65)⟩,⟨(R Z1198 u88 88),Z5024,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1995,(R (R (R Z5669 u60 60) u100 100) u124 124),Z1995,Z1995⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6945 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z560,Z4318,Z560,Z560⟩,⟨Z1368,(R Z5167 u103 103),Z1368,Z1368⟩,⟨Z2212,Z6066,Z2212,Z2212⟩,⟨(R u127 Z3255 127),Z7241,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R (R Z7475 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z906,Z4655,Z906,Z906⟩,⟨(R u93 Z1531 93),(R Z5365 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z6562,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z296,Z3797,Z7694,Z296⟩,⟨Z1031,Z4921,Z1031,Z1031⟩,⟨(R (R Z1814 u100 100) u103 103),Z5527,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2551 113),Z6813,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z492,Z4134,Z492,Z492⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5073,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u45 Z2090 45),(R Z5727 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7064,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4352,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1402,(R (R Z5219 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2232,Z6146,Z2232,Z2232⟩,⟨Z3320,(R (R Z7305 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3333,Z7344,(R u1 Z16 1)⟩,⟨Z594,Z4370,Z594,Z594⟩,⟨Z1410,Z5235,Z1410,Z1410⟩,⟨Z2237,(R (R Z6173 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨Z156,Z3614,(R (R Z7480 u16 16) u80 80),Z156⟩,⟨Z922,(R (R Z4682 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1554 29),(R Z5376 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6586,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z303,Z3830,Z7703,Z303⟩,⟨Z1039,Z4926,Z1039,Z1039⟩,⟨Z1822,Z5536,Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,Z4156,Z499,Z499⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5079,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u109 Z2122 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u24 Z2849 24) 56),(R (R Z7073 u16 16) u80 80),(R u56 (R u24 Z2849 24) 56),(R u56 (R u24 Z2849 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R (R Z7405 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4446,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z5261,Z1441,Z1441⟩,⟨(R Z2265 u60 60),Z6290,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z181,Z3652,Z7517,Z181⟩,⟨Z962,Z4755,Z962,Z962⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u40 40),Z6706,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z334,Z3879,Z7753,Z334⟩,⟨(R u24 Z1107 24),Z4959,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1920 u103 103),Z5566,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),Z6864,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z518,Z4211,Z518,Z518⟩,⟨Z1321,Z5108,Z1321,Z1321⟩,⟨Z2165,(R (R Z5840 u60 60) u124 124),Z2165,Z2165⟩,⟨(R u62 Z2965 62),Z7127,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R (R Z7437 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z721 u80 80),Z4527,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),Z5313,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,Z7560,(R u65 Z233 65)⟩,⟨Z991,Z4802,Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5447,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6751,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4023,Z7783,(R u104 Z386 104)⟩,⟨(R u24 Z1154 24),(R (R Z4988 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z1961 104),(R Z5627 u103 103),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z6917 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z546,Z4265,Z546,Z546⟩,⟨Z1349,(R Z5140 u103 103),Z1349,Z1349⟩,⟨Z2187,Z6014,Z2187,Z2187⟩,⟨(R u127 Z3044 127),(R (R Z7196 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,(R (R Z7457 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4604,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5342 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6498,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z285,Z3758,Z7617,Z285⟩,⟨(R u24 Z1007 24),(R (R Z4891 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1761 u100 100),(R (R Z5491 u60 60) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2522,(R (R Z6790 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z471,(R Z4089 u103 103),Z7831,Z471⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5037,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2001 u40 40),(R (R Z5690 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2770,Z6961,Z2770,Z2770⟩⟩,⟨⟨Z565,Z4326,Z565,Z565⟩,⟨Z1380,(R (R Z5184 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2218,Z6094,Z2218,Z2218⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7275,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7369,(R u65 Z21 65)⟩,⟨Z601,Z4388,Z601,Z601⟩,⟨Z1414,Z5240,Z1414,Z1414⟩,⟨Z2241,Z6194,Z2241,Z2241⟩⟩,⟨⟨Z161,Z3620,(R (R Z7485 u16 16) u80 80),Z161⟩,⟨Z927,(R (R Z4700 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1565 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6630,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z314,Z3855,Z7718,Z314⟩,⟨(R u29 Z1044 29),Z4938,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z5544 u100 100),Z1832,Z1832⟩,⟨Z2575,Z6842,Z2575,Z2575⟩⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,⟨Z1278,Z5083,Z1278,Z1278⟩,⟨Z2138,(R Z5768 u100 100),Z2138,Z2138⟩,⟨(R u56 (R u24 Z2858 24) 56),(R (R Z7078 u16 16) u80 80),(R u56 (R u24 Z2858 24) 56),(R u56 (R u24 Z2858 24) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,(R (R Z7412 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4458 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1447,Z1447⟩,⟨Z2275,(R (R Z6309 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R Z190 u100 100),Z3672,Z7532,(R Z190 u100 100)⟩,⟨Z970,Z4768,Z970,Z970⟩,⟨Z1645,Z5424,Z1645,Z1645⟩,⟨(R u104 Z2469 104),Z6726,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z348 u103 103),Z3983,Z7759,(R Z348 u103 103)⟩,⟨Z1120,Z4967,Z1120,Z1120⟩,⟨Z1942,Z5587,Z1942,Z1942⟩,⟨(R u113 Z2613 113),Z6869,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z525,(R Z4223 u103 103),Z525,Z525⟩,⟨Z1328,Z5115,Z1328,Z1328⟩,⟨Z2174,Z5958,Z2174,Z2174⟩,⟨(R (R Z2993 u124 124) u126 126),Z7157,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R (R Z7443 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z745 u16 16),(R (R Z4542 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),Z5318,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6366,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z261,Z3719,Z7587,Z261⟩,⟨(R u24 Z995 24),Z4814,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6763,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4040 u60 60) u124 124),Z7788,(R u1 Z408 1)⟩,⟨Z1167,(R (R Z4999 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u104 Z1965 104),Z5638,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2713 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z551,Z4296,Z551,Z551⟩,⟨Z1355,(R Z5150 u100 100),Z1355,Z1355⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7201 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R (R Z7468 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4625 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5349 u60 60) u124 124),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2336 45),Z6530,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z289,Z3762,Z7623,Z289⟩,⟨Z1018,Z4907,Z1018,Z1018⟩,⟨Z1770,(R Z5511 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z6797,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z477,Z4099,Z7836,Z477⟩,⟨(R u24 Z1209 24),(R (R Z5048 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R Z5709 u100 100) u103 103),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2783 u120 120),Z7017,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z573,Z4336,Z573,Z573⟩,⟨Z1389,Z5199,Z1389,Z1389⟩,⟨Z2222,(R (R Z6110 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u62 Z3280 62),(R (R Z7294 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7382,(R u65 Z25 65)⟩,⟨Z611,(R (R Z4410 u60 60) u124 124),Z611,Z611⟩,⟨Z1419,(R Z5248 u100 100),Z1419,Z1419⟩,⟨Z2246,Z6218,Z2246,Z2246⟩⟩,⟨⟨Z165,Z3637,Z7490,Z165⟩,⟨Z933,Z4737,Z933,Z933⟩,⟨(R u93 Z1582 93),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z6662,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z318,Z3866,Z7736,Z318⟩,⟨(R u93 Z1077 93),(R Z4942 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1840 u40 40),(R Z5551 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2579 49),Z6847,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z507,Z4190,Z507,Z507⟩,⟨(R u93 Z1292 93),Z5090,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R (R Z7417 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z694 u16 16),Z4487,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1456,Z5280,Z1456,Z1456⟩,⟨(R Z2291 u124 124),(R (R Z6321 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z194,Z3679,Z7546,Z194⟩,⟨Z981,(R (R Z4781 u60 60) u124 124),Z981,Z981⟩,⟨(R (R Z1656 u80 80) u88 88),Z5432,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u104 Z2478 104),Z6734,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R Z352 u103 103),Z3994,Z7767,(R Z352 u103 103)⟩,⟨(R Z1142 u88 88),Z4974,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z5595 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2617 113),Z6874,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z533,Z4234,Z533,Z533⟩,⟨Z1335,Z5122,Z1335,Z1335⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨(R (R Z2998 u124 124) u126 126),Z7169,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R (R Z7448 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z750,(R Z4567 u100 100),Z750,Z750⟩,⟨(R u93 Z1490 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6410,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z270,Z3729,Z7598,Z270⟩,⟨Z999,Z4831,Z999,Z999⟩,⟨Z1735,(R Z5473 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4064,Z7796,(R u65 Z441 65)⟩,⟨(R Z1195 u88 88),(R (R Z5009 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z5658,Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z557,Z4314,Z557,Z557⟩,⟨Z1359,(R (R Z5162 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2209,Z6046,Z2209,Z2209⟩,⟨(R u127 Z3245 127),Z7210,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R (R Z7472 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z883,(R (R (R Z4638 u60 60) u103 103) u124 124),Z883,Z883⟩,⟨(R u93 Z1527 93),Z5358,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z6550,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z293,Z3771,Z7688,Z293⟩,⟨Z1025,(R Z4913 u103 103),Z1025,Z1025⟩,⟨Z1811,Z5521,Z1811,Z1811⟩,⟨(R u49 Z2532 49),Z6803,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z4124,Z7847,Z488⟩,⟨(R u24 Z1213 24),Z5066,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),Z5720,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨(R u56 Z2797 56),Z7030,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z580,Z4343,Z580,Z580⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨Z3317,(R (R Z7301 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3375,(R (R Z7400 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z615,(R Z4432 u100 100),Z615,Z615⟩,⟨Z1427,(R (R Z5255 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2253,Z6258,Z2253,Z2253⟩⟩,⟨⟨Z173,Z3644,Z7496,Z173⟩,⟨Z957,Z4744,Z957,Z957⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5405 u60 60) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2435,Z6678,Z2435,Z2435⟩⟩,⟨⟨Z328,Z3875,Z7748,Z328⟩,⟨Z1095,Z4952,Z1095,Z1095⟩,⟨(R u45 Z1886 45),(R Z5559 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2589 49),Z6852,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z511,Z4196,Z511,Z511⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨Z2158,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2158,Z2158⟩,⟨(R Z2942 u125 125),Z7101,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R (R Z7421 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z715,(R Z4516 u100 100),Z715,Z715⟩,⟨(R Z1463 u124 124),(R (R Z5295 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,Z7552,(R u65 Z221 65)⟩,⟨Z986,Z4788,Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5437,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6743,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4006,Z7779,(R u24 Z359 24)⟩,⟨Z1146,(R Z4981 u100 100),Z1146,Z1146⟩,⟨(R u104 Z1954 104),(R Z5610 u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6880,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z542,Z4253,Z542,Z542⟩,⟨Z1344,Z5131,Z1344,Z1344⟩,⟨Z2183,Z5994,Z2183,Z2183⟩,⟨(R u127 Z3037 127),(R (R Z7191 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R (R Z7452 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z772 u80 80),(R Z4591 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z5335,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6434,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z281,Z3738,Z7604,Z281⟩,⟨Z1003,(R (R (R Z4865 u60 60) u100 100) u124 124),Z1003,Z1003⟩,⟨Z1756,(R (R Z5478 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z455,Z4074,Z7823,Z455⟩,⟨(R Z1199 u88 88),(R (R Z5026 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z5675,Z1996,Z1996⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6949,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z561,Z4319,Z561,Z561⟩,⟨Z1369,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1369,Z1369⟩,⟨Z2213,Z6078,Z2213,Z2213⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7242,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3591,(R (R Z7476 u16 16) u80 80),Z139⟩,⟨Z907,Z4656,Z907,Z907⟩,⟨(R u93 Z1532 93),Z5366,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z6566,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z297,Z3799,Z7696,Z297⟩,⟨Z1035,Z4922,Z1035,Z1035⟩,⟨(R Z1815 u100 100),(R (R Z5529 u60 60) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2552 113),Z6815,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z4136,Z495,Z495⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5074,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2110 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2841 56),(R (R Z7068 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4357 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1406,Z5224,Z1406,Z1406⟩,⟨Z2233,Z6150,Z2233,Z2233⟩,⟨Z3323,(R (R Z7306 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
