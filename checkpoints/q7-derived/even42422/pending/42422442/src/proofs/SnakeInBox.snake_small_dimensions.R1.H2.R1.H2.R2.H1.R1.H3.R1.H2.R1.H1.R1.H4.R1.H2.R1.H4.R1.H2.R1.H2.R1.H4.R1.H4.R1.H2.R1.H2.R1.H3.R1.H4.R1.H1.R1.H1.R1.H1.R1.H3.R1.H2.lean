import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326231) (lf 972854491232206860) (lf 90117)) (node (lf 1035927981061849222) (lf 117653516173379) (lf 8560262136579375169606) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 9371900848231422787630) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 137998776172566) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143286557491204) (lf 3293521) (lf 8707538824106122330132) (lf 9740205143286557491204)) (node (lf 1071952929991475342) (lf 12080021528) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412361) (lf 117653516173376) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630956) (lf 1130534360702631992) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013723795) (lf 131954482479139) (lf 972859988790345750) (lf 12013723795)) (node (lf 135802102669479) (lf 8855392004271011168284) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 131955623329876) (lf 119311441748167) (lf 119311441748167)) (node (lf 925801) (lf 6789041405042750504968) (lf 925801) (lf 925801))) (node (node (lf 10330573028832560988168) (lf 11544059948) (lf 1098969576328691750) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 94563235004460) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 828747552983023628) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 8560262102494514708488) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3522847) (lf 6789077437138304417806) (lf 1204363)) (node (lf 7046897701) (lf 1135023667417153620) (lf 9076861052532334362712) (lf 7046897701)) (node (lf 127556839325832) (lf 7527172400960118521908) (lf 127556839325832) (lf 127556839325832)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 3440987) (lf 7969822183543728963604) (lf 42333143932933)) (node (lf 3691421747) (lf 963882476215304216) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1144037459110920256) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 135250333057092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626117) (lf 5235040280) (lf 9002758795676143108132) (lf 99516339626117)) (node (lf 35737953558553) (lf 7379481342685233922078) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 9372081019704308629600) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 8707538817509052563464) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 98966985769012) (lf 972878680487919672) (lf 85837127663780156267462668)) (node (lf 532543) (lf 9298077842039919706156) (lf 532543) (lf 532543)) (node (lf 6510338135) (lf 1130537656284774412) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 666609715228344332) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 747675608032788494) (lf 9463472261)) (node (lf 3020201997) (lf 16912449603) (lf 3020201997) (lf 3020201997)) (node (lf 59929625501773) (lf 100060793143350) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911047) (lf 828753601303609382) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3228009) (lf 1107966880113098772) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 6641539521041959993372) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 116561655005256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110621361578709332567834670) (lf 127553751547984) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47830836387863) (lf 107212853215260) (lf 7969885242734605287460) (lf 47830836387863)) (node (lf 1548459) (lf 1144001175226941470) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638600) (lf 738675560167014408) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041812513980596) (lf 8560036922513145774088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302685) (lf 524323) (lf 1098979471933440056) (lf 1302685)) (node (lf 97926681115941660810297348) (lf 139649520484396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144037465621446814) (lf 137998239399950) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 7584096321) (lf 7305649320498383061004) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 1107963581578117134) (lf 4765048839)) (node (lf 1433647) (lf 963864884028997656) (lf 1433647) (lf 1433647)) (node (lf 129757137707148) (lf 138550679928886) (lf 129757137707148) (lf 129757137707148)) (node (lf 131957033566408) (lf 1130537658029604902) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11745353871) (lf 3252619) (lf 828744799372115990) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 918820090991345692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070630109332) (lf 117661435084876) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1974385) (lf 1071984265065775208) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 86865713848350) (lf 9003056033251550101540) (lf 963870386419851410)) (node (lf 4362575917) (lf 139648580960286) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 1062934733338279944) (lf 1827019) (lf 1827019)) (node (lf 140204310323415) (lf 1071931485487398920) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 1080973869248479299) (lf 134148203872324) (lf 125906229502117)) (node (lf 963880284776317062) (lf 7896107279136445759534) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942115) (lf 1130512368053829652) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 7305739392490930634764) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3473689) (lf 1098955282677628940) (lf 286727)) (node (lf 2617548809) (lf 1597518) (lf 9076861042636729712710) (lf 2617548809)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 137998776270870) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3424597) (lf 7305649324896429572116) (lf 1006739467)) (node (lf 385069) (lf 116553870213144) (lf 385069) (lf 385069)) (node (lf 62127843418185) (lf 963886874261880896) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 10402529348) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 15944596496403) (lf 94562496643096) (lf 1107967979624726550) (lf 15944596496403)) (node (lf 135801968418967) (lf 131951865233436) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990184) (lf 6789068426640514777096) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 253979) (lf 1144008871808360492) (lf 8560181054193896308774) (lf 253979)) (node (lf 4228309039) (lf 11543248940) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 891797947766325260) (lf 15101305045) (lf 15101305045)) (node (lf 114852565098911132447113276) (lf 8781695088973470040072) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 6125057700878335901710) (lf 7158066364012550996100)) (node (lf 860169) (lf 14362632278) (lf 9076897092324469669996) (lf 860169)) (node (lf 5302231115) (lf 9298077846437966217268) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 891802890870751259) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 9002839851673342902292) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 131948912164888) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 16912449600) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167084) (lf 138001997496390) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810733704834072708) (lf 117653516083224) (lf 8560118002699601379364) (lf 810733704834072708)) (node (lf 3825639449) (lf 819741997895434270) (lf 3825639449) (lf 3825639449)) (node (lf 48934106505241) (lf 139654889193596) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 12080144436) (lf 1098979471933341752) (lf 103914386137229)) (node (lf 581699) (lf 1135001672419491884) (lf 581699) (lf 581699)) (node (lf 6376054863) (lf 1130485979371716622) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443547838) (lf 6051207673089068548108) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 828740401325604878) (lf 11074117765)) (node (lf 95119232770189) (lf 17047249022) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 12214337590) (lf 51132458639373) (lf 51132458639373)) (node (lf 15503777959) (lf 891803996086911014) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794823) (lf 3195245) (lf 6125057705276382412822) (lf 43432789794823)) (node (lf 103916265447589) (lf 9371657643955939688476) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 9298167929425630068808) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203907735787) (lf 130852286480464) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84022336846697872777953286) (lf 954848888547205148) (lf 9002902910864219226148) (lf 84022336846697872777953286)) (node (lf 1564843) (lf 112160789856286) (lf 1564843) (lf 1564843)) (node (lf 123159866671304) (lf 828747552714588168) (lf 123159866671304) (lf 123159866671304)) (node (lf 2023543) (lf 828737102790721544) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 138546787147840) (lf 8781695115361749106744) (lf 303139)) (node (lf 56630687948871) (lf 819750794927980590) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738600517712) (lf 1062934733740933134) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 8707601870102859120652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 972855590743834638) (lf 13355786375)) (node (lf 7449468967) (lf 95661806960664) (lf 7449468967) (lf 7449468967)) (node (lf 44535523106831) (lf 1008916274136809536) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 138001057873976) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722761) (lf 3449251) (lf 8707691947592964833302) (lf 9597722761)) (node (lf 65424767508503) (lf 1080949679992602652) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 139651667968076) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 1130534364192292972) (lf 7584211049) (lf 7584211049))) (node (node (lf 31337759301653) (lf 1080950779504255006) (lf 7305739406784581795878) (lf 31337759301653)) (node (lf 4094074909) (lf 783720898397323308) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 1098963530357309448) (lf 2056403) (lf 2056403)) (node (lf 1144050111280365782) (lf 7969885227341442498568) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1026915284114751620) (lf 1144024264971190339) (lf 1071975465952673860) (lf 1026915284114751620)) (node (lf 1646665) (lf 7822338317239982850094) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 972858891627593748) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 9076626823570268815372) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 8781695091172493295628) (lf 1138821)) (node (lf 860199) (lf 139651063988302) (lf 1098997064119550032) (lf 860199)) (node (lf 57730333745161) (lf 139649654702126) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 1130531059885998102) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3424599) (lf 9076536755975767752724) (lf 11476770955)) (node (lf 925743) (lf 138546787123224) (lf 925743) (lf 925743)) (node (lf 12396716473473078771788) (lf 1144030862041055296) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 130307900154029) (lf 138003205521476) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 100066497314840) (lf 6789149506826970382372) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 6420241643651337650206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 138552827412566) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175186152) (lf 7969660047360073564168) (lf 16175186152) (lf 16175186152))) (node (node (lf 1269899) (lf 954858784151855150) (lf 1062940778772955174) (lf 1269899)) (node (lf 8523341871) (lf 900814488709169196) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 972862741059141644) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054572732) (lf 7305550241306580729868) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 738668409583337486) (lf 2483101701)) (node (lf 11745468587) (lf 1144031961552699459) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 116560312827956) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 90170356006948) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472331) (lf 3473761) (lf 1044916484390289428) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 14227767320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610195) (lf 7822338331533634011208) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298240007367613317292) (lf 1062958374113345606) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230220957683957892) (lf 548888) (lf 90165322743844) (lf 7822230220957683957892)) (node (lf 12416630964) (lf 100066161770526) (lf 12416630964) (lf 12416630964)) (node (lf 53332287234073) (lf 130852286586990) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664576213) (lf 8707601867903835865096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551816850382935736334) (lf 12214362166) (lf 8560181064089500958776) (lf 10551816850382935736334)) (node (lf 1663171) (lf 9298113870836938735660) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 1130494775464869902) (lf 6375989279) (lf 6375989279)) (node (lf 8523849825) (lf 7305586270103599759372) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 8707691943194918322190) (lf 1543577607)) (node (lf 130304812884133) (lf 85766202163224) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 112162400469046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 972868789379727398) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961593097067773902854) (lf 3162479) (lf 7969732112650693017622) (lf 9961593097067773902854)) (node (lf 134702591025301) (lf 783712101364776988) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319253) (lf 139651399532616) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203907735727) (lf 135250333057104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171532435) (lf 10940022812) (lf 1062939679261327396) (lf 118208171532435)) (node (lf 1466523) (lf 116558836432926) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 891797947497889800) (lf 680011) (lf 680011)) (node (lf 13798732086116386390070) (lf 8560117987306438590472) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1351843) (lf 918844280247222307) (lf 1044943972181000260) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 95662746632238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1130537656418992142) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 6789149493632830849036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 1107963581578215438) (lf 11208417415)) (node (lf 61026049777679) (lf 963865983540641816) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 112155421147200) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 138001057972280) (lf 1941613) (lf 1941613))) (node (node (lf 9530605704) (lf 3416479) (lf 82468741349398) (lf 9530605704)) (node (lf 93696104703966975552176150) (lf 7527172387765978988572) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003799) (lf 14362001486) (lf 65426781003799) (lf 65426781003799)) (node (lf 925807) (lf 1130538762238869612) (lf 925807) (lf 925807))) (node (node (lf 48932092846103) (lf 1134993975838007326) (lf 8707691956389057855526) (lf 48932092846103)) (node (lf 8389107741) (lf 810742495222071340) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 698136016963354636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050110474928310) (lf 9002902895471056437256) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3691372583) (lf 963882476215304259) (lf 1108013059601662020) (lf 3691372583)) (node (lf 40136939708425) (lf 954858784151945262) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 1130533258775068692) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 1044912086343778316) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 666610814739972110) (lf 1138823)) (node (lf 466981) (lf 14228414548) (lf 1099005860212703312) (lf 466981)) (node (lf 128106595147913) (lf 954862082686713908) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1130534358420930582) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 8560036929110215540756) (lf 7453250302387237781643)) (node (lf 7583834157) (lf 1080973869248479256) (lf 7583834157) (lf 7583834157)) (node (lf 5839167571) (lf 1144031961552699456) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091597) (lf 138004547862596) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83418980840614172431630340) (lf 13086752792) (lf 7969741127546529169444) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 94568603549726) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 9298240000213807661152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 675614715459846152) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478020865789331144716) (lf 13087653934) (lf 8707836071577133973542) (lf 10478020865789331144716)) (node (lf 17114325175) (lf 7896125292435443646508) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1062934733606715404) (lf 14832738461) (lf 14832738461)) (node (lf 8523800687) (lf 8781289767206029213708) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 8781388847497343172622) (lf 4630618117)) (node (lf 15772016811) (lf 16107462768) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 138550545711156) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375))) (node (node (lf 11611119757) (lf 3309923) (lf 8560181044298291658772) (lf 11611119757)) (node (lf 93089501971846011145191444) (lf 16107044888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 963880277192065096) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856700463) (lf 1098987171132375110) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238247673875) (lf 139651063988248) (lf 1071946878650187812) (lf 30238247673875)) (node (lf 516147) (lf 963857187447767070) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 1130481580922486792) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461493) (lf 747672309497905160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86441664369572064459407374) (lf 116561319460928) (lf 972878680488017976) (lf 86441664369572064459407374)) (node (lf 46734412128261) (lf 9298122878036193493036) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321375) (lf 137998239301646) (lf 15101321375) (lf 15101321375)) (node (lf 8523620417) (lf 8707538819708075819020) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 972855590743736334) (lf 2617368583)) (node (lf 1062944631225090188) (lf 10603446296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120960038027404) (lf 117659958689846) (lf 120960038027404) (lf 120960038027404)) (node (lf 131957033582820) (lf 1062940781927301158) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10671480971) (lf 3482023) (lf 7305658333195195957270) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 810733699129049116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 8855392030659290234956) (lf 134705007206549) (lf 134705007206549)) (node (lf 1080995317913796782) (lf 1071975466825269336) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 1144000075715338268) (lf 8560262117887677497380) (lf 118209782210711)) (node (lf 2056347) (lf 131951999451166) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 972862740790706184) (lf 1810635) (lf 1810635)) (node (lf 113039213249465437307715638) (lf 74772159954952) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1351717) (lf 109964249645128) (lf 118753162035268) (lf 1351717)) (node (lf 118210990497927) (lf 1144009971319963694) (lf 118210990497927) (lf 118210990497927)) (node (lf 876647) (lf 1130494775867523092) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 8560036924712169029644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3178833) (lf 6789077440436839301140) (lf 1122313)) (node (lf 131403384938639) (lf 1144009971319816216) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 13690830912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 1062950677531951160) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5570207763) (lf 3383707) (lf 891795194960723990) (lf 5570207763)) (node (lf 105015777091751) (lf 112160655638556) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 16912449614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194665) (lf 630578719991365640) (lf 7584194665) (lf 7584194665))) (node (node (lf 48932092846089) (lf 918828892922937388) (lf 972868784883269670) (lf 48932092846089)) (node (lf 12684992669) (lf 9371756731943835041836) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 698140415009931276) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1062924286098538504) (lf 2072827) (lf 2072827))) (node (node (lf 127005338427527) (lf 1135019264605519939) (lf 1062958370958999622) (lf 127005338427527)) (node (lf 57730333745223) (lf 1135002771931119662) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 747682760361295894) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 7969885229540465754124) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 1044912086343876620) (lf 155653)) (node (lf 8486322024707295297670) (lf 117660831105102) (lf 8707836089169320017990) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8855401021365870575662) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 891797948437413910) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3342673) (lf 6125057704176870785044) (lf 13490004103)) (node (lf 1071961176664260750) (lf 1135006070465789976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434569) (lf 131948912164928) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016382146554406048989228) (lf 1107986673805738040) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 89620666875928) (lf 1044917583902015510) (lf 14161207443)) (node (lf 135802102669463) (lf 116558702215196) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 9372026969911710318676) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584161873) (lf 8559928836122088685576) (lf 7584161873) (lf 7584161873))) (node (node (lf 10330573028832560971784) (lf 11543273516) (lf 1107976775717650470) (lf 10330573028832560971784)) (node (lf 4362592303) (lf 954857684640202796) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 1130504670935449612) (lf 8389369933) (lf 8389369933)) (node (lf 8389566573) (lf 8707836055084459556872) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1597579) (lf 3178789) (lf 675618013994729486) (lf 1597579)) (node (lf 7046733833) (lf 1144030862041055299) (lf 9076861061328427384936) (lf 7046733833)) (node (lf 1044953874296258696) (lf 7822338320538517733428) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449944167) (lf 828752501791981604) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 3473755) (lf 8560117993903508357140) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 1080976068271767576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 16107044928) (lf 16309199059) (lf 16309199059)) (node (lf 130307497500845) (lf 138005219033156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670533) (lf 13086867480) (lf 828752495953510436) (lf 117108525670533)) (node (lf 3825655833) (lf 783713201815928862) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603593) (lf 138554572243056) (lf 48934106603593) (lf 48934106603593)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312397) (lf 98961281540148) (lf 1044936275599589432) (lf 10537312397)) (node (lf 532541) (lf 9371864818334892130348) (lf 532541) (lf 532541)) (node (lf 6510338127) (lf 1130538755796418572) (lf 6510338127) (lf 6510338127)) (node (lf 140204310388927) (lf 666609716033650700) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 747675608838094862) (lf 10000343173)) (node (lf 7315234853) (lf 16913031292) (lf 7315234853) (lf 7315234853)) (node (lf 51132727140365) (lf 954863182198341686) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911015) (lf 1130504672680280102) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3260777) (lf 8707836061681529323540) (lf 1171471)) (node (lf 99517816152213) (lf 711654507326717980) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 117661166649416) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110620845065368920025317422) (lf 138004279394384) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 900805692213452828) (lf 8560181053094384680996) (lf 47832447000599)) (node (lf 1548443) (lf 109961766567966) (lf 1548443) (lf 1548443)) (node (lf 123159866687700) (lf 1130493675550572552) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041812513849524) (lf 8707610875103090622472) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1843359) (lf 1335360) (lf 1107986671322398776) (lf 1843359)) (node (lf 97926681115943859833552900) (lf 98967723868206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 1130522263255973902) (lf 1843297) (lf 1843297)) (node (lf 1729451533659799616) (lf 738667310071709708) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 891790796914212878) (lf 9597689991)) (node (lf 3154468903) (lf 1080958476085461016) (lf 3154468903) (lf 3154468903)) (node (lf 44535523139655) (lf 139650191573046) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449976939) (lf 1107976778201088038) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 3277175) (lf 7305739397988488773654) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 85767141982236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 131955086458956) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946281) (lf 1130534363923857512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870385950048390) (lf 900806791725080606) (lf 9076843009546522525732) (lf 963870385950048390)) (node (lf 4362575901) (lf 9372080983420424912926) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 1130533257969762312) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 1098953083654275080) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229436549) (lf 13422362691) (lf 135247849717828) (lf 125906229436549)) (node (lf 1035937878814244998) (lf 109962840309806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 106994141370981130044981282) (lf 85222083919892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 828739302619283468) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 1107962482066587660) (lf 155659)) (node (lf 7046750245) (lf 138546787237955) (lf 1044953867785797712) (lf 7046750245)) (node (lf 57730333810761) (lf 131953073193006) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693637) (lf 972859988789911574) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3539285) (lf 738671708118220820) (lf 2885787659)) (node (lf 4362461229) (lf 117653516058648) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192781) (lf 1080980466318344256) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 16844980292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46730922074131) (lf 95662008287256) (lf 8707836062781040951318) (lf 46730922074131)) (node (lf 135801968320663) (lf 138548935098396) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 131955757547606) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 666607516205088776) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1286299) (lf 900815587818102830) (lf 8707755006783841157158) (lf 1286299)) (node (lf 4228309023) (lf 1135001672419377196) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 1130512367516958732) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527037) (lf 9076861008551869251592) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3211559) (lf 6789140487533087719438) (lf 1089541)) (node (lf 7046897673) (lf 14362001475) (lf 7046897673) (lf 7046897673)) (node (lf 15772262603) (lf 963869282075787316) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 891802896575283236) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887797121271134789636) (lf 3375457) (lf 891794094777991188) (lf 9887797121271134789636)) (node (lf 12282388627) (lf 639000) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 17046683712) (lf 16309182611) (lf 16309182611)) (node (lf 8855504637150434525356) (lf 1130522267014070342) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954848892909928580) (lf 131948912074776) (lf 8707691955289546227748) (lf 954848892909928580)) (node (lf 4362543129) (lf 7527091324072197799966) (lf 4362543129) (lf 4362543129)) (node (lf 53332287332425) (lf 85221278965768) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101522781798484) (lf 738665111048454152) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8117414155484147122316) (lf 1135006070465912884) (lf 1107986671322300472) (lf 8117414155484147122316)) (node (lf 614467) (lf 1144008871808450604) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 738675560569667598) (lf 8523604055) (lf 8523604055)) (node (lf 1148555359906676926) (lf 6124994649384040972300) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 7305739393590442262542) (lf 11074183301)) (node (lf 130303739125925) (lf 1144052852273938499) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 109963377180726) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1130512369261789222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863536647) (lf 3244397) (lf 738672806824542230) (lf 43433863536647)) (node (lf 103916265447573) (lf 7527046286976412385308) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400518164) (lf 9371954905720602493000) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090799) (lf 138004682096720) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546404981246148614) (lf 963856087936163868) (lf 9076689887159191650340) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 1080950779504345118) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 7305739390291907379208) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 138551552344128) (lf 9076861034940148318264) (lf 319523)) (node (lf 47834057990151) (lf 7896026214343152943150) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101321433) (lf 1130533258372415502) (lf 15101321433) (lf 15101321433)) (node (lf 3219847) (lf 8781388846397831544844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 1044913185855504398) (lf 10134610055)) (node (lf 7449468943) (lf 900815587817930776) (lf 7449468943) (lf 7449468943)) (node (lf 52232238784527) (lf 1080973869248479296) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040943819) (lf 891813891691561016) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171597) (lf 3187075) (lf 8781478923887937257494) (lf 1171597)) (node (lf 65424633159703) (lf 10469507100) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1080980466318344270) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 1099008061853302892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945346069) (lf 10940039198) (lf 828753596270444582) (lf 48929945346069)) (node (lf 8389107765) (lf 8855220876281263800364) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 1130537656016338952) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365750) (lf 8560181037701221892104) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1026919682161262724) (lf 112161125417036) (lf 1098997064119550020) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 7896125293534955274286) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 1044920335634071572) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 891789696731480076) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 9076842996352382992396) (lf 1204357)) (node (lf 3825524745) (lf 963886874261880899) (lf 1108004263508508752) (lf 3825524745)) (node (lf 99135754527523827993837576) (lf 100067638165556) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 1062934734277804054) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3539287) (lf 6789149498030877360148) (lf 13624254603)) (node (lf 7583834159) (lf 918844280247222296) (lf 7583834159) (lf 7583834159)) (node (lf 12396716473473078771784) (lf 1080981565829988416) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104396091621) (lf 127553751547972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 100060054863896) (lf 747687702660694052) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 774706001621647390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 139652339056726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175169768) (lf 8707529810309797806088) (lf 16175169768) (lf 16175169768))) (node (node (lf 1286173) (lf 954870335063883822) (lf 1071947978161913894) (lf 1286173)) (node (lf 8523341855) (lf 109962706092076) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1130522263121756172) (lf 16980353237) (lf 16980353237)) (node (lf 1139548160517701820) (lf 639588118269378572) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 7969732108252646506510) (lf 4630585349)) (node (lf 11611234443) (lf 15033720928) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 9298113875234985246772) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 137999715794980) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246853) (lf 3514795) (lf 1062930883168206868) (lf 10537246853)) (node (lf 1482805) (lf 14362001432) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 8855355999663247949896) (lf 64327135158341) (lf 64327135158341)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248516) (lf 1597464) (lf 972867685371641892) (lf 954862087519248516)) (node (lf 1515702) (lf 918821190502973470) (lf 1515702) (lf 1515702)) (node (lf 12691792317210438565960) (lf 698134917183275016) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576181) (lf 8781388844198808289288) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960965571011592206) (lf 1135007169977540662) (lf 8707755016679445807160) (lf 10551960965571011592206)) (node (lf 1728707) (lf 9371900847131911159852) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 828747553117241358) (lf 8523603999) (lf 8523603999)) (node (lf 8523849793) (lf 675616915288408076) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 8781478919489890746382) (lf 2617319431)) (node (lf 130303739076749) (lf 918820090991050776) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 12214452278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 1130522264866586662) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105863866925062) (lf 3244399) (lf 8560027923010472411158) (lf 9961593105863866925062)) (node (lf 134702859460773) (lf 783712102304301084) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007239381) (lf 1080976068271784012) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773485231) (lf 138005219033168) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145171) (lf 10469531676) (lf 1071946878650286116) (lf 118209782145171)) (node (lf 2056371) (lf 9371900839435329765406) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 1130512367248523272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086116386258998) (lf 8707691939896383438856) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1368227) (lf 918844288233209928) (lf 1062958370958917700) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 954858784151830574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 1130538755930636302) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 747674508521160716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 8560262105793049591822) (lf 13355901063)) (node (lf 96218744414351) (lf 1080959575597105176) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 954875276826345536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 972878684984377400) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1204243) (lf 3506557) (lf 972859988790247446) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 900805692616146972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1144031961552699470) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211025) (lf 1099009161364930670) (lf 7584211025) (lf 7584211025))) (node (node (lf 31337759285257) (lf 1144001175226966046) (lf 8781478932684030279718) (lf 31337759285257)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1130481581190922252) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 9076689871766028861448) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952352403462) (lf 1080976068271767587) (lf 1108015258624950340) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 963865983540903982) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892547) (lf 1071941933398343700) (lf 1892547) (lf 1892547)) (node (lf 3211535) (lf 1062926485121695756) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 666610815545278478) (lf 1204359)) (node (lf 303113) (lf 14227767363) (lf 1108013059601662032) (lf 303113)) (node (lf 128107668906121) (lf 963869282075672628) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 1098963531296833558) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3342681) (lf 828743699860488212) (lf 1155085)) (node (lf 925761) (lf 13422362648) (lf 925761) (lf 925761)) (node (lf 7718215763) (lf 1080987063388209216) (lf 7718215763) (lf 7718215763)) (node (lf 139104396091565) (lf 130852286480452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339626131) (lf 109955994902552) (lf 8560036937906308562980) (lf 99516339626131)) (node (lf 35737953558581) (lf 9297933719155262193694) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 9372026976508780085344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 7305586267904576503816) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164980977407000588) (lf 1135002771931029550) (lf 9076861025044543668262) (lf 10478164980977407000588)) (node (lf 12819226783) (lf 8265060173910305767468) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 1130533258238197772) (lf 16980353181) (lf 16980353181)) (node (lf 8523800639) (lf 6051198665889813790732) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 9002749776382260445198) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 16107044931) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 139650057355316) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 1062939682415673380) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758603405) (lf 3342691) (lf 972858889278717972) (lf 13758603405)) (node (lf 93091568025198314593337364) (lf 1135039055815114776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 1080973869248528456) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438324303) (lf 1130537660177088582) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47830433718291) (lf 711654507528044572) (lf 1098968476817063972) (lf 47830433718291)) (node (lf 94905178124558540946620442) (lf 1080950779504230430) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441764553) (lf 698139315229851656) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664330421) (lf 7305658325498614562824) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546511) (lf 117653516083264) (lf 1044936275599687736) (lf 10671546511)) (node (lf 97926681115943860034904130) (lf 123156845821996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17114587351) (lf 891797947900542990) (lf 17114587351) (lf 17114587351)) (node (lf 8389533793) (lf 6125057699778824273932) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 1044913185855406094) (lf 4764852231)) (node (lf 1062952877763674252) (lf 94562295316504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129756131049612) (lf 123157516910646) (lf 129756131049612) (lf 129756131049612)) (node (lf 1080992019110461640) (lf 1130533259983028262) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222795) (lf 3195253) (lf 747680006884605974) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 7527082315773431414812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854716114) (lf 116561923440716) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144046262788374702) (lf 1130534362850115672) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782145159) (lf 1144021518205829148) (lf 8707836070477622345764) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 9298239963929923944478) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1130522262853320712) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 972852292208853000) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3557138469) (lf 954873077803057219) (lf 127550328799300) (lf 3557138469)) (node (lf 127007083520135) (lf 7527172397661583638574) (lf 127007083520135) (lf 127007083520135)) (node (lf 942183) (lf 828747553519894548) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 8707610877302113878028) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1677795335) (lf 3211601) (lf 675621312529612820) (lf 1677795335)) (node (lf 131404458745999) (lf 98960341893144) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 1135019264605519936) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792429645) (lf 1062950675384467512) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10134659219) (lf 3473791) (lf 7969885235038023893014) (lf 10134659219)) (node (lf 105015777091735) (lf 1080949679992717340) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 17046683726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 925805) (lf 8707493781512778776584) (lf 925805) (lf 925805))) (node (node (lf 10330428896601853558792) (lf 918841537910636588) (lf 1044926379994939430) (lf 10330428896601853558792)) (node (lf 16980091053) (lf 819749694476828716) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 738675560435449868) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 1071931485487497224) (lf 2089211) (lf 2089211))) (node (node (lf 819750800901554310) (lf 1144026463994478659) (lf 1071965570347958342) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1144009971320078382) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 828747553654112278) (lf 1990819) (lf 1990819)) (node (lf 3162391) (lf 8560181039900245147660) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 1062926485121794060) (lf 286725)) (node (lf 319525) (lf 131954482479182) (lf 8781623065464292442182) (lf 319525)) (node (lf 57730333745221) (lf 117659421818926) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 1130512368188047382) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004101) (lf 3375445) (lf 6789140490831622602772) (lf 13490004101)) (node (lf 1071961176664227982) (lf 963870381587218456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192783) (lf 639040) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623227781164) (lf 108862053597252) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7748434236364146507923) (lf 85766403489816) (lf 1062931982679932950) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9298113862040845713436) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 138552693194836) (lf 119311441748119) (lf 119311441748119)) (node (lf 925777) (lf 8707502788712033533960) (lf 925777) (lf 925777))) (node (node (lf 1269787) (lf 13087637548) (lf 891803991053746214) (lf 1269787)) (node (lf 4362592287) (lf 963864884029161516) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 85221546950668) (lf 6241755165) (lf 6241755165)) (node (lf 8389566525) (lf 9002983960264349253640) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1335443) (lf 3309861) (lf 675618014800035854) (lf 1335443)) (node (lf 466953) (lf 1144030866671910996) (lf 9076870068527682142312) (lf 466953)) (node (lf 127557845983368) (lf 8855355988668131672116) (lf 127557845983368) (lf 127557845983368)) (node (lf 7986815079) (lf 90170355908644) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887652997285959254020) (lf 3490139) (lf 8707691946493453205524) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 13690830872) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 1135039055815114816) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 108862053679174) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136348821) (lf 116559171977240) (lf 7305739405685070168100) (lf 117110136348821)) (node (lf 4362543157) (lf 95668115193886) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603545) (lf 139654083887216) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007157) (lf 6789140484234552836104) (lf 2007157) (lf 2007157))) (node (node (lf 12684861589) (lf 954862087988478004) (lf 1062950674377506872) (lf 12684861589)) (node (lf 532537) (lf 963864884029276204) (lf 532537) (lf 532537)) (node (lf 8523620447) (lf 698139315632504846) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678942) (lf 7969660049559096819724) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 8560036925811680657422) (lf 11074084997)) (node (lf 7315234829) (lf 17046986878) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 963870381587300406) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 91269867536422) (lf 16577781959) (lf 16577781959))) (node (node (lf 43432789794827) (lf 3309929) (lf 9003074038853966594068) (lf 43432789794827)) (node (lf 134702322573477) (lf 86871887822876) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 8855446071655795523656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110621361578709332567638062) (lf 129752774836304) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 30238650327059) (lf 107212853329948) (lf 8707755005684329529380) (lf 30238650327059)) (node (lf 2056381) (lf 7896125284738862252062) (lf 2056381) (lf 2056381)) (node (lf 119311374647496) (lf 747682759421771784) (lf 119311374647496) (lf 119311374647496)) (node (lf 1103514964915290292) (lf 8781397851398063046664) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1843357) (lf 548928) (lf 8707836081472738623544) (lf 1843357)) (node (lf 1630279) (lf 819750793988456494) (lf 1630279) (lf 1630279)) (node (lf 6510338129) (lf 1044920335231418382) (lf 6510338129) (lf 6510338129)) (node (lf 3162371) (lf 7969732107153134878732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3408201) (lf 7969885230639977381902) (lf 10134560903)) (node (lf 3154468879) (lf 11543085080) (lf 3154468879) (lf 3154468879)) (node (lf 44535523139599) (lf 109956397858880) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040960235) (lf 1130538757541249062) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 3309943) (lf 828744800177422358) (lf 96217938911367)) (node (lf 1499191) (lf 954848888547180572) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716052) (lf 9298239989218691383372) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856946257) (lf 1130537662458789992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851398) (lf 86866653634590) (lf 9076861023945032040484) (lf 963870386419851398)) (node (lf 8389140541) (lf 783720897457799212) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 1071941932593037320) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 1107960283043233800) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810742502000967812) (lf 13423370312) (lf 1044953867785797700) (lf 810742502000967812)) (node (lf 8486466154191170060422) (lf 9371846805035894243374) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 137998642053140) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 8560117989505461846028) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 8707836057283482812428) (lf 77978150488493595035746308)) (node (lf 466983) (lf 138551552344142) (lf 1062968266563715152) (lf 466983)) (node (lf 48933703852041) (lf 9298239972726016966702) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693605) (lf 972859991139221526) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3359063) (lf 8560027921910960783380) (lf 5033271307)) (node (lf 7583686701) (lf 131948912050200) (lf 7583686701) (lf 7583686701)) (node (lf 12396644407632502292552) (lf 14227767360) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127639757) (lf 118757658394692) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 107214061027352) (lf 8781713111068560949270) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 139648446742556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 9298239994716249522262) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 7305577260705321746440) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302683) (lf 918841538044854318) (lf 972868784883367974) (lf 1302683)) (node (lf 8523341879) (lf 1144008871808335916) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 85221547048972) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 6051171644292049518604) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3227943) (lf 738668408778031118) (lf 872488965)) (node (lf 10920940896786177097736) (lf 14362894422) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 13758980235) (lf 12080234548) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 891802894427799588) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246859) (lf 3408225) (lf 81369229721620) (lf 10537246859)) (node (lf 16308953267) (lf 963886874261880856) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1144052852273938496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368015970476) (lf 1044943975603830854) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519248530) (lf 131954482479128) (lf 8781478931584518651940) (lf 954862087519248530)) (node (lf 12416630964) (lf 819741998834958366) (lf 12416630964) (lf 12416630964)) (node (lf 53332287332377) (lf 108862054031430) (lf 53332287332377) (lf 53332287332377)) (node (lf 13724936101522781798452) (lf 7969732104954111623176) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302559) (lf 1144013269854871604) (lf 891813886658396216) (lf 1302559)) (node (lf 680003) (lf 8855392013067104190508) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 1130493675953225742) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 6789077436038792790028) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3178821) (lf 828740402130911246) (lf 1105927)) (node (lf 130303739125901) (lf 1144052856904466556) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 7822338321638029361206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 91269867634726) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3309933) (lf 7305649325995941199894) (lf 43433863667727)) (node (lf 101716973625493) (lf 94568469331996) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 131954818023496) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735783) (lf 134150821412944) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546408279781031942) (lf 1080949679992627228) (lf 972867685371740196) (lf 84023517546408279781031942)) (node (lf 2056383) (lf 10603839518) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 85221278515208) (lf 761931) (lf 761931)) (node (lf 69826975162423) (lf 828737103596027912) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 352291) (lf 139646432993344) (lf 108857020432452) (lf 352291)) (node (lf 98531217821735768226848834) (lf 100067235512366) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101305049) (lf 1071941932995690510) (lf 15101305049) (lf 15101305049)) (node (lf 3227907) (lf 9002749775282748817420) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 1071934784022380558) (lf 11208351879)) (node (lf 25841409253391) (lf 918829986595848216) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 13422362688) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 1130512370469748792) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171593) (lf 3219847) (lf 9076626829067826954262) (lf 1171593)) (node (lf 93694038668630720082395158) (lf 1134992876326354972) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 14227767374) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211049) (lf 1130537662727225452) (lf 7584211049) (lf 7584211049))) (node (node (lf 31337759301641) (lf 10603749406) (lf 7969822193439333613606) (lf 31337759301641)) (node (lf 4094009373) (lf 95669054717996) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 1107970729612066824) (lf 2056395) (lf 2056395)) (node (lf 1144050111280234678) (lf 8707754990291166740488) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8412526040113556504708) (lf 112163272900684) (lf 1062977062656868420) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 8855355985369596788782) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 76971183210508) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 9076861010750892507148) (lf 1335429)) (node (lf 7046897703) (lf 1080980466318344259) (lf 1062977062656868432) (lf 7046897703)) (node (lf 128107668906183) (lf 900818886352961588) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 1130533258909286422) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3178841) (lf 747678906567671828) (lf 11476787339)) (node (lf 532525) (lf 109956397858840) (lf 532525) (lf 532525)) (node (lf 12396716473473078755400) (lf 14362001472) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823949) (lf 138004279394372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801155093) (lf 10939269144) (lf 7305658340891777351716) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 7527046288075924013086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9372081014206750490710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1990771) (lf 6124994647185017716744) (lf 1990771) (lf 1990771))) (node (node (lf 33537050976269) (lf 11678277678) (lf 1107976775717748774) (lf 33537050976269)) (node (lf 12819292335) (lf 918828887218683948) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1044920335097200652) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 8559928838321111941132) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 8560027918612425900046) (lf 1409392645)) (node (lf 15772000427) (lf 15033172035) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 117659824472116) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 972867689868099620) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988677) (lf 3162467) (lf 891794095449096212) (lf 11610988677)) (node (lf 64325255864341) (lf 1080987063388209176) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 112163608428616) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826572574799) (lf 1071965573368102982) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 138546787147800) (lf 1044925280483311652) (lf 1237015)) (node (lf 1515700) (lf 86866653610014) (lf 1515700) (lf 1515700)) (node (lf 12691760790363645214744) (lf 1130480481410842632) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 134706483601589) (lf 9002749773083725561864) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399830) (lf 13086867520) (lf 8781541992974418231352) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 8855401020266358947884) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 1130504671069667342) (lf 15101321431) (lf 15101321431)) (node (lf 8523751521) (lf 7969669056758351577100) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 891790796243107854) (lf 4764803079)) (node (lf 846771849111306380) (lf 963856087935844376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 116560447045686) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388489) (lf 1044926383417786406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593105864873598986) (lf 3285391) (lf 8707601875600417259542) (lf 9961593105864873598986)) (node (lf 134702859460757) (lf 95667980976156) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510599237781) (lf 13690847308) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773452463) (lf 1130531064315183192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488007) (lf 13087506460) (lf 1098968476817162276) (lf 100615985488007)) (node (lf 1400987) (lf 8855401012569777553438) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 85221278613512) (lf 1827037) (lf 1827037)) (node (lf 13798700558169410289718) (lf 8781478916191355863048) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1400995) (lf 109956397858851) (lf 1098987168514752580) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 1080959575597252654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942181) (lf 698140415546802196) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 747674509326467084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 8781623034677966864398) (lf 13356032135)) (node (lf 131403384971431) (lf 11677319192) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 963882476215304256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 1044936279022436408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3539325) (lf 1044917583901917206) (lf 1543675923)) (node (lf 101717107957927) (lf 109961632350236) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 16107044942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584194665) (lf 1130537662861443182) (lf 7584194665) (lf 7584194665))) (node (node (lf 48929945329673) (lf 94562496806956) (lf 891803990382641190) (lf 48929945329673)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 698139315498287116) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 972852292208951304) (lf 1024123) (lf 1024123))) (node (node (lf 100617059360903) (lf 13690830915) (lf 972886377069412422) (lf 100617059360903)) (node (lf 57729796874311) (lf 1080959575597367342) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 1130534358286712852) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 1098955282677530636) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 8559955861018387841038) (lf 1335431)) (node (lf 860197) (lf 14228676692) (lf 1108015258624950352) (lf 860197)) (node (lf 127557845983430) (lf 1080962874132135988) (lf 127557845983430) (lf 127557845983430)) (node (lf 15906676901) (lf 1107970730551590934) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 3359067) (lf 7305739396888977145876) (lf 24740957888523)) (node (lf 1369155863667130412) (lf 112155421147160) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 5704933395) (lf 15033172032) (lf 5704933395) (lf 5704933395)) (node (lf 132507057627309) (lf 138004682096708) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670547) (lf 109955995164696) (lf 8707610890496253411364) (lf 117108525670547)) (node (lf 31339772813337) (lf 6715398556030482104350) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 138553498501216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 675614716265152520) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606868) (lf 1144009971319988270) (lf 891813885987291192) (lf 10478164998020038606868)) (node (lf 17114325167) (lf 8855355984270085161004) (lf 17114325167) (lf 17114325167)) (node (lf 9298167940976408625308) (lf 1071941932861472780) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 69826975227999) (lf 6124985642184786214924) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 9076536752677232869390) (lf 4630683653)) (node (lf 1417261) (lf 16107724912) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 900819985864589366) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 1071946881670430756) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734477) (lf 3178857) (lf 1044916484390387732) (lf 13758734477)) (node (lf 93091568025198314593222676) (lf 16912449560) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995510293) (lf 13422411848) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438291535) (lf 1130538759688732742) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 17044108140551) (lf 810737553593761820) (lf 1107975676206022692) (lf 17044108140551)) (node (lf 1564861) (lf 10603724830) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 698140414741495816) (lf 123709622509769) (lf 123709622509769)) (node (lf 134705544077493) (lf 747672310303211528) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966579351) (lf 123156241842240) (lf 1062950674377605176) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 131952938975276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 1130512367651176462) (lf 14967038111) (lf 14967038111)) (node (lf 8389533761) (lf 6789140486433576091660) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 1062927584633323534) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 900814488306286616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 131953610063926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 128108541542600) (lf 1071947981182058534) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480967) (lf 3309941) (lf 8560036930209727168534) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 7896017197248293535772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990910679573217428) (lf 9298113888429124780108) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144046262788341934) (lf 1062977065811017832) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 819742003734659206) (lf 774706001822973982) (lf 9076770951952484466724) (lf 819742003734659206)) (node (lf 1548349) (lf 9372026940224896368670) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1044920334828765192) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 1044909887320522760) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044026257412) (lf 963880277192015907) (lf 129749620490308) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 900815588220796974) (lf 127008023044231) (lf 127008023044231)) (node (lf 843811) (lf 85222083821588) (lf 843811) (lf 843811)) (node (lf 3383707) (lf 9076545758776975998988) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1677795333) (lf 3244369) (lf 675621313334919188) (lf 1677795333)) (node (lf 855780147877691534) (lf 918833285130780696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 1144026463994478656) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792233005) (lf 1130533261190987832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 3506559) (lf 8560181045397803286550) (lf 12013707411)) (node (lf 135802505339063) (lf 10469621788) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215052822) (lf 117661971955796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194641) (lf 6051171642093026263048) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330573011789929414664) (lf 954857684640227372) (lf 1062940778772856870) (lf 10330573011789929414664)) (node (lf 16980091037) (lf 900814488306450476) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 747682759690207244) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 1098953083654373384) (lf 2056435) (lf 2056435))) (node (node (lf 1035927981531652258) (lf 116553870327875) (lf 1098987168514834502) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 8855392014166615818286) (lf 57729259986953) (lf 57729259986953)) (node (lf 1597603) (lf 828744803063103510) (lf 1597603) (lf 1597603)) (node (lf 3227927) (lf 8707754992490189996044) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 1071933684510752780) (lf 90119)) (node (lf 3825524773) (lf 639043) (lf 9002983994349209714758) (lf 3825524773)) (node (lf 48933166948361) (lf 9371909855430677545006) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 85222218137622) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960357789828) (lf 3391829) (lf 738671707312914452) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 12214255640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 139646433083456) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 138001997414468) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 86865915133976) (lf 1071939182068891670) (lf 1220629)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 139652204838996) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107241) (lf 5534689829625983565832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 1135001672419401772) (lf 7969885243834116915238) (lf 237595)) (node (lf 8523358271) (lf 1080958476085624876) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 137998105083916) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366077) (lf 8707908112678497615880) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3326245) (lf 8707538820807587446798) (lf 1597587)) (node (lf 860217) (lf 1080981565829988419) (lf 9076870070726705397868) (lf 860217)) (node (lf 1663051) (lf 112162266251316) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 137999715696676) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474035109892) (lf 3539291) (lf 8781478922788425629716) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 117653516173336) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1144046255204073536) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167116) (lf 108859906195526) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283269) (lf 116553870237720) (lf 828752496758816804) (lf 117110136283269)) (node (lf 35737953542169) (lf 98966650126366) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 9372081028500401651824) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329415253) (lf 738665110243147784) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14832345237) (lf 12080930868) (lf 1071957873766465592) (lf 14832345237)) (node (lf 565315) (lf 11543363628) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 698140415144149006) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443678910) (lf 8707529812508821061644) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 8781397854696597929998) (lf 10000375941)) (node (lf 59926403915789) (lf 17046683715) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468997) (lf 1080963973643763766) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781927) (lf 137999849914406) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863536651) (lf 3178861) (lf 9076861015148939018260) (lf 43433863536651)) (node (lf 134702322573461) (lf 9297870667660967264284) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974708232082422267924) (lf 123158724870216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 110621361578709332299202606) (lf 138004547862608) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832447049751) (lf 954852741669879836) (lf 8781541981979301953572) (lf 47832447049751)) (node (lf 1564851) (lf 8855355976573503766558) (lf 1564851) (lf 1564851)) (node (lf 123159866687688) (lf 1130494775062216712) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041811574325428) (lf 9002758780282980319240) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15033680028) (lf 1597504) (lf 9076770962947600744504) (lf 15033680028)) (node (lf 47834058006599) (lf 7379517380278345973806) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510288977) (lf 1130531059349127182) (lf 6510288977) (lf 6510288977)) (node (lf 3187075) (lf 8560027917512914272268) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 8560181040999756775438) (lf 11208302727)) (node (lf 3154436111) (lf 819750793317302296) (lf 3154436111) (lf 3154436111)) (node (lf 61028331806791) (lf 963880277192015936) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 101165472186424) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 3342711) (lf 7969822184643240591382) (lf 783713206178758790)) (node (lf 31339772698647) (lf 963856087936139292) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 138552156323916) (lf 1761367) (lf 1761367)) (node (lf 7584211053) (lf 1108013062084804712) (lf 7584211053) (lf 7584211053))) (node (node (lf 13745439023113) (lf 954849988058832926) (lf 828753595465138214) (lf 13745439023113)) (node (lf 4094074925) (lf 7527055302971760164908) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1130534357481406472) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 891787498379329544) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682631049378) (lf 1135017065582231619) (lf 1062968266563715140) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 918829986730311726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 972862741596012564) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 8707691942095406694412) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 8707908114877520871436) (lf 1106053)) (node (lf 319497) (lf 139646433083459) (lf 1071975465952673872) (lf 319497)) (node (lf 57729796874249) (lf 138550143057966) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1044920335768289302) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3408215) (lf 8707601874500905631764) (lf 9597722763)) (node (lf 532527) (lf 524312) (lf 532527) (lf 532527)) (node (lf 12396716465226540220488) (lf 1135023662652096576) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127639725) (lf 118755510911044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944596496389) (lf 98966985670680) (lf 9076861016248450646038) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 9372080982320913285148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 9372026971011221946454) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175186156) (lf 666607517010395144) (lf 16175186156) (lf 16175186156))) (node (node (lf 1269907) (lf 107214061289518) (lf 1044926379995037734) (lf 1269907)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 137998105182220) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703804) (lf 639588117464072204) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 7305649321597894688782) (lf 1409359877)) (node (lf 3154485291) (lf 1135024762163740739) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 7896161325630509187124) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 1130512369127571492) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988683) (lf 3440993) (lf 972858889278619668) (lf 11610988683)) (node (lf 16308920467) (lf 1080980466318344216) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 918844280381472840) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 1130531063107223622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 1335320) (lf 891802890871013412) (lf 954862087049461892)) (node (lf 12416630964) (lf 8855256897381701435422) (lf 12416630964) (lf 12416630964)) (node (lf 48933972287513) (lf 16844980251) (lf 48933972287513) (lf 48933972287513)) (node (lf 13724904574675183108148) (lf 8560027915313891016712) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 34636696838159) (lf 100066497396790) (lf 7969885253729721565240) (lf 34636696838159)) (node (lf 1630403) (lf 116559775957036) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 747682759824424974) (lf 8523604047) (lf 8523604047)) (node (lf 8523849841) (lf 675616914483101708) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 8560117990604973473806) (lf 1006706695)) (node (lf 103915460010125) (lf 783712100156669976) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 7896125297933001785398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161865) (lf 137999850012710) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961448981879698046982) (lf 3342701) (lf 738672807629848598) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 9297933718055750565916) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 138551887888456) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192058031) (lf 138005084799056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488019) (lf 1080971123422527516) (lf 1044925280483409956) (lf 100615985488019)) (node (lf 1466539) (lf 8855392005370522796062) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 137997836648456) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 7969822176946659196936) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 417827) (lf 139651063988288) (lf 972886377069330500) (lf 417827)) (node (lf 98530627489893313900199942) (lf 9371765740242601426990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958095064) (lf 1130534357884059662) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 9076536751577721241612) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 1098956382189256718) (lf 13355835527)) (node (lf 34637770711055) (lf 95662746484760) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 1144024264971190336) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 101165472284728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155209) (lf 3391869) (lf 891795194289618966) (lf 1155209)) (node (lf 93696104730989123407855638) (lf 1144000075715313692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1080981565829988430) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584211025) (lf 1108015261108060268) (lf 7584211025) (lf 7584211025))) (node (node (lf 48929945346057) (lf 13087522846) (lf 8560118003799113007142) (lf 48929945346057)) (node (lf 8389107757) (lf 9297942734051098345516) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1130538755527983112) (lf 1663131) (lf 1663131)) (node (lf 1112522164304265398) (lf 8781541966586139164680) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368103) (lf 954875276826345507) (lf 1071984262045827140) (lf 1368103)) (node (lf 57729259987013) (lf 112161863598126) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 1062934734143586324) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 972854491232108556) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 6051198666989325418510) (lf 1597573)) (node (lf 7046750217) (lf 1080980471888609364) (lf 1071984262045827152) (lf 7046750217)) (node (lf 119310502125705) (lf 98961281515572) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 1071941933532561430) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3211609) (lf 747678907372978196) (lf 13624270987)) (node (lf 925741) (lf 963880277192015896) (lf 925741) (lf 925741)) (node (lf 1728595) (lf 1135024762163740736) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 129752774836292) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 4496818200) (lf 747687703466000420) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8855211861385427648542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 131956428636256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 6789077433839769534472) (lf 7986913395) (lf 7986913395))) (node (node (lf 51129237020685) (lf 11677491246) (lf 8560262118987189125158) (lf 51129237020685)) (node (lf 12819292319) (lf 7822338316140471222316) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 1130531059214909452) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 8707502790911056789516) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 8707601871202370748430) (lf 2483134469)) (node (lf 11745452171) (lf 15033983072) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 131953475846196) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472325) (lf 3195235) (lf 7969885233938512265236) (lf 13758472325)) (node (lf 64324987297813) (lf 15033171992) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 9371864833728054919240) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 1130534361642156102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17044108140563) (lf 139646432993304) (lf 1062939679261229092) (lf 17044108140563)) (node (lf 1007677) (lf 954849988058808350) (lf 1007677) (lf 1007677)) (node (lf 12691792317210304249880) (lf 698136016694919176) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139104664461525) (lf 6789149491433807593480) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 116553870237760) (lf 9076689898154307928120) (lf 10551960982613777399822)) (node (lf 55531042086981) (lf 117659287601196) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114603743) (lf 85221681168398) (lf 17114603743) (lf 17114603743)) (node (lf 8523751489) (lf 8559964867118130970636) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 78070694838286) (lf 1543626759)) (node (lf 1062952877763674276) (lf 10469212184) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129757137707210) (lf 8855401025763917086774) (lf 129757137707210) (lf 129757137707210)) (node (lf 1080992019110461640) (lf 1130531060959739942) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961593105864873598982) (lf 3309935) (lf 747680006079299606) (lf 9961593105864873598982)) (node (lf 134702322458773) (lf 9371729701549977747484) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 7896161338824648720460) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788374758) (lf 1130533263338471512) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118208171532423) (lf 1134992876326379548) (lf 1107975676206120996) (lf 118208171532423)) (node (lf 2056363) (lf 117658348077086) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 137997836746760) (lf 1810643) (lf 1810643)) (node (lf 13798732086115580952630) (lf 891787497708224520) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1466531) (lf 109956397858883) (lf 1107994367903711300) (lf 1466531)) (node (lf 127008023060679) (lf 11677466670) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 747682760227078164) (lf 827427) (lf 827427)) (node (lf 3449251) (lf 7969741114352389636108) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 9076861011850404134926) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 1135002771930857496) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 1080976068271767616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 1130531062167699512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3422724115) (lf 3359103) (lf 1062931982679834646) (lf 3422724115)) (node (lf 101717107957911) (lf 7822338307344378200092) (lf 101717107957911) (lf 101717107957911)) (node (lf 103366625961301253300994070) (lf 1135039055815114830) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 630578719186059272) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48932092846101) (lf 918828887084204067) (lf 91264834371622) (lf 48932092846101)) (node (lf 16980091061) (lf 98967589650476) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 1130484879725854732) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 1044909887320621064) (lf 1040507) (lf 1040507))) (node (node (lf 127005875364007) (lf 13691805772) (lf 1044943972181082182) (lf 127005875364007)) (node (lf 44535120453641) (lf 11677581358) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 738675561106538518) (lf 1990891) (lf 1990891)) (node (lf 3326223) (lf 891789697402585100) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 6051207674188580175886) (lf 1597575)) (node (lf 3825508361) (lf 1135023662652096579) (lf 1108016358136594512) (lf 3825508361)) (node (lf 118760746303624) (lf 12080119860) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443547813) (lf 747687708499165220) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932939) (lf 3391835) (lf 828743700665794580) (lf 42333143932939)) (node (lf 1466419) (lf 954875276826345496) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 1135030259721961536) (lf 7718232147) (lf 7718232147)) (node (lf 139104127590605) (lf 138005084799044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283283) (lf 112155286855704) (lf 8781397866791225835556) (lf 117110136283283)) (node (lf 4362543159) (lf 783713200876404766) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 139653010145376) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 7969669054559328321544) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020038606860) (lf 819754099167117364) (lf 101160439021624) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 112161729380396) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 69826975227967) (lf 6789068428839538032652) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 6789149494732342476814) (lf 4630814725)) (node (lf 3020251173) (lf 16912769148) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 918834384642506806) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 1107975678689460260) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 3211625) (lf 1062930883168305172) (lf 95118293049477)) (node (lf 101716973740197) (lf 17046683672) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1144024264971239496) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438094895) (lf 138003205521488) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650343447) (lf 85766403784732) (lf 891802891542118436) (lf 30238650343447)) (node (lf 1548467) (lf 1134993975837982750) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 1130485978969063432) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513980628) (lf 7969741112153366380552) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8191210140077751713934) (lf 131954482479168) (lf 1071957873766563896) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 138550008840236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587295) (lf 85221681266702) (lf 17114587295) (lf 17114587295)) (node (lf 8389402689) (lf 738667309266403340) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 1071934784022282254) (lf 4764917767)) (node (lf 1062952877763625100) (lf 918828887084204056) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464460) (lf 9298239977124063477814) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957033582792) (lf 1130534359494672422) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11745222791) (lf 3162487) (lf 8707610882799672016918) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 9297969746852769595420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 9371900864724097204300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144045712696983726) (lf 1130533264412213352) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963857191810515078) (lf 783713201077731358) (lf 8781695104366632828964) (lf 963857191810515078)) (node (lf 4362575925) (lf 138549069316126) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1130531058946473992) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 1062924286098440200) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 963880277192015939) (lf 130849266335812) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 7822320302841473335342) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942187) (lf 891797948303196180) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 828739301813977100) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899151881) (lf 3260753) (lf 7969669061156398088212) (lf 4899151881)) (node (lf 1071961176664260774) (lf 954862082686615576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 116553870327872) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630630988) (lf 1071957876786708536) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161191059) (lf 3277185) (lf 8707754997987748134934) (lf 14161191059)) (node (lf 101717107859607) (lf 7896161312436369653788) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 123159530176596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584161873) (lf 6124958618387998687240) (lf 7584161873) (lf 7584161873))) (node (node (lf 10330573028832560988180) (lf 963864884029186092) (lf 1071947978161815590) (lf 10330573028832560988180)) (node (lf 1564735) (lf 918828887084367916) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 1130494775330652172) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 1107960283043332104) (lf 2056427) (lf 2056427))) (node (node (lf 1035923583015338118) (lf 116561319460942) (lf 1107994367903793222) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 116559910174766) (lf 48933703852101) (lf 48933703852101)) (node (lf 8929278100447367282850) (lf 85222218039318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 8781541968785162420236) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p35563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5bc469808111c21f8a0d4c63d03514d0e38e835aa67b183c898475389ce1512098c131229d000e0b78631000504c60988615267a455c9a1863b0cb219748988707082a00cc8a9914d0f3208941079127222e4a840e98201219e0b94028816f09da02043a987e51092239a9a1c131227e1d6431e87fe916f23b445b85e2a67f22a44724759a67a455c31880550752185432c86e10e0e454c3cc8225041e449c88b92a103a608040ff90cf05ca098497f84f310c222a446b88e50d82177c3ac533d8c7208941079127222e0c0499147d18fa22152996c8eb11bd04c63ff933d265a4cfc8ab9131229a18ec1d7915103a608040ff822505ca0e5489392a105ea433c2768130a67f1ffc31d81a983a64cfc100413182de01447198e31074e00cc04087e10fbe23b4475884f0ff64c241df83c10296455422584af097203cc7e1908b008e0b440148131012206a41ad533f86024cfa9a0c75701014cb6996933ca67f0894893533da27e45441129127267a1ffe1079116800701541d484eb07a6216442f88eb11aa1f7c3ff8002a67b01541d481d30c7a4a8410081ff219e0c0417c915725fe216c42c88ed11d6213c3ef933c80070204001814aa67b01541d4930d0102059c8459329226238cc71883bf0866112c7e18047034604cc095923d0042030299dc6650d554ce613486c2a66f0c041005335874e00cc1e053338cca1b62998c7070c6e1b62997c80d10314b3611c835a8eaf4b3442747538eae176c3a9532d8c760ebc20a83e2a65718f49505329895e0f04898532791e222b42e453258c7a4c8e0e98200a6430ea431884e907a54c7e930885aa63b2124431531b801e006c26b931985a204ba98bc8a9105d4c4643093110ca14c562b08456a62717dc36f531191522312987c47122a54c360199130a61717dc39f5309874e183c25b83c08a3706943a145198a32157c28d530780ea49ea982c4a10a2d4c0e25c83c0a603181c89852ff8c6213cc1e941bd837a4b8297ec065010d0c56322806907c90c4e189834706294bee30b865ca5f3015c044800ca5ef033c97ac82d25e723843fa52f18a160f92977c013001e0572976c00f02bd0f7e1d783dea5d723543ff42e380de0f8a16fc2e3067e0b7a92fc07524bd4ba628483de82cb156c2aa83990f5105860b2801b02c10c9619287468ea3189430287170ca222f447588df0ea14b9e0e8804903c91d1e540832b183d1d0e07d81288d631d1c2f487428d5b1ac42f386aca5cb1c643a052e3872a0c32970c0fb02bd1dc633286ae8edb1db42f887708407191c101484391d2210a96fc3030a294b76251872291b723b446d52db83aa08cc01452d9803a17fa96bc63507a30ea41e852d5875201841e952d3854a0d6a968c1d30c8617fa282c1030a0a12b2967c64300ce07fa966c8ed0fc120d64708834910322a444052cba58221e2444c8e911114b262ff877d0e3e15c2963c6370cb14b160e4925b03b94b0e1d383be879b0ea41e652c191d6216295fc55d0ade116295ec51d0a894ae63be92b8a5770e9c3038401077d4ae638d8570a56f1cec3c852b581f604aa3d5c5bf073e1eaa959c59108b14ac63bd85bb0eca1ea2957c7a706020a12690c189071604fc0da4d1b83120e3c06681b69a331cdc39885fe994313e464fc7d71035326e68c8ca119361ebc64f4d199a42346c3d98d189a431edc3de8d208f27165c3c952ad8ef21e443c987190c3617fa096c12d002604ca955c00b000610fc05352a983a2011430f82cf03d51f2e00687cb0f914a9e335843087cf01cc1f3480791d2201a1f3c3af0a2219141f352a5873a1eb2951c6190cb54a860e982ff04014a7e1cc87a6a53b135c2a1529b855a0d6a94cc2a5061d4a5e07d81628f5b1dec3d65295894215c246ec8ed0ff1234647588d08fa31f4446e4dcd9b9e37342b8529391522152948c63b251d209e02582d7025d1f563ea88268133064404c43e1875e0f82947c3af07c54a0e320864904fd49ee1d79282902f49ec40b528d88ea4a2e3ec881ca5131dec3d552878cca1b5a942c77b0406190c32387aca50719241f152818c8e080293fc1d3040549f607d815ca4f723e4455411d82460474014527984620a0a93bc59109b949d61d783e6a4e70ebc32483e6a4e3074c3248202a4df2144936c8e10fd521c647c887091972384465526b8e321cfa934c58b08b1499e2c6926586ee498e3bc8792a4c323b4427525f8c92080292ec8cb11c22142448c8ab111b23e44464875901a22b23ecc7d910e91f5e3eb8890a4b721544548824a4b3213c4768896a4af20f4474880e8f4f1dec3d35255909e23b445f52538cca1aa2330c23104fd134626885708cbf197c2f28660a4a317c42fb86d6a49f17942f386d691e71f6c479476b8c7e1daa926c317069e0a1a925c1d503ae0d6a924c23104b5491e0618286a48b10b42b8480d91e22032921c37304a920ee478883aa4830ec41d98570a47f126427c523d854a22d6118837306b520a60c3858703391f763ee888d09f11b7647588288db71b6c2f786dc8f8f1f1c45a85e2a47703ec01452398942137a477c8f111dd48de47c8816903f22cc40f48f791f223da91ac37304ad48ce2d185a716991f6e3ed8812a46306242d38385036948be2158456a45b48b4671847d19e948b6242848b19a948ae33783550ae1) (ReplayFast.packedGroup 6 0x45469938886a29f191c99b4a7f8e02000a469c1c302c10f8e03a927286631e0c691413181ea05ac0a54003a29e04c431d83af00060fa419883e31e550cc61078330919320c42f1884911751a1603992f0899f133c2b84331a29e04c431d83af00060fa4198911687c701a41f1433180ea0f8a098c131009a44fc1d4914f06623cac032806700c6433c88b9031039618d434286370c72454c8ab827108e213cc17588d28d0b0cc47958a7f229e000c89f913107d2197430a915125f64554300865f0dc204c4031903100ce445c026878326b6099c31a81cb03e620ac47688c9267a0914225868494ff04c4198930f1e550cc6198913e94fb23b446448d383e61d4c1ea48018c1e12fc39746c1835a057a098d13f0d8204c23f8c8eb0fe11ffe47088d28d830ea400183e9229e1ffc3fc8087211601048988fc30d82188431e8637222e20048a94855848a182c2259344900303b4199903105ca11c440046c180060fa48a7865f0dc2197497d86010c2a45548a8824508961b0442a88a9119a1e0c34247ff86623caa098c131227d1fe60218086826304c49ac46c1a2621804360803d078504c6893800307d2453c3ff87f90c2e1854898915522a20fc479592fd0086010484582df1f861b0415a844b186204c461347ffa19e453c31e912700060fa41988f2b0cba4bec898861522aa454404380430082422c16f8fc30d820ad4225816914fe04c453e43318662000a3fcd14f0c7a000c1f4865c86630fc489841318b221182001c131000601a479580750ffd000e098914f227e4bd40018067222e018c8188267009a0194867863503960ea498d914d09d60f4c42d886111da22a442787f9105e07cc1728331056644c4994908b05a245549848039267b03bc7e1532981ea05ac25c803d02314c6e033911700c640c4133804d00ca433c31a81cb083603bc7e192f921164c6c8aa933d265207cc9adc2e506652e863c18ba0a5f303d401a92f88007453c0018130a61b1c643b440039e56000c3ff46c18c2e1b0489840039e5601c4867930d229a4bd489f800306654cfe238936711c9000e17283010006455a986c06d206201c486792f5227e013400e930d02ce422c98d935b066645541d482e50602455c31892ff0e2e4cfa9adc63d1c66139c0a184f30282455c180876f0eda07f42f486590da2454c3d5847116594c3697a930d00e2433c89f804d075202043f2884910c64bfc8ab931d86020cca97ad2f5261f019c9ac52f5a24e08947954a6b8c2a199438386aa91cb18b423883d08a6b17dc36c41a9874e05dc29a413182623cac8a781a911370ebc31d841907c522660e9925e9003072c07780ed1f8640c4044826700b207cc272d2f501a51386270855709c914d625c803d0a6a225c44c88ed1152213c47283c10baa1d523f5c0f509720efe0a585351002212444d41a9a27e04c4795914f077e1fac53590cf2656445c0d4841b261d06a653590cf2656445c0d4930fa63a45320d4d32b222e021c898802b0c6a01840e5833301da0b94818826703e620c40d488490c02218c32e92d70c6e4c3a535c3a900be4d6c20d914d226205ac275908b01de3f0c01c80ed206202249b191170c6a4be413383d3026e29ac42e536380be0ea40e9863d04020c048ab92ff10b623b44279309269245523f5d14f02623cac89f83bf0fd6106c8a693632656445c98ec06101da40c4133931d06654d8e8a781311e5644fc1df87eb226203bc7e18039083645341d490cf00be13ac9b1863507a6218442e88a911c220bc3fa86350396017c076903125f2022413380cf028a07ca9b1d13f229a433c275914f222e074c31e820106021464559531d8c6a072c172830303e6455c418931d264129ae47087f5019d1fae3f591170cbe4d6c867808700823f0c076903104ce29ac19982fb04fa0a14118870714ba09148a8535b8fd6445c0778fc3010e00ac021908b01ea03b481892f98c6a01840e583a90112099c97c87d30f9e1f2442488a911da218c41787f307a607cc0a380ce8fd70ea40e9863d2542080497d90cf05ca0c048aa805f22ae1c5c31884f3267e4bfa1dfd13f224e4d8c3f5841b229a44c40b890cf01de3f0c076903126b6022402d80390752074c31e820103fe0b94185826122ae18c4274932110b6218442e88ed1152238442788e50fea4c243aa80d322aa17542388617077e454c32c844b0e0e45423f5c08700823f0c9ad863d0fd6180432e53298c6a01841d4882b106223b4424884f10c60f4c2738545265200e4898536987a24d9e0699365a5e621729b1d127074a2a3a9b0c5e70db14d7e31c8658a6bb159c2b08512a6b7083488b5359a22e08348935357869e09f29aac6590bfe08e436582828fd744c401c863d0752197430a915108960efc42888e10fd60914054808926a703b48185351868209f29a7c03d097203d41e0814b109a1fee47587faa67f218499f8754a69b14349a5c30302c14d261688334a68f0c0c19942c185960b041ad53458cc61a0a98bc2d102594bc631d83af082a4bc23acc5f30bea00a23a9d31710c11b0625f915483530ea4415883111da2124427886307820f4c25787528263453c09887ff0c0217442e981d30c7a07fc32c865d04c21b840d49157044a449c95090cf00a244c4305803322a21d64383913f22a610543cc914d0d82)) (q (ReplayFast.packedGroup 6 0x58c0af81ad227e000c0209131008600ac4ea8a9513ae07046328af3254e0cac17f91251f7a448c842912900b64a8a953d28100b64a147dd91132106446c951c089182a04243e2884ca117422c892528580b638cc42e92f304ce035a940d1430422445293dc82d03e549c67dd843f222544fe03283e0a24f44fc893525f88160ffc89a5251a46e06d25becb7d11bd48ae31383d0a2af21f424951558c820f928a9d035080240b2635c6270e060f445bed2cb09252a667c68c6b0e0e069481b824516f9297652e87070e0a2a6215ac2df056a40ea60ac43f25750ad615a83a51829297652e8fc0a29b070c2a35131a26244fe1fa83eb226944c603283e1224f450c200912ea22f10fc81650cf887e44ba52ec1a5228a091452e508b844e450a056c0ad005140c692887689f8718dc9434f2b88d2119c81c48ff88da2fd247cc227041a446a478c64303fd23b6476914107d644ca476c3ff07e644ba272c4e503e523ae381914291d30b940b048e38c920f92470c63b07c923669209336829b01c40a648d580c64a3a45dc399255d22e60e9928491531dfc91548558dce2152453c3a925fd212e3bc92b6833b061c0ce41b1831206c20dbc189036d1e263ba878883bb07240ee419f830e067a0d0c187034106660c381988337061c0cd43bb874e0eea1dec3a707790f0e1d383c2837306240dc41b5831206d20d9c189036507ce0e581f287a70ea41e947a18eee1e821e7c3a9079d0f561d483d49093101493d48219096208240ac84b10291f4e42487d2906f212441b47f790921fda3f7c8490fdd1f9642487e48f9f22a43e74861915221823f6c8a90fd921b646c886c90672364419483d91d220f241cc8f110711f3647887cc90d323c4434484591f2211241fc8f9107d228e46a88fe91432354471487d91c221f23f4c8ed0fd10a8e47582a28f8b23ac3e245e39176178a44fc8b90bc5154e4538552913b22842a948479146154a422c89d0aa520e644f85528677211c19d47cd908a0cea151c839054500363e6800c8f8b1f1400647cf8f9e00323e9c7d3001938ce31a806108d20f42718c64107bd239602d88e485c70ebc1714d1b83a64b3a53fc77d25b914161d9850491bf018496b48b387624a9a3c9c7790f2522962d88d1a909f18f49514105831e0412391c77d0e4508ee0ea823a8f4b1dec3d247a98ef61ea20ffc1d303fd07f60e981fc88630ec421841ab831606aa0f6c1d103d907ae0e881ea83cf07440f341e983a207a20fdc1d303f519be3bf866e8f231de43c8478f8ef21e3a3c6c7790f190f961d783e48563075c15844ad876612b20f2c1d103c906fe0c681be8f2b1de43ca47fd80e24a023fac07126551eae1cc92b08a371dec3d544d980ea49c21e0c05b00c240a2100c34f06920c3a001c003227e080402d83c084bf00a42f981fe829b074c0b080e103f5000e0a6800326e24bd412f42d585aa146a0d3c1a709b24ad23f5c7f110990f069b19030877f174c361431581b200a212fc227224d09661728898829b05349b941a584b20d0412f414d9e564dc4033814d229a0c540d28200862b3cac0a6914d26e2019c867805f227e06963248417251d053679590cf029a015c9a9414d9e564dc403390cf034a05ac84587f907d205320d2d3711e56074c03382010c9207fc92f82f905ea0b941d7937922ae433c27680030c4a38c4719831507d244c41d386070fd6422c02183bf206203bc0d28fc304ee0d6c044803922a608dc37680290ca203cc1e043bf84020ebc795937100ce074c867800304f2036c8a980290dda03cc32883bf02951f2637186508bc3154c19d88b311490c5610083151e5601a400187f9211644c41d38607080a4d3a18ac3af062a3caa0a6c0032262181c1d3820103a63cac9b9925f05ca445c8a690cf26f2455c276862501de3f0c0768039206202240a6813714fe0f0645f88bd11da23ac3e488df001a17843aa414da22e45348678f2b040201a49b9816b211603bc7e1804301da40c404480390006181c1d381d30c9207fc130925f05ca4de48ab84ed019e1fcc3fa88ed11c2213c3fe83c126120534257915501e64c6218ac4e709da0c548ab53038112034a93dc03d2605445e7958201000649ec1089116a6df01a49b6c641251d49ee20b806924f54dae33286a6a6034c7c1e84201a6de080291ec395247908069b582009027204c19d88b39166211a13bc06703a64b3c321827504ee4dda100d117000644fc31393730402218445488c500064c0453f42019e564de48ab806703a6000c89f862707520f4c97f84e7219e0bfc10081fb0c864db48a95373a6e6449a9bcc067229d20c6424883094ff29fc328537784024dd617a835aa6e7089c0015301a602000a9b8d11726df0844001536d84c205840d680e120622394238885d25e6035a9b5c003227e0fbc898528183a60c2c940536381da3caa1dfc7fb1179069616581a5026604a425780f3077d216642c88eb0fbe059c040535b84c205840d680d6a6b3074c180864703f904ce16581a502654cf642c88eb0fbe02028a7c1d3229d4ba632292e8910f23c44435303874e181c981531b87524c6a99bd2b90ae2040c2565329874e0f02101c07103a60c2c1014f2b9e5608a40015327834604a297ac1d325e94c6e27583d2a61f4c1c18952f585fe497a978c06f24e9) (q (ReplayFast.packedGroup 6 0x225e21e92ba912b44cc20b912e8a6f00f425c8537112e225493092c113aa4ca288fc4b9077916e62dc85cea22f162c2e750d387320d6a846cc15006a421a716c58d0f19330e30186f7262132e630186f70ca12e46320927485ef0bdc0b14a9585a2136a549c3a7011210fc549884d07792a4e3f887c501a21b0607986c094bb162426e49dd834604b2246c58b08ad065e23692750c82447a07cc46d24ea19048af40f7800603dc0cb80f900ce238c246901f205e017c043802b0082010c8168f8d202e10fc4ee90350c7a2a4c0b492fb205640ec9bc860f097e40f41e1931f114d277602f92b109e640f48a7826c891b03e403388e3032e03dc001848d0c7a021c0ff802b0082010c130891b13ba11a4926908914ba05ac65c914093bb065c07c8067091a021c020863d0cba18540d28b91052a31923f5c0d30fd60ef248dd0cd21963ea4234805b011210fc476ce2d01a5123607c806711c6065c07b8003091a015c043802b0082010c48d8469152a27746619379211a23b47e3913522c610fc45387052596123a846d0d3222e45640b5908ca22f189c38183d110b62174930887d0926181c60a93290a5a3f12869d08702d644ca661d1291f7a4a9c89149dd844e05a4846491b80ae450c8978fc121120e9c60a843f011203d442688510fe21f14936891b13ba02a40a08289019d32e62a381c3198605045a14c67823e041260ac0391829123603388e3010e010495140f9832e03dc00180f91c5e123480f902f18ce3cac0778f8d222e32e4819865f0a8e1c1c2e69037034a11841228b8e997313ac6614a93952e2a4c27984eb207a40cc9a986150a8e17342304c67891a03e4717902f205203dc80f81970006237c42e887d01de3e3454a9117227e123c0a1829b18cd12360cb80f7091a32e486480ef1f76022402d800308d20ea48698a9499731234001846901ee065c7198863106245249428cb90c6a016c0a39126a2af183c99451499c662174979805b08d2099c0698089174303bc7d4448d800603dc0cb80f91c5e433488a80570396099c246924d0c6e2e8407791411f82297404492fb229244bc1d38039261221343f887c5219f04dc067448d81f238bc88a826701ee433402b8003032e2e8407791411f82022486780d30fe221e42e3848ca1a7444c93880390e0a42142478137028221ec4ee87ca81f3434c07c5153842240d2869c19701ee000c8a680ef21a611a494050d3a1a6015c940915722a6446c313870307a2217443e9271091d454e02b93711c664a14431813f22a5455e02b8a9709d6455c88d88ed2231455e54b805726e238cc9428863028e454e418912784ce07ca476c6270e060f442a3885d0b86455a0cbc8ed0006454c717819691db23b407b8003266e019c47191270c7a021c97d81ff0082098495b80570a8e197c32e85c30b9a1b8430a84610f1a4dcc1f584691f7e44dc04484450fed4dce7e090cf229245143c18ce6a24f4cdc03388e3224d4cde47680f7000645349b980ef256e015c5d083eb08d24cdc19982e51f7e022488984e58c6a099c2725337800623b48a6937301ee4adc5d083eb2226000c8a6820d266d003600680d29743015c0778003222a3f0413387050112151c32f85c30b9a433c3fb924d0c6e1c1c97d81a5228a1e348a48461048a2e823fbc7f701a54dce8a69127a24e000a9b8c6290c6a450a476c8ed00054d8e31b865ca6a718e432e47f789221fdc44150d3a1920844869534f978e051c5f05337a24a0fac891532b97e6051c5e453198abe173a97fc63926194b76155810491f323e4894821122214b5e25f8cb0a59f174496152b7a19a0fac865400da5e60032958c0390c4e305498f83d2a55f1374955c56708b14a9e01c8c150c4e4c02951cfa921a64334865862708d2016c01c93011829497e43e885091db23b403488e124be44cc2009158a4f73ea42758fc4a49b11b42349146a29b01a41f04e2f80d2238254cc5bf037d11ae2db85ce88cb38ac7178570856b0e5492640f78006019497e80130056010402180f708ca057c0b181ad05ca11ac8988f8d205a10fc15a83c1205244fc31a8f2b0c6e4bec81d860f2586213436e81f3051e0a4454c42b5a02e1fd431e902b25f60ad289fc3c12052237c31a885d10c621f4418848f052207ca898c46900b64a1484287fd0c7a07fc13080d70fe64bcc930885d07a21744318913d1f9e10fc961508580b611a47dd911324e202240688e2d8fe64bcc930885d1c534b0c4eac5d107a111ae97e801300ca057c0d6816308ca03dc4708043008200ac001902f1f8244bc8448089087e070c137863d03fe098423583bd109a21443f8926d01aa02a42368245228e451430a85418e0e196a235c4af097215048a0426fa05e3f0404482e5222a09bc02c82670606033c8a592f30c6649ea232c06501ee238497e8013000623b48a6815e84df44541069124832f40bc1f5902c81ef4bf40098065000644fc0af816313aa03dc17f8197206a09b6113902a832f11a484540f7835a010c020802b000603dc07cd035042240a207bc46908ca11ac8a18e291c5a3f048979089222a02241d38c150396016442688510f8a1fc493680f901ee4aac0678197032a09b413785e093ab000c97e8041226200ac4ea90351f1a40b421f8c1515e7214443e8703091d275603292fd0026) (ReplayFast.packedGroup 6 0xc5612781e4860b084491142d58c7a1864165d32303fe07ac91e81e884db0d2412d424d80d2226a0d6c04503c906a601c8089087e305493780a88267116c2ac8460826300f488f40f984f2190c93f40f781f60c5497040d784f223c206ac4d5099d002e02f931a8003000407c80f707d2000c841902f0016407c02f80d5206613ac06b9379207a229c42e885f10fa4bac09890391e561bcc55341319b5a36ac033864304ee4c8c17281310266405a0cbc0f3025104ce165833481af0004841902f0016407c06a903309d640ac0b88ab281ab000c07b80f90002420c817800b203e017c1f4841b206a40b406a902b26f240f427992b1032d035600080f70836089c81a400b8002420c8178dad1b5603e403380f707d2000c3fe80ef207a3e34318800b206613a406a863d0fea07fc991902d20560b941ca830500720214099903b0352405c06b82d509a104ce38b93090eaa228442940d5800203e43fe903d210640bc00180f7001640cc2748067206a1c0c06a8f2b0e2233ba06ac0d52069002e03383e9083640d4816800b1e560356321932305fe09b2005c0ef1f1a10fc5798c14800303e4099806701de18f40ff826101ee106420d83e90006174c234805b01aa06b40008fc5011210fc01c88ec8003019c31e81ff04c203bc23481ad00b64c8c172824d24f63ea41e7885b10ba217c93092f325d6034c098800100163e6c984814b1f9a05c49a48fbc849b016c23480890072034c48d92f309d621741e741ad80b6093446c9365079d03562e9805b000611a407c813300ce03bc31e81ff04c203dc20d83e90fea1ff406a8fc522ba0224318936881ab016c23488950a6e4b840d680d522624bcc01c885d26423f3a29bc05b08d21fac7de8f9b02ee171c29b47eb80b611a4044803901a61fac97984b910ba4c84848489580b63efc89e808926ce4c8206bc06703a6010c07d81bd25c206340e082830e860d041ab823705b600a41d880d68ba703e4099806701de03dc20c83e9000644bc7e0843f0ba6225492645d3883244bc0778fc1000610fc1f485d3112b09bc84691448c571c1424745d380ce03bc7e08003087e022431e81ff04c2451c2e990cd00ae034c3f888790de6123a2e9c0ef1f8200e421f87fd229618ac379848f10f621e493088d1256e4b0a126d13309d6432a099c0f901ee0fa4001889508d2016c474937901de04cc8b18fc70c6202241e8885d25e6034c1308d1b04d6457a099c003112a11a402d80f707d2189c1e8885d0ffe21f4979885b24c223a407c806701de0f14938824d25461c0c24985c30266150c25785d31a36098446c80d300024ca22e9c46900b6189c1e8885b24c2174c7df8fcb2652000484545d388d2016c31383d110b649840448c15211644e2099c62701de11a42e985d70c0a181c864913b1c4e38944ea913904ee010c26b8132849b0f1420e4091849a19a404847eb811210fc3f548e9800603dc1f48895254e44d402d8469257623a4980c039087e38a2965c839115938a6247887b10f249849608e28a5771c1400152a780b611a495352b78ba64322953c62707a24b0445e87030ca2181c1139122a117016c472826b26cd40c615282d891d7191c0ff489581f203dc1f48003254e147c20b88952062181c845937901de452c7e08625182a498445f88eb0ca1422e07b92a7082e422a953c0f721061072461c6510eaa228446148d9a1963efc02b930289a309d41ad41a7847217fa06bc1a709a2236206ac0d7000e0352926d27324994a0645f8650a4e30bfc9ad81faa2a70bfc0b05115a6220f42864c26b0d8542162f786a6a10703e40339272a06f19b4048c091047540c6818914308364502818c41708324562549c84924aa194207cc0f9205203dc54990330836454a549c0f92052000c07b8a93205e0f041f48705042240d481690311e56171c31a820d2056420c1e9885d10fa125421e908d206d420e27584e9203e4d1c81e50318b8e2df25d0c63f20612a4e20c9152832f03bc7c640f981ee0fa400180f908d2016c0cb8a932232106c88d862717420f42549c003032e03e402d846901ee0fa454990c909d60f3c5d0c85b10ba1fa4979887d01de444c7dd9271011200e424780a9051a034a549c3e900ca03bc7dd805b08d2444c9388039210a06b4970908309722a4c1de85dd26012a9e2e38492832f03e402d80f707d2000c7198863106218d413381f308d2217497980d7032e051c09f8aa6832f03e402d80f707d2000c7198863106218d4133846910ba4bcc0698089032e2e82474c0ef1f8d065e47480d681f303dc1f4800301f2445420c8069032e446c07791130e0649c47dd848f2113497c60a426f8c16022401c8245028b02a493792c281f3000c07b808301f24a0489783a708364504133805903960fa40778fc1011200e421f826f219a1c142e3849510f621e493087cb0fe21b7496180cf0ba205140f946c19572149c685426f9f8210fc01c8089074e09bc84484b9077a21343f887c50d82033a137d2e101f606b41378162a50b099c02c928481f30fa420c80ef00d20844133805901f244d47e39285811200e421f80d30fe61fc43f4887901520a5c2475149835a44fe2e181c6a24f493c96348e9835a23a40f9508d8c6e18543838658a10f185432c49d5a4c2016c1d490871f7e03d4044908d0f95)))) (q (q (ReplayFast.packedGroup 6 0x4e1e3358570a70b15ec866538382a2055c014535b8d32165c250853b26b6136c9178d18a703128429d84dca6ff0b5c0f6537d846e0a0a9bdc3b108ad4dde2bb9270a6e71a4c34385fea6e31ccc39c85fea6cf17c42f28744a6cb109420f863b24e94d6e32983d708394cf68ed8f7707e247da99dc3eb08063d2a99bc37d0f214c8624c852509894c7e08c8570a4f7166c93d41ed8c3e07b221ac551086a130a142c5bb0f510a06142834905014c6e34c8456a607126442252eb8da24ac2100c20104fd4aee30c81eca56f16dc958c39d25114a9e436881ca547191c0fe52a189520412942c5570a2d49fe30e81e8a4fb08fc15c48f38c3a079a420c7cd10820bb20d0d27d11e6068293ec67d0b061e2293dc37d24c549c62148450a4df186c99d524d83ea4b8a91dc75d0ec648a634b92278d1617fa8b1c58d06f616dc1cc92630f524a243479162a3e70dec8f95221816a4882911c231073a0a0a910c0af005148762b0845ca41310a422651f38b1a44f28e5c64303f9466e368839d04fe45960368282a2c718fc956515f83ea037c13e515d902a222a8abc61d03d5452e3d88cc688ef10a423b514780da00a2817c5e9205d44f634d9262a2771a7405e825aa27301cc93e5131a51611da47dc63f0ed113c632283de837303342d887770d7e11dc43988770fb220e441088fb037213c43d0511fa5721d12887c74f1a154336088819ca1970d3c12b50c9899a15c2863c3670afa028c08b81a0a123038414150838c7a07f283bc86d102140f630f81e6a07710c42b8503990da1142819c80d100940be2fb86a6a05b012c0f2502b8c32079a78ac07307c10176815805d00c2017c78a405da0563cec02e8f1aa0570144029805521b1407e30c9017808a07a2717c4191c5d4056035923a9f9f12642f04fcd9f9a0d6a07cc06d01f13e3626b88269f170e7c2df87a89de316dc3d44eef80de4db244ec2cd0259051625f91568263227409880d7028a466a06bc06d01ad05160a2820f1f1514d62f88534956b01240f4489d828a3e2c018889c9553012c7c64aa78e3a0ac248dc619258d23b60ff923d2645237603892a09167012c30f82d703d5143e554847d1569116e28792748233024c4594031a0ee23b4911921d00620464553916482333bc4777814505aa013e02480f08063116c8e587f5221e00c40a28f8b009e003c03a920907ee086c8b2891b0c323e340f58081218e0acc16787e101ea48a446e8119097e47ca300c23d0c0207a27e6c66d04753f2e2fb85e70e89141e28385010ae13ea616681289f37052c2739274806305147c5802b006200bc8b290c71f1b1864363c2cd03d51b1636285d90d8d3cae03992909b5b184c96148a1885619ba18ac2a5062104c691381451f160c5447692231b5a04c480a8049114104c647692230056003c0a28f8b041e089410d919b239645943fa804b221e47cc863805102ce02043f09261243a05147c588d902624822719c63b1c4f105432e4131a522487420a843f026248826d6caa722ca18641f481451f16083c8cd8af38c7a1972553c14504363e2a48dc1451f163bc4777861903d6246c887889d13ab01c416a491b828a3e2c0b6816723960b3486348ed828a08a47c548e98c9207fa46cc62d00aa00b4233933d07a10c560a28f8b062a228610d9164862b05147c5845b23960c5444ec20f2335116e0a282251f150c56913921d028a3e2c7788eef0452488c30c82d50fea07ac026807500da443c166920920ee431c1fb802f02ce4cf4472430585920c520a2c0ef243a4054182910f23e60e9c01c843f028a03b483b808900ae116c03480672412466c1f584692509116e182910f202a1fe404390c7008a03d48b281c904821f143f380a8828b05141f4841708364824911805f0e060844714919b08ce11a4033922701ae41da182d015060a472c0a2806523e6116c1f484170836482490e9223087e3054381885110fa0844247919b08ce11a417f922701f241da22dd2fd008a116c8b24305860a08348cd4305860a089c91147eb91122272230c61f03d50c167788eef0ba608648b241a9854a0e5418841458fd6488c46c846123e648840a29165008a3bc40d48eef060a466c44c80690c9207fc91e81e90c3e48a425b82cd25ea431c270910f02d62ac20d4c30523361fac9118461243a47cc034814522ca01147788eef03ca08f4450870d01ae41dc11391cb04ee093c0d4901491431fac91183052336228446cc22723950c163f5830491431184034814522ca01140f585e524ea47cc910861f245212dc0f284d10fd6488c90e87031de23bbc97a889903fe0bd417c823106b6093c80a843f19b2128426d889b8aaa145a44ac5e5251d217e022808690a70dcc92447eb849a1182268c0bd02651186268922308c205148b280450a6e08448cd453780ce021a268d209244213441f9921c89a3134490e814522ca1864230920901de14da2e9c04500ce0b5229bc469202a02248459363244d135630c81e888c348749048083028a45940228ef11dde107416a8619233607ac230820d239511868f983e9028a459491092a9059a48a4863860f007a118442692c11c6613460769076899f11a46354145a3e600fc309922101da03bc83b921d202a0ffc120843f01120512230c4b92651116e10e82050432488c8cd87f52395) (ReplayFast.packedGroup 6 0x195a845c63d0cb13a36025937e9bcf18dc36b4d69874a271a005c00b1ad235542008d4c9ad310249d1400b8452002a695c5f70d5d32de04484712115002e6998d4d001635646aa87010c0e305493088bf0ca2188431286271ada354428492748017002c1148d4c996301541e9400b8452002a5b9c18f0316012c095400b844e181c6998d49007208741088d411a8a002c42493091a7622cc6b4400ba29e35b4312851f0aca15ac4269261258222fc32886ed1aca190c46e8d3d0a2e002c93a8d50962b19949684a95831e062c2ae856b02562a54094485990b2229a565c1df04a92a7e28e84f314591d660c781910eb1297e3cc8cb692f70d541a58191031a18dc31e88d584fe039a466c6150aba15ac6588c2109c61cec97d88c78bde1aba3f6cc390f6630ea3eac17509722a7a22fc97b06860d5412d856f0aba1f546cc845f1d2e1fb46b08045272a231c0428eb11d8a10fc1f58b8e918f1f544bd87ed1ac2231c042936c918f1f544bd87ed1ac2011471d83550696081410e8e591dba18f40ff841911aa0a0a3f6c7d506860d5412d897b002a005c3f688a984523b723f6c21b1c7618642b783550696083c1128e591cf218f40ff87ed0bfe19bc06b93548fab25ec1a1835504b61f5445488cd162a02142b5855d008613742b7845f118e091452f844b172e2b2c6f38b7326da377a565c18b275e2b2a52fc56b0aba010c26e82451d1a4e645c78b970a5e297a58ac8cd06860d5412d897b11522c544634b9b811202a25b9c56f0aba0fb422f8b8e962b3564122834306aa096c2b785650aba11746aa84450b9e171c5cd48cd86860d5412d897b0faa22a4463802b0ade1574466845d1aaa03c46a68245088a063458a818b15961bf469581850322182c5b983e925862144936883501ce4edc5cb853f038d2dce5c78eef07d63542466c8c70ade157422f8b73274e010c6ee82452732087404288cd1d252dce2ae856f08be4eb2466c0450086233431b92fa919b062c56583430aba0d442b582e109c62dcc08b8b96918f15bc2ae8d33008a117c9ca88cc915349cc3ea93ab0452365431b8d9512f6005400b834306aa096c1a5820f043608946be8d7b118e07fc30c88a8a75706440c680e704f2083c6be529387e209ba939c24506860d5412d856f0aba117c466d399173d22a62fb935484df112c137483780f203c23f6c3510ad6453c9dc47d592f6005400b834306aa096c2b78565069615741a8856b11521f5413f93ab043608a411288c70fda38f477088371cfd231e1a8856b1af636546c088378c3218f48a793ba8fdb15742b7897b0aca15ac454835506961f5413f93ab043608a4112845f0dce0a0c0158015002e0d0c12d8245118e4ed49cc863d0aca15ac3f68e251cce3a1430c92f5229e49cc71985168fdb09140c68b1503162b2c37381850c16215446688cf0fda4a4c41b83c325864edc1f4928f1a594ed6749844b0e1a2e72463c8c71d26182c42a844b07e225de46692932585231e31683a9048a198c31e93b51c46399c30c860b10aa112c2ff88c712ee1c543e353b58c7a0d442b587f5229e4ed430c93bb8bfe4ee69c88722a76b15941e2856b0a3a38946fb8e3f089613cc5cc53aba76a34cc1228d2b06860d5412d897b06961f5414193ab0dce00ac2b78185031615740c6845f1a9a182c42a844b119a233c5658b150fda4a4c41b83c3276f1604061826101520a745ca808d070a0d8c2d881b71032203441c84b503394ed61aa834b0faa4ece0768282a75703b46b253a79a9a01147124ba385fe4bba3ead3a70faa2e8c6a0939d045207fc31e8e3697471f549d3939d043608740ff863d1ab91f569d387d51af608741028d95275235f23eac55d0ade25ec22f834306aa096c9d393ab272a1f54712844b16ce09a45d18e1e8fab087410287d508963a4c9d48e448fab081430680430dce198c015818b15961a0c46787d51746077452f81111bad4eae71e821d040a4eaa9d8c0e71b994ebe0898a5ea74f0d0c1aa825b0ade157422f93a71d3636749d6c44b048a2e7a9d5ce5d1dc24ea631e81fea74f15742b7845f12f601141a1835504b64e9c699820f1afa07fc31e82291b294e9e0c8818d048a4e9c2258b671746039c9d04ba396ce15941a581ff0c8e1eb45d186bf17294e9e6a6820f1c8a07fc31e93a584523a4a9d1c40f1d114e569d193951b314e8e12082451c754e869d0826b04ce39729d0c56f0aca15742b58daf04d237329cfc18f03224e7a9cbcd7d040a08446bd84d51b2925ee9cb834306aa096c0c7819112f6090c1228d7b273f07a40e885eb005125ee1a1835504b64e5c2ae856f08be4e644bcc18f032225e44bd8028a73b4e74102821b1a894e7670f820f1a814e6e9cd821d0422387a9cdce37040a39529cbc18f03224e5c0148e9706860d5412d81d11c763664120856f0aba117c9cd8978a72f0d0c1aa825b272e39649ce82051c754e762f581e8a72f15bc0c7855d0322074c01485eb08be4e5c6cc939d03d238ea9cece97048225ec9cdc43f1d894e5e2ae856f08be4e5c2ae856f08be090c4bd9399a732361421e8d8ca72f17ac9cb824512f64e6622584451d114e5e0f48d7aa72b090c6bd5393828206ca425c59306ee212a9c8c2cf03cd4e3e051819ea71b1a2434a85fea71711f42bb80a3033e41dc9bb53898efe)) (q (ReplayFast.packedGroup 6 0x11a46d545d587d612f67128db71c8a0904234826716d10efe0a583be896b090471243bf86860d540a4825508be15bc2ae845900a20d2c13e83bf096a4e84535939a82930144005845f0ade0d540c7834b0aba06440e8804508b21d640148149029609f41df84b527424ccc3708707097a39546d78e4507ea11a402d9300897b099c1088dc4896b26344c7843f08d236da1dfcd7d1ae206162348267131d052e076800a82930ebc0058d891d0a10fc07683af1c920d541a5827d1b76099c4c6410d83a2011401440519c9a002c0c7855d0ad606440288211040a083476080031cde07440228aa9255200a47448de31d9a138c25f899304ce02ae0768dbe80a701149cf405186aa0d2c076827c80170d541a58191031a014c055800b029204340288d551d4a4d5402a821b044a000c7378aa90fea453c7448de31c0e3b441f8885880a701446aa845f0016052408686150e0e083c8458e4c80a3052c9aa805100160524086845f030a0efc21f8d8900a6022a1dfce8508ce11a474d8db70cca1c1c31b86d904f20a8e1078e448117022c6c44185829605240c28d8907ee002c08682a30c5a36749d580f0854701541e8820f043608944318d7d1af636043f28aa90fea02046ba81671af106160a580510866002c0a4810d08be10fc74283f7030a29ac107821b044a39141518e24830b002c0a4810d00a210fc0a58e8507ee117c1aa834304aa0614383820f044a3914151ce6715521fd4151418588be002c0a4810d0c2a03c44bd865882970144699843f1a99014622f800b029204340288d331a9a42340a5400787d600e4247930110f6001c3f480a8829735441f58039032206346b286f308ce18b465b82591a6e21ec43c80e724c2234413083bf258502ae46a80f080a3052402883f708063a12028c45f00160524086861500a2362402a820f1afa422c9aa8d850dc21c1c714808b88ce3672029c469275635c2028c21b00a2002c0a4810d0ade0d541a185650aba15ac029825508ca4e7498487f5229e37dc28e8e3f09e64afc5cc405380a2117c0058149021a18540298e851a5a00b40c2820f044a3924735863d03fe4c8c3fa8aa9211609841728e031bbe1b84045405380a200b40058149021a0154029885b10ba218c93087e910fa1f945cd80ab0102083c112862b08ce02741de84af02262dcc0a5409d9d3602746db414b8296375c06b8da480a701440058149021a117c1128052813b035c722405380aa00b4029809d096a12f446f83d1259e391225ec46708d242342b783550aca0d2c2ae856b0322063413f93b0896b2aa402a802d0c2a061431e81ff26461fd4845826105ca1b8438382a32602119c0a58e171a62022a151ce9b1bba37fc0b388d8813b2aa402a88570fca020410782a30fea453c04e8dff114e3a82151c18f031a375c0b381751bf239449a6815f1cc6139c3188cb0813b015442b87e5010218543fa809d08ce422c38393af029502763828e2880a701540168e67041e390402987e110f6020404e885124da2e6c6d980d71cfe09663798467091d02760c78e67031a4b0c1de85d1095e32c45b984e71bb6057c0b38dfa80a749843f492c3173617446d983d101ae119c73f4051805a117c0058149021a18542b7855d047a090402887e10fbe1f8c93092c110fa0894029845914d64e7c025809d0de6123c2338e6b1d0a377c9c881451d71027674d814b1cfe05149c88ef280a715bc2b2855d0ad611947118055273a1fd48a78df7114e38fa028c00b0292043404e805500a601447248e030fea0894735409d848200b40058149021a02041078225013a39247158e6b0fea2aa470181671bbd027614b8295044a0ea412c848f10f24b041e8862d013909661d48297052a0894233809d848208f40058149021a117c2b7855d08b229ac74d809d029738f473f8aa91be5027611e802d0316059c0a5841f15c2063c0c6809d022604241de884d0f8a27bc4f9853b0e0e057c70b414b820e062c578811302222332086c56f031e062c2ae8191031a36546ae8ec11d5a00b41fb83a900aa052c12c82411c6e074422c84211d262bc44e889d3013a00a40258deb021a1f84040820f044a059c72a93951ce9043693087cb021a0ef212ccd951aba3b04756814b00aa0fdc016856f031e062c2ae8191043638dc0e8845908423a4c5788b8f13a600a402581df1bd63084088811701021d5c1de414b887e3a4a0a4c00b276e3b046ae8191031e0ebc3ea81d3005200ac3248e930806086c71b804b1bd6052470782590119052697a93a2811b014407a816701021f7c3fd8f9a8117014407a816701021f843ef87e324c21fa43fd883525860ef405480ab0296052414e85d50bae12f425a8117011a022c0ca85ad070a0a8c2f053b7a52210549dac55d0aca173c9d3c18b031a071a69dc2550d591f563ea8d451aaa34cc9d3845f0c2a15bc1aa834b0aba15ac106939d1a922aa471984591a9a34ec26e8d59087e12e4846827f1aca09a45f447d588be4e9c30a856f0aba15ac1078225273a35f47268e41155238cc22c8e4509ba375c728843f0fa94ebe0b38e16a75b39347228e1f087e09045c753a7801635741078e549f53063c0c5804b1f514e8e1128e74a72b2e8c707537f9afa39747248cb71b5d4d5601680331b094c2610d82251c4549ce30a86ab0bde) (q (ReplayFast.packedGroup 6 0xebc75880311cb20d541a58dc904fa0612086c10d1152384a086c4bd1d6204340188e59026a117c3ea8dc8915300c472c806511b11f561aa834b018611a4133807704fa020c5ee44bd8062396403488d8821b12f408680691151043622e8d99009207440c7819111aa00a2018c0310faa3584033810d11ab0ebc454ce9707d63ac23eac7d5006311746cc80490062013403380711c2622a430c81eb1ac23a5c46a82251cf123560198aa9059e37bc775816726820512454c8a91ac100c622e8d99009207440c7819100520ebc758845f1b9211a44ec8191031e074422e8d99009200a41d78eb11b9211a40778d61044a39e48a7803111aa1fd421048d5875e3ac42b2856b0a3a384c2798a0288bf11740758d9888bb026c22e8dc911aa117c46cc20f1ac1235672c806d001512f63ea8d6088bf11746e4809b097904360c781910219117604d88d51ac211742348eb100d2117a22ec8d91cb2030c2b7855d013611741aa834303160d2c12d827d04ce2b4c5f380a316d1236646a8d610136019c22f48d58186026c41b47d588063a5a04ec09d003a1b841aa83430696002c12d800f009a03c49d3806700d2170c13e856f0aba11743ea8ec51b1a36fc726824504ce4e645b347d5a72e062c3ea8dc91cb23ac4044826708d21fdc5b480a315a51f56222824516fe0a3c5b347598b6606da04ec01d06aa0d0c25e825b013912f6031845e813b0074029809d0979178692f92c28a83194492a8c14803b17843ea800b00d601b41a58351003a0fa43ac401d8faa1784005806d00de018c029806b003a007c2a048d18aca218e1a592888a8315042b28355069609fc2ea88590ca64a2443188cd051e3212466c20f1c9a119c724486398220d0c2ae8bd70f66303c343879126e20cd22a0c56506aa0d2c13f83510ad60634388861526a64a2418b851d0a8221644318b21178e2f849a7874f1c39218e35f828f18c921661078e5c8ff71f7c23684691d691f8603a88e88fbf15bc2b2855d0ad636fc6e684671b751f5600587d500ce03c23eac0f1001601942f0834b06a2020c3acc7110c2a1d5e9a98317066517861aa834b0e0e002c02685e101e24e9c03380690b8609f42ae856b27364aa47d484e30c56052e0a58e4904223ab2315cdc5042236ba0a5c62b1d8211a40a5462b8422133c726414b8316052c6f58a6f15a6044c5f844cf87ea133a2f0c00b0e0e01b403180530bab083c1148e548a832f941478c6e897b002c10782291caa365476e806d00ea4e946e292931d590276005800f013a0efe03680f084b30894720405386860d54029825b1a663584122856f0aba355422e8445173d027626a939c80a7027402986f11ac9014e12c800b00a60efc69b409d84b2002c0298d3700de01b403586151a8a354400783550aca0d2c9ce81e9211a359413f8269013a18e49a9865907d21a6c6aa928908ce2fec5be87b117f10efe31b83be8783185431b8540877f1c1c33280df0db1096600580531a6e01b46a282111ab9027669e8d451aa215941a583510ad635b418b851d09e60bac5e5408b88762112029c0c301e1014630a865a8017117c029808b00164234760400b801601440e9808b1d12014c321845f031e15942ae856b0322027430e804503d600a41d78ea5044e39bc8a788dd25520b347688e070a3a3b346f184e309e612fc67e409d8156022e12c83bf01160fd42008e8481170efc12c805100a6190c0ff826101161acc0f783c11d0a0274313805b011211a49b443c184b21c0c045818b031a10fc60a885110fa44fc24a43bf80a2002c0e980530c86063c0c883af077e00a212cc45f00a215bc2ae800b03a61164029908d01ae022c1aa818f06860644749843f04b20ebc014804504aa38dc1208b9e84b33714749818f03223ab41f5846913da18ac657408b80a6117c045908d1b29022e028805301ae35c400581d31b0a063c0c58191031a1004045804500520ebc6c4846900b644fc635408b843a35ea029c5e1001601440e9818f0322014c760808b075e00a402280ab843a000a045c5e100a63b04764800b1d12363475283ef196e02aa029c00b00a20d541a58053008a1d642ea4053801601442f080530ade15740e9845908be0d541a1825504b2022c32483bf810a4a3a045c56f0aba11640458b95077e10fc3ab43bf9d260874712408b81160efc21f8085171e0fac2008eac877f3a142338e9a84b3063c0c880290bd617e438886aa80a708f402984bd078209642008d95048238da12cc5650ad609641df86490eae090471b82271c464bd48a79275251e105c28b4259878209643abcd7b043a3652315c08500510966120843f1c6e38f484482588bc3002c0288355069618f42ead3b303fd12f66c684b58482000a1e0c4b51b09001e21f8006877f15bc2b2855d0ad636241208464829737141338e5482931994998405180a205240a583e9273615bc2b2855d0ad64a441df414b82960d54028834302920954005856f0aca15742b5845927360f0420c83bf877e39221e0d39b0ade15942ae856b25224eb41dfc20508c9052e0a4814a80a30524028814b9afa08146bd405186960d540a5827d0ade0efc1a1814904aa0144005855d0baa116425e843f0bc20f041208085171d0f0670f83c11b5618d4234808904ce4da22f0c18f032200a44bc89eb0482) (ReplayFast.packedGroup 6 0x7a26c4c2a7005136161b988b524960aa42ff4d818b222f7426d4d7d91de1e226bdc6d10e2131ae3b18c6a9af30dd40c582a5073a1dec3b1875d034f492c0d3835a9ae3012426a4d6d80da453a6b2c06d26453586154835a9ab317a42f2876e9aa30d6c92582350bfd35160f081a49a8300840b14d3d8e3e17fa69bc425083a01a493a41fb80ce07ea04ac095047534ce0ef81a49a630afc1ad4d2d8f7a345a658c5bf073e1eb2650c125035531be36a85fe98d71d742ff4c658946136a610c385036d2fee09f81b097f31b4c4504bf1872e0d6a5f3c2350cdd2f96410898e97c3051c2d681b497bb159c22b4bc783d2011421247278e4e22da5c7c37303c22df6118825696e71b2c36785fe8a9b0fac98044e580c2139221ac54d08692da61b6938a96cf016c99f49d18b4227423e4c6230f912c8e23e9376964316b49c94af186d2433217bc10105ed2a561b68a9492f70dc44bd4ad3807e36b2556c61f2721051601e814488b7190422d4aa780ca4b8254cc61903d50c160248304914f0ebc97446c380be229a163c4710dce18b413586630d8503f616380fc952f166c99b48e380ea238a54ac585271d048e09181aa950b15fc0898371033929c62db83990f5129be09f923094071b4428d49f39b2636442b849ef994206d24f5c349067a095a4e9c5ad028206d24e8c521247d263e214857d0aa5023e13f8283011e451a4c6c37321960b6a4bdc587033d25e6352879291d30e7436887a691bf16c43d487a506fe1acc89881b686730e7c54c42f38c362c52178c2f306720bc246cc5b1251a06ca07ec0fd154d1f2630187c891ab019494b48cd9dfe081477e48a98282050c59843bf831e06441df48598cca190436b480180d6039a2eec3a5137d1176074845c8bab185432e456b88e23a92232c01f25b1117e075800a88bb0a0c0ff43bf83a20124014410d9c9a099c6df40538062007402985d5021a06140058075005b0074029810d030a002c12c85d500da01c41aa8565069615ac1148ead1c1e37141df802d10020a0c770851d1dce09ac22e43bf9d5a11a4760410d8452086c71b4053803a02740298d5d030a08746a0402d8cca00741a8856b0baa190c12c88dd0452086c7568dc51c1e38dc1d480550c3a06140058d95003e003c016808925a207ac16682cf1bd61c8c07a935904c2034c3f992f30f9621742ee810d1d25096611493a2803b117c0c2800b013a014c00e83bf04b10076232861508be061400e935e88cb216422f81850016003c26a861503d6007c04e805303a20d442b588a9044a083c7418e63059e18f4391846490b3027422f818500a6002c038807300d6423442c88cd00fe236446a820f1c9123661078dae91ab002c035834b00e20d5413e8471274229ba466c20f26fd119630a84649153117c0c2809d00a60d2c1a888a90c7a0c5c1998258915322a49da4259841e0962454c45f030a002c00784d50c2a07ac00f809d00a615941a5835111520c4446a908d0cba4a2442c84150f32233467d48d586aa0d2c03681fd211a0a0a454c1d10c2a0d442b582cf0e4611969138658830b01240c2445f8c2a02742b2834b0ad64e742328d41043235243fa8d3d211a359440092891aaa35b43cc845f1c66354428e88a888bf35b469e85650ad6145c22f8d5888cb02749ce821b26121fd46fb86150aca0d2c2b5908d100238f49448e3f0f321194719851708be38d2232ce3f000638f46fb856f0aca15742b5851d08ca22a6279846719e520061aa834b26b245948a7445f89da1e6468942e788be0b9c6ae47d58fa2200222fc45f1caa082471b445f842e088c70f42e79a8a082c6a041858c3a094c0f4409d813a019422f409d91aa0614454809d05ce106c3fc806300d20f0407788d91cde36cc7208e6b1cce0fac3ea42e78086027446f808700c601a41738e731cde36cc7208e6b07e61f5246fc08308bd061646a809d097a061420d808700c6019c03483c101de23646ed8e6f1b6639047358d811cce0fac97c8dfa91b3237c1068e4d1c8a0fac9bf4185813a23644748419115225e4106818491d3027446c82e78aca0d2c1a8856b01de002c0338069061a145446f88e905ce25e61068df891d3083472848df841a3922173c17109d62a1454b82e707e6393246cc8a91bf6376c739816b06aa15941a5856b1c8203bc076827d001636cc13380690a2a39ac2758a7091ab235404e8e751152083472a48d5813a22a411382111c8122a6033845e8eaf09c4238932b164502761aa834b0aba15ac04e845f00c6019c034806504fa37e46d38e03042208141338e0f1bee423455492a91c2e375470d84e308e237fc315c4bf17e1027604e84bd801e0104005409d813a04d41a5835108be018c03380692736185425e841b0ead12f609a85650ad6145454a8185040a000222fc0ef001511762798bf2813b18740f5809d03d1052e31f86d8813b094c00582cd255215742b584e30296020c04e414b801601a4033806306960d5413e800b009a18ac9d385c30295027604e865e830b15ac2ae84dd0aca04d428a8e511c9239146eb84eb097205ac556403180623b12086c3f107a100c60188e3b08ba36642b7855d08ae043410d8d60821b0d541a1818b0322010412b80c0806311746cc80311cb2043407488d8821b11746cc81910092063c08681d10052))))) (q (q (q (ReplayFast.packedGroup 6 0x10248ec4bf1831a2fc29f4c69b252d352e6a58225045239da9f3c363033d4f869f091e507e248029f2c1d504ad4f8e1f78f68a7c30ff420491cea7bf187435753dd84860904802530b8c364c2c35753db8c2e186416d4c8f8af215d46474e5d86e639729eccd130a42341a9ebcef91ef2112c7ac53d586ee4dc43ca4e419c824f5410882271e6d4f567208f41041a3d429e9c12b244d388e1538e229a5717a46954e2386a60aa47114f2da7a63cfc1028f2ca7a7086c1079118a7970b349e553d1816e00a29e7c2a507320c32633c2a718cd4f3630e9016918f179446353cb859e138a864c73514fd134e26990c8a7930b7c16e837303d135461b98d509b9337248de53c798f22e2454a8aeaa78b0e643d650d3868e0cf4170428996220a22567c36306c20d945674d31902e06d2110c2c91a61087e3bd82a521a5081e10393c3043e082c1118220a787081c11582150441087e79282172221081e9e193c5040e087c11053c5a2de08247a853c3a252446c1098f2ea7834edc559852115614efe1a7834105c14ee69dc8c94a49701ac0368e3c98f715e42bb8c7a9b13492c6c4835aa77b17c42f2873e963f29642968b5085132c7c1448b12a7772a3c2968c8ca77314846464b11851e0a545884db385ba1c647608db2a76f149c2968cfca763168427a53af8a4e32526a0c0191a81048e1cf81228203063408081bea4df2a5c937927aa75b23cc9738132a757164c68c8790a74f050476689d2a74b1d2435987a4a747062c2cd88b8a73f0e2c9cf52538c2a494a81ec61f0e810406080835a9f9b00841558fcc9dcf0e7c0c5877b06fa3b9a184c303065d04061848100856307ac00d85e9056134f69208d3d0ae13b7681e88f30f19048e0c6877b24963b72080c1010e420ac205fc59506f202fc091525784163dda758c5bd26090e361c685b3027e3ac40da42ed8542495a15dc819020e0aea131c26305d94b2632292c8a7430454990539f9036210c707c2a1063a383a9cdc07903014c4e2f89312857720ec15d5399863a0aea9cbc37b06b54e5612a866527271874353525786d2495c9845391812e10c272ac39f0ef606349258e5524c54e3e18e82ee9cab1a3c72a538b8b22138a15cc36902220ae4578537fa6021e3a9bbc3950cc112ae2558722a6d312ac082536186f625e292bc11724ad4d6634c878c9bff0e646ff53558c7617fa744c3971d113b16762880ea69f0954998c61d26614d060fa827ca67f0aac1ad533780922a62998c04503d54cae30c81a49acb18f46b2530986d2160408b819c97c30e2c5f042b9901e20f415c5257a4ae0aea71bc58706e238dc4bd530184b6095c97cc04908c14ba6024804705b1347e68f874f1a1131be3698c6ea5b3055419c52cf801e04aa966c2dd00960b6a95fc5b3072606d294bc3770e76164c3ca475987261d62569c3e915a54a562f88658a5270f5c211525d8c32185c16f524f8bee17bc3b7524d8a76128493b46a98c361aa20f1c1e305bd48fe0ea81d304fd48c60fa924d00d60a02913c2d91d8207a28b2d24f03d1451e3bf92cca19b164426d50cb8c2a1964844c5ef0d5140ce0aa814f005135863be8d609f370a0c13e8ef38c864c8a696cd2d19393bae2c892949d733ae468e4ee7a4963b862cd818b24f63954332851a9dbb165c3c9868d1ca93ae675c8d1e9da312a42b84dfd9bfa1f32766c81b1d8b201c0bf4ec185b2187c16e4eb98f6632725f8c2a517e127be2d6852513dd3ad62c186750f113ac640d880702f523f647e87a09d5b15442264ea5808604aa750c6690d553a6e2cb86990f293a5e035815c9d2716f40df4e839d0632723eec80b02861f72744c5bd02b206fa71bc8151c6d088679b8f2304423d026f7c6c91bdd204e11788129d0b15a42ad84dc9d0737dc68f4e7f8b7e4902715c6371c5539e681981829ccf16047334e758ca61c32739c8cb118139ae2c083631ccf044c0ce4e6380c6019c13e4e5d869e0b1412b4e5984960b6a72ac7791f16146c2df863f117137ee6fd8c9c9c6b0dcc15f8e349ca3044c9904e498be617e436b4e1d86e6077c70e4e4586e61ce4350878e9c830894114820f22dd38ee1068f389abb38ec40d482986e220a24f7c49913dd35262dd92b084b309646ae82271a9138fe1f78f669c7b0a941864e3b900e060271bc8f50f1138d6125835a9a97352c1138d5e9c6701940ae4e2b8c721eb2712c34f04a9388e25685709c3f20fc4054e1d808209524c6c1e11319386e03388ea9c2f019c9914d85873a36125c7c697171d384e292923e9c1f04fc1774ca18b2a3282701c5b31a41066608381989a5b34b468e40f98b7e0e7c07c4dff8eca1eb26fdc32b156d37e61bb8dd48333026c0cc4df78f6e345a6f7c689114137ae36a92a49b0b1b543698d849bb71a740d24dd78d3649ea45cd241255903e645c80f91961375634c87929b9b075c6c44dc98896467a6e2c67110a536fe3bf823506b503960c782a71169038e07280e29b771c5c3ea4db780e207fa67fc52519fd36ce39f82dc82434974341411b823604840144daf8e7e0b7a6d6c5b11a4136ae2c8845685870dcc1a782c304a922e610188b900da0ce26d3c5e526c103e607c88b900e206fa6cec34f06820d540d34d99869e0d0416d40e381c600a26cac2a90e451f563ea81449b230b6c16e8d8d8096) (ReplayFast.packedGroup 6 0xf401c8d7725961b1c1138d82891f119c138887b091d1c2644a80630e120b1e233877f0efa074430c87ff0c32119c3bf87790c7a0b1c3538bf5118b0d5c1a6827f11892fd621e86e519a5231672d86f304d22fd2163c2710ca632f2031c89504e21dfc3be87790ef6074474580631d2a18641638e990d4e1c1c74e8467141217fc31c8653197e3a8a163c0631d2a3a2c3bf877b058e1b843728de71d390b1e7458e471d3a119c7238e9d0c5a0b1c0318e950c323a2c44a82710efe1df40e883cf118a111446b8d8710c20f4402a93389c8f0b1c33880631d2a18643bf83570efa0d140e886370bfe005c0f4825b01ae391c107933981d2353a462c0631d2a18640e888c50c4218dc31e8e9d1c8e198c99c48c58efe1df43ffca090bfd0f3e6698caf13da194c2ff42c780c63a5430c8e8b04e207446dc8469079e0b1c42e43cf80b61df43bd83d1079e188431884e70ed23a8a163c4690efe1df43bc877b10fa1ffc24982c71d3a18dc2ff814d941a1ec450840639d1609c431380631b7248ac43088c504e2089c11487031cd2353c95494370ca1018ea1d86271d1609c4113822904221c0c7348d4f1c8e018c954914f286e3a8c32888bd25820f3436184e71c020bfc0a64cbf8f3232faa1dce8b08ce11a474e8db901ae4f2e1088e46a457016c234922aa66b1df43bc873ea5971dfc3be877903a2061430e8d970bfe194c35352c98efe1df43bc81d10c3217fc31c86530d4e04c295ec6070c1e3b92732c2cd1cc9445601c94429d5703bc6cd4e65a05a04b405c83589c8712643f593209be310f421f8df1030a35da702c2291ac5224644885c89a7f1bd4328472b8c0e1c5c32888bf24c2236c99a932907761caca288d62979f4c443614bcb8f063b92464cdcb1d32016c30391148d8f012c36342e988524b2a138c2e904e223241fb83f11d1523266ab83eb1a9d09c617482711aa63a1c2018ea8912b15b42ad8459030a115a174c271008a0ba454c8895287a3aba44ac2e9008a2a64138943d1a7d0ba65e7806304e20194033801f07d21dfc1ab877d069a0d4c0e8827d287a0ba47548dbd1c96381475782670c324d4c2ff83171d7a18dc175943b1d6d0ba65e78271287a2254032806700c6007c1f4877f0efa158c2ad856903a234fc30c85ff11924f2c17448c98bca4d4c95e42e98bca50f41a6835704fa158c0df83e906a615a418688c907d63a5470093530c6e147417447578422393a174c2e91b6208346da42e98eae390c7328e5f09e60ba41358bca8eaf1d5c1068e809a7f3a541f58ec2979f0fa442f48c99ce208347274895912a232475583eb1d7d23261ff83ed1d5122567438e8b07e63a421acc357068a07940f5861d04b509c61f4827127fe0d62138c27126aa3a54138840f1d15178e33186e30d050d666a78271875e1dfc1ab856d0efa0d642b1834d0ab61dec1a981d1074e512430384090bc61c9c96485ff0c42190444a804d00e601bc03483dd1a7e0c5c1438d391a8e35bc6b382eb04e2072c5e58bc9179e07cc35d874b11912256a24840907d2100442f8d568bc75124202840907d2187c30e85e50c0e0e9c1718895009a01cc03a80691a7e351c6ad8d631ad634e431494471ace198c13885e3289a35ba2f1c1cb0e2e0bac2f1883103e551269aa94491abe0fa49ffc06910bd4d560e8861926a91c9e3bf877d075e4ffa33fca7d0e4e19faa28c673000a22daa26c77d0ef65132a27c3ef0289513632285090ed14cd630384092669512e40a819aa07b1df43bc82cf207951262018ec2a88f1dfc1ab834d0ef61904777827d0dbd5116625832118d94d563bf877d075e4d52a21c44b258551061908ca29e2b142c78a543f977a302c1458ca2a87b50f474384011d5150f61f783f51d1550ee2368bc8a873190436f46098c1212dc21e83baa86f181c3028e9e8bc310f430585e109293f161218fc4a86b017c27983d4a557164495584e2a867044c7628e669b0b1dec6c25431827e348418e8ecca58b184c962403b807618440ee52f9859e4be2a17c373116a36fc36c542d80ca1fe296ac0bb026525de31a92d490ab112c01c897710a950ae01f81dca853162498c84daa59f03bc09952c5a58a0f0a0ffc06703fd3e1600d92ce9f073e0c3c18f84a84f066ca12c8750b91508e2c593150b9d45462ba85a122a24c82a10c58f035548e62c485392471507e414932f03695076578932f13a5506e1ce87a6a83318ec1ef48a18d1a2282a0bc0cd226150561b4819ca70b01b49d44ee186fa3b826fbc7b91bed133e02d84ce97170d8c5c54bf984722fe2255c36927090abe15784aa88b701cc22d523f86aa014c338834304b50236017808c811f48fc04741b9872606e2714c3eb1c5103de03580f6a813502440c5413843a5046102918e931b185c4c6540f8a1650027c0cf5b08023e02a06c36d033d502e113822504323cbaa04c80d27cd501e19e831097170db45c554058032003c060425f83a6097a71dce3b22ce083c7a44e3b844a38eaa01c38513a5500603983e4a7ff19242ff53fd957e4fee2988cd0a7f31ff428953f7844608248c753f58456084c8cb53e3a7c23d6c9f18f80a7e70ddc3ca53f1868e0cf416d40ff81fe04aa9f7c20504363cf29f2c1d127c92e2e1b88b8a99430dd46504c67894a319a864c2a921914fb610d8002a7d7)) (q (ReplayFast.packedGroup 6 0x12dc66c41cd84e2225465986b3069a07443938bc71cae19841348bec829b188431b86390c7a3adc75e8e4b0cc61c5c0e587c6828b498445f87c880c7098413487e11a8d002600381d11d524d5476180091d8e187439387568013001c75493551d8618ac0038ea926aa3b0c0318ecf001208f474586071a5e09c43b981451c9e226403a92f505ca0c047048ed30e2e18940a68ecb0df2194445e932d0eaa139c27691551d7e105c1148d56829b189438b8607074e198c37187c90ea222fc45e879f0f3a29f493088b7265a178c34081cd000a073c3aa8439088e1e1c7e79328828b001c754935504223b0a031c0071d524d5476181d10c3e1c9c81e8e4f042a39c2004c0071d524d54761889504e200246c781211d8e018c1158ece82431dfc3bc93de80c73a2c303844b222a498445f878300c6513476986251a7d018e3928e8b0ab61de42b48ebf09b612dc66e4009800e3aa49aa8ec31d1609c40c2804925ce3b1c0f482b30c3e3b3c03182cd1bca1bd40044063800e3aa49aa862b1d85002630381450faa49842ed9280800f09c40318007029a3b0c31386070bba3b3c0908ec700120d646c792e70c560b346f2944f24c222fc69f4359912a018c003814d1d861774767812100123b1c313827106b240b4166862b844e39c21acc607222a498445f844b1d9e156c3bc85691bca138c25f8b9719ba19dc328412184e2061430e8229044e08446ab8e711c9e01149bc86c706b23b4c3ff8de4801308f40318007029a3b0c30382711d8e18ac76586630dc600246c7844b02424452004c0071d8e0534761862b1d961b8c33180630bba3b3c3038627075209c40e880490e1a08a411382111aae39c472793791da61c5c3e488bf117a498445b92c1028a002448083d30d8623946f284e71c1203dc6e0462b800e3b1c031814d1d86181c31382710452089c10886f91aae39c472793790c863b4c46e8bcf1c1108ae30f81e9155a0114738822b1aad177611482271aae4aa4738414d800e18640a688b3266a3a1481e8e71044a08346ab8e4f08362bca0a6c00704e2225430c814d0a823b2c0c28d8f196e37043bf83c50efa158c2b481d10bba18f42ff88c91ada1fd47698a9f1c1117760038ecf112a18640a685411d9619c4031827106ae0d342ad877b0ad2393c13f8269041a39c45548de509c612fc6008bdf13261e64964414d8c32001c031889504e21dfc1ab877d069a156c2b481d11d8e2764765862d0cc605342ff86390c7a3b4c72785dd1b1e09fc134820f041a355c73880e925522aa46e08ecf1bca138c238862a8bbb072c30583a90ef6112c88a884d25821f1c4bb874b19d105360038ec713b23b2c373801709aa0d5c1a2825b029a1c3c2ee8e7093b3001c76386190efe0d5c3be834503a218dc2ff801709aa096c0a688c99ad239c20a6c00700c6156c3bc856915524be46f284e31d9e12fc3c18a20800f018c44a877f0efa0744003814d0c3218dc2ff801709aa15041ab834504b6232421e89f69193232406b8e5b041e03a46b148c99b9611a450445418efe1de438386a6829b018c2a0843d087e053476f81851b2d053600380630a8210fc3bf877d0ef21dec4ec88c9030a18744628d7325a2133c234814c9193001c0318541087e2764313843d17961b8413889ed08d223225e5c895091e3b7c4ec87088a83001c44a83c504e21de42a0848f195e3b7c38480d70dfa395c6728cb3041a108473b92a9179532be44a8541091e001c1e2827106ae0d143bd870913b2026c12d8caf008a4592657ce0508421bdc65947098efe0d5c1a6877b0dae1b6c321827c8a83001c03182710dc2150438981851b2e1c244ec8d7293db189c1388dcb058e190c11482271a7236d49bc88dd1ba636a466186c293b3035c4628211045203a46a348c5842235fa384c6070c4e4c4491545418e26018c370854d0072001c138861d0a821c246e380d71cad1c26031889504e2156c3bc877b0ad2083c1068d5f1cee4aa436392bd1dca138c6f692c3097e214466f8cdd10fa1ec424a454d80b611a42a642c79b8e08446d8400780c62254138877f0ef2074400387090dc20b1c77481850c3a1abc6cf843f118a3b8c2a0c6270c0e1502462c77d13ee48a43298cb4858f001c03182710c1610f41638d6700aa00cc961885724c21f9445f88c5044a083c0408e811cbe2aa43fa8df502ce3862462cee30c4e32e2163c063087a19c43848007112a1c3437082710efe0d5c3be834503a2186480f83cf08d20b1c6e74709800e018c44a848f1dd2117621e86fd19c50b1e074825a800f018c44a8467058e001c5fa848f1dbe1bac669889500c60f141638467000e09c45fa848f1dbe1bac65d8421087e366c38485e506ae0d34462806708b91c26031843f112a123c6cd855b0ad2089c73e86c725f2138c6f88eed097e33aa247c77f0ef24e4a003c89500c60f14163846704e21dfc3be855b0ef215a40e886e10e12061430e86af047a001c247922913b227b4210843f044e360c36392a909c637c46d084bf13fd123e0318467030a22543bf87790c3a1abc11e800704e217cc247843f044e08a41088d831a6a35fc36392a9008a191c6f88da103d6368c3ffc2b31b75123e0318467030a22543bf87790c3a1abc11e80070c0e09c465787ff258649842474007800e365a3ffc61d030a) (q (ReplayFast.packedGroup 6 0x1ffe15082b88fab24cc2938a2c8f930ebc20f42cb800a0b2a3e3c77b1cfd1e7e34c927a8f3b0dec34d878e8f0f0dec89e46238b2e188a262d30922ba13123b9d40302823b323abc0bb08b11d4e23f92708ea302ec650472b8da20a0a393c69b16f91c262d8818909322f94a0146f78b3202ec0d546f586fa06aa375d121041e3cd2373c7790316166c92046e58cfa2da2371c7bf14851b0e0899426876707144e385f3076616dc30485cf0b124bac4cc8a431412255450e83650d86399c49946c3901648dc45281c312dd0ece2f9867f0b1a47cc31183b30b9e167c2da8955030e29243bb8a09145a26144fb8a1d09322a54340c815131d19fe52487b314850ece01380170765188e1d8931a8be717cc31143b38766212c09446638cc611c423390428cc7464c23490468be717cc2f586588c470ebc20e86228c57253c3db895a8c4f16d42894623842a2792304c58d08d5180e10e8205232d178e2da85148bbf1ec44e543b38766297210ac017003e08541f480868bbb16342edc5b50b9d15a6120900c8a8318c4a1a44b5a7c20fec208840723a1123e2dd857086b30fb41fc8f5c842b08541ac4447807e4b1221cc75307a90f3e2028f6a8777281450887b713690d661d783591eb63da41f58f7486b30ebc1ac83f70806473a1acc3af23b20fc48fa43318b164dea10ac215075e0cc21a9c4091c7d0cc61988f5707e63d62198c3ff07da3d9a10ac40704290b1e436844c84e3203c44484c284df27dc23e8a0884571dec2db9240842b0ebc20683fb2399084e2db9116839b03bc25a9000829b189420286071525051617c9374824317942f786aa81d3107c32e408d843246ea031d26324f616340e340098dea0cc2003c46908ce373a002c0070012226417280750c924d54002807904e20d341a98063260e49d4212850b0a1214ec7088311011a37b40258e648013001400393550452083c72b4007800e0024757806384520012004c005000e3a1c0198009112a09c40e8861902423acc305843d258621444658063047a03a40a28eb681d31b949a24063800e3a1c00481211d6610f4002803304e2182c961884d0c320e9c3bf877d03a240ac26a80170bfe18f40a68e4b1d76084c1678e6c800b002444a800704e21dfc1ab877d068a0744002861926aa3a1c6a9901f00c60484759825b087a051475b83cf01d2073a0a2c77f0efa18dc4fb85fe8243001c9aa8e870c32002444a82710efe1df43bd81d1030a123c2a08d8b1d6e10fc4fb85ff0c72194c52f8ebc80c7001c00293550012225437086fd091e3aca002c007000a354c0038eaf00c6001c13880091d0e3abc0908eb3028a362c44a81cd1d6e1c340748bf5039f11b46de41cd800e3abc09080d70e261c220a2c60710aa09bc0318eb701ae36f2090c0071d0e181c004889504e2061424781211b161b8411e8039087e3054428926124da22fc5cd8dbd00c6035c75b86230ca1018e1088e4a800b07440028063028a358c30e87270429051611581451d5608ac16381cd028a3b5c0e8877d0efe0ebc77486410bfe187c77684b7039e002444a843f19b505161d7877f0efa074430e87270bfe19040a242c7875e1dfc3be81d11d323a7430e86410bfd08ae0e8822b1d32187439393ca845709c431180090dd6181c32888bf24c230540e88eab030a187439388c4839f156c2b48e851166136a0e6c069008a0732031c005075e002444a82710efe0d5c3be834d0ab615a40e88edf1d2a357c0c2861d1b2e1c9c2ff843f1cae1904771827f04d22f6c20b83d7041a3b545f58a6d1cee149481e84db17d100161388063000a073c74a80ed1b8e03bc1378d96839f01a402281cf1d3a07349e581d10efa1dfc1d786410bfe187c7488e9f00121bdc301806904e22264172822b25ea453c7008ea30c4a1c5c27688c28457089c73441cf808a073c03481cc839f074411587270c3e09c40e78ef501ae374413780ef1b41073e0e8822b0e4e187c2b4855b09b6002421e86f70ce22254163870d039e3b6a163c2710ada158c2ad856901ae336c25b8dc304de03bc4f9422b801210f437b8671075e2254138877f0efa156c2b481d1028a19042ff861f042239841158e5309b612dc3898cd884573984034855b0ad2105c3fc8dd909c64b5a0e6c417010d05161088e5e800b018c1d7800904e21dfc3be81d11abe359c6a786030dee19041d3843d0bfe187c6b58145197222fc45e9261265a225c30483bb000a356c33f85df039a08561088d46839b190444c807505ca49d427385090eaa35ba0a2cd5f0c5218946a38d6f00ea453c6a54063801205146a7843d074e357c31186030dca1acc33883af112a09c41ab834d0ef20d4c2b4806310aa1c345f68d3519ca0b1c13f80491a9601bc97a914f011e40f40828d6f1ad60b3439587291849051600486e50d6619c444a8271039a180c386822b087a21546598417058e03a410a8d930c3e05146d042c78d660d5c1a682830fc22fb413582c684571b943598357069a08ac07482830fc24f2a115c67106ae0d1412d8d87088a09145ce4145828a182210ac04503d208f4301800904e208546c384450f9239cc2f14215808a07a411e86230c060024138843d0bc629f445f8cb8839b002437286711d2a10f474a86b3112a09c42ad85690e1a32cc20b8ed5039a187c77284db039f) (ReplayFast.packedGroup 6 0x15643374bed93724a7a551c76116e50bb618d82ec953b11fc23b450f8b862a742878aa2953b12142458a9c97d72fac78e90e502e641f25f5cbeb1e1e05b484f4beb82d2059c7a64be58506251413e4bdf86b23d5a5edcec510512f3e3ba857f10712f2e40c880d1cd5228653e880a847308e44504bc78c2e49aa5cec4a902a2145a5cbc7610eb617fa526d321149a274a086c23102192df61189279021b09f4924810d04a92dce2dd87a496cf0e1458acecd03692a7e2a884f695270ddc3c84a7da46e2292536c5b70b1a1ea4512928894bf505c45244c58b02045c26249ef828227ba526c889103529263fa92f50839290e17f81fa84a3092c128835a947b18e439085fe946f09140544a2da79a04ca512c63f24c619943154a2180de0f8250ec6650c8217fa50bc4990b4213da169c5a71a6217220f6c049049e0b4c0f64a118ede087c3b44a0d8cce024c2184007800e4052504c0071aa1281600393d493ff001c6e649f7800e36224f9c0072755046e003811a93db001c81949e5800e31ba071c00701c527660038d84834f001c0d349bf800e36724dcc00718d526d6003923a92ab001c6bc408f800e023a1dfc007077d25160038b1485e7001c1794941800e48a249cc00716e524b600393829247001c9b94919800e4d6a461c007271921ae0039370823b001c08e4863800e48823fdc00722c503de00380f68dcf001c96d467f800e3462315c007255917fe00385fe8053001c0144623a51e17bc21845f98bf241d423492048bf3119c23690648bd7012c16a40fb81f64c9a2efc63d1c2d1706002821d0452350a2b5c00506ae15b41a2855b0ef2116469d445f840a086c6a343bb8776117c60186b5180d117e35f86b91a1d0eee6798bf30d6e33ba1d9c5e50ed10ec6089819a875f001c1ca8231054a48f40728191247e4ba4014924b268106861b880a303410a8e1a7834105b108ae0448b668167001c05893d0815b001c05980ac842b0a5414d8b9c821b001c30e8b14804f004c976402399d21ee463c401f803e008c800843d1fdd008e222844b23b1007e906900d087e479a00bc88910d5001e00381c30c55001e00388c3146e0ecc2e685cb0455001e0038017003e14e44aa8a36803f0ecc31540178046005c00f85cd0b9619fc3bc924108be15ac50440238766005e51b81c70b82005a003c3bb000e085451b40178dce177a003c3bb021a17e42f583b1076617342e5801724821de4504800701d61c3c15184590d5d001e0868006802f0ecc2e685cb0456009c00b81c502560eec37083af003e008c3fd845f0ad628444a28863124627fc089862323e636946ef8ddd1bc603042a68d7490c71ecc50647fb804e005c09583af123226e44a089b5022627646ef84671bc508ae086822a877704341dd862b076617342e5822b90c608aa315c8c3146d0eee01380170ff60ecc0e285cd0b9604ac4df83bb0c5624e449681130f6e285a496c7b712590eee1d789d913ca49046ef83bb1bc527961d78de51bc20eee23383ba93b304344ec49bf804e005c095810d123226e44a089bf022627666f98df52481273e1cd9090927324e40898a24939716dc3d249c79096150a4dfc9bf139e1ad44da48c3842a230a4ccc399251125de05c82548ff71fec51b48f991f244ac1128f3091f3086410d8f5291cb0e4c4e948cb91f2086410e820522dd1fee51e87b514911f7e10c800284e709cc0a246e986ae23922f9c5f30dfe1ba490f45f3a4361bbc91241cf87ea103c7ab4007839e001c76584711b81073e08683af1d6e073c754456b821a0ebc3fd87df0ad63b22198d3ef000504364bb8a37038a17cc0868977146e0cc4311858b0ce2014c115867f8cfe271a12fc21b040a08747a0410d938e043412f867e8e131dd438442a387661734075801f001649041a28357000a095212fc977146e0ecc2e585cd0be6007c00b80230ef247cc92080c10015043646585f312ee28dc08686d10766009c00f80170046097c2e680ef0456014c4fb843d054635324c9d111041e3c92486c43f201d240621f8fda821b005c01188cb018217cc4bb8a370b6e1b441d985cd03862404077822b06960d0c1aa80531aaa1ea433883a50e26095c7378aa9269a4c746f18e07021a059c48648cb92ee28dc46583b2930b12640898435108925de2f98215842a25524b7c12f0355256e8dd919f07de46b2361c52d0d8525564e387b91491177e2ef8a4d0f7e273a2efc7b90bbd24ce0a087c89203007c48045f38be624ca4a7c0c3013603c22f9ca3d1c9217cc2e6822b0df6014a499c8c3146d232e2db877b003e002c465490181d61734005822a91cb001412b48cb8b9a4902464c4f32205231633c8b689187271c3e08a3c902f05cc83f47d58af6225a3e4c36328651f1ea1293088dc70a9491343fd87fa3d62174c49905d117f673381131cf109be2938817280508564e385fd0f8e1b8c77086e70b7625bc1be8a970b3649ec34d86711baa08540d5809b13ee2824516893316464a9ca0142158faa170c746929d042a09bc4c289e5039a1f22371c6e3138d1cae1ce872a8f8f271c37189c70b86071c0c687c70ae6188c2c9826f141224cc4aa8a1d0b460d8c29685c910ea399a046c21d011922f63ec88b10b9122de08a9430912f172443a84aa902f205c2e44895871e507242ac69d09a1)))) (q (q (ReplayFast.packedGroup 6 0x173c2db8a310282167c3ba89c9070a27322bfc77503120eb41d58d771ada284c4a5857f150a202c42285b1140135b650d85ad03120eb41d58525179e35b26bbc7750b1e173c2cf85b7144628c44e6857f02820e144e44d73931e1ecc4e249f9912616d42e7858f0ae6267c4c7893113f216c450349f98312286c3ba83ad075621144058a8512a527260c483ad0756154c4d9c8210369263e498889303120eb46b98a2f0b6a173c4cf858b0b1e287c4fc895702262724012880b102a48dc50585b1131e34843bb89b30f56292a6bac5b30f4135ce6b98a4b0b6e24c444985cf139207142c4940312ae2f2c50f4d73926216b444981890eee0e4c4e98819103620346ab87d70ae6132c2928a1f1392173c0e2895706c616140cc89f89adf206c3eb84ca9adb223c26549b78b6216cc5074893926214f428f83a7075a35b44438a2b0b5a132c4498821280635bc4db8d73148e35d449f85810226130a6bac5ad0996224c410837d13720dfc4e94d738b5a132c449882111c926de29e853f1456147c2d684cb11262084a0189b69adf14f429f8d6d1456147c2d684cb11262084a0189b703120eb41d58bcf139135b629e8d6d0b6216b45004d6d911e147c2658a2a9ad70e644dc44cb875a0ea40a084f6898f131c2a584ca99673ae46598d678f7e1ee46944cb39d72359c65446038c0632ca6b4c2490441038e07181be9acf1ec46554ab5854a2ad41704d5b95e2387c5f94d5787560eb441c4d538d1a09426a8cd51063a0c8460f4d5195020c6c5474d3d80de238266ec58d0f2932e69f88e3c82c7058c97e4bed89da13a48714b97846e02625bec04b153129b67a5820d1e7519861ce8660944b438c87684e921cd287630d866704a1005600a8b7c940b005466e4995802a26524d3c015134d27ce00a8bec93db005450e49e5802a2e5a4e1c015144926e600a8a6c875f00541d740ad802a02b2059c0150165001e00a8006936b00545024981802a34f24a0c01513e5046e00a811a9273005465c492d802a27b2491c01513c9038e00a80e2923300544dc4915802a26d245cc0151171230e00a8940912b005449c486b802a24b2431c01512451fee00a89188cff0054461462b802a21aa08ec015023917fe00a88628bf700543fd40f7802a03da2fac0150cfd17b600a862a84a300542ff4029802a00a20eac25103d1074e9a1879083a30cfc3c58722813b36ac2b39276802b270c44a80150bea17b40e981d503a219644658335066617ec48a8377043e1634931809d2739225600a889513020a544e148cd919a083c10d90289a9f083410c8f22924b163c2e748cf8b6a49d200ac925002a270a15ec1db05791fbe3f788ce94670ddc3a24015838a005248ac915146533ce2c48cf29a9b0dcc10f4c03894214e428b49bd8736251a492cc03124a26f26a5c05306b5351e44c93f89a87472c95187a49a7f1c4433287129a77077c4ff4d3981ea015c3e2400d80ae02240064d3585564a820ccc5610abe4acc0cc92769a63160c21485529a5f164c68cc6170c2a1e32679c53f0b9d1186167846082c7004c007816299bf011429b42f585fe0bd40824cdd831e218c91f408d811a000a5bec395046209f40fa877906f62df4431818f267d2df61bd8779072a08c491f929b16f928f685081671e9d0ab61ca834f055a2f9250bc521142d09460028250876316041d841a18b0a06822f5c0050bd50d661fd835886a710041a949d5800a275216ac00505a9075e0eb8a3c99b31c1c9294b9d8b7a2e7207dc04701f5334e309942a941b185c972403b856e00ea1abc34906ad174e00285d28dd311545064345868a1ba2661c0051c4132fe0028d429977001471c48b98ef222e265cc779274531be30c908a948b063c7e641b9831206e21a8c3511c4528fe0028e34931b18544c64221800a088251cc319278528a61c58e0e937f0dec72a435786ae26fa4d3c5bb254a08e45cb49958b762e5c3d44993855a1c8a4bbc3750ded22561bd889492d702f46ed49478ef24e5a488c39d06b5243e1bc89769207264c102821b1e6d225634d93e48e4f0dec3934741872a0c5a2fdca450f6e28e2235c13f21c900961b185850339005644a89470e8211ac2f68015004a17ec0e8812b1b5d1d064a388950e8224443d58c6e8e8317b400a80250bf61d040949239121e240a235c46b18dd254694285ce928f2254637892f8f560cca44ac95118de28fc0e18947180e24bc2c381d503a228a44b589952806225440c89a7101a25ec04d828b24862602481c903215132de24c84c498df29143d98a3e88d7162429c846a97eb1d244f74a1990162a524d7c13f286526962cb9358933f14e46374947947e1ef451c493d86ea5082492cbf5146524563e08a38920724544818924922b24f44a389a48deb166c37a4911922a267c4d783271221243e51f8a19134d1bae48786ea996744641089158995f44ac1208fe694331ca450c490f843608147a34903921e045c48149478222251a650d27703464aca637c5890bb524f60898115127931ae1938772984b309463590b5080642aa635c3f107ee42b2612cf0d1e160fac78749a18b1a445c34c921c922b268418e831b1229268648783211341301e2db92ea9807270c5fac7bf147d2fce150938e8cdf1a1c5f992890aaa158493183410cdd2fce19e834924c6) (ReplayFast.packedGroup 6 0x14ec77744c9899228aa2dcc2710b5f1efc4e2427184e228d22bfc47d09e9036606e80d90051148e4e287c114751326264893089eb0ea41d588bd08e5132e6ea8a3a899313244a981c112d9132626589c4898307c4178444f871e247a138c27113890e9e0b58f0a858f16d4601427184e2147c26489e3038607144b683a7133e35ca138c2710992278c0e1896d074e16d416343a7945624c444284ca858f445c4fa4271838a0e9c16382710992278450a894d0a5e24aa138c1c3038a09c42db92eb12261304264899f09ea148c6b9888f0a5e2484227890a8a4726444fe844f12cd13d626489db12c6275c4c58943123a228473544c184e213241d381c3098216bc27a852313b6277c292891c89eb13d413886090f2e13241d489a123ea28bc2bf891d08f624822d7c27109ea16dc49245238a4614bc2948a128a47249c291892889830f7c2788d7e889f11ec48f43a784e216dc27a85890b9d09c65238271074e13d41638ca112d909c6138858909ea16e21d3c1c309920e9c1d683ab120a113c4f48973149624dc5078189070a26dc0e2877508f6247c698884712b2267440a886d152a2bc44bd844d13f62622227c4c90982113c23d87b31415113e44985af10ce202c48283a7075611342278671013607144838187031224ea449c5b31125241e3bb83ad075620e440c89070f6625c2483c7590f66255c49a8a0b152a2bc406689871356214c4cd45af8eee24141d683ab1aee16ba482c5850b0607144ab45af8eee0eb41d5897112ca160c2d781c5108a061c49d4885945614a449844c18f66279a138c1c304e21ddc1c384c1110a259c2d98189075a0eac0e28949124e161442289c9101605ac0124885838a132444785b3110a250c29789f8911f258c2978906910b0d8c0c3857d0eee0b1c26483ad075621144058e67123a28643d989cc89830b1c26081c51299130613884c112ce35e42d981890eee0eb41d58585108a202c54a897d23e61ecc50f44c18afa09c427a896d1ae6223c3d98a4084e3288c4b984c112b209c4264888513d1130651184c913d21304442c52f126d13060c48a230afa13244f484f5074e0eb41d5888f14961dd450789b708f621144338885089e1304261809b0e52041c49e89ac911f06241d383ad07562a5c39284c11d1e22144db884489eb24fc4c184f51462147c49b84cb1ad909c6138893689eb223c4b484f523e616dc975893f0a3e13242a281c31212244c482891d1ade258a489c383070a257a484c97f1212132c4ae4905909616141d383ab01462a54408886d089e11ec50089a312ca5074490488f838a24fc28f894b120a132c0e1893a89eb071449f851f075a0ea44dd8929126a24143ba8583030e070c48385ad1226355c538888f0e9213d24ddc93f0a3e28ac26589ba934324ec4d0890692270e142d684cb1392051c4894969858e147c49f8a27038624ac26589689aff1b344e54a2f926a28bc2658970927f24fc0e28952927f14e428f893e9af307144a44d73927e254a4a6cd73129935de0c485b310891fae3f584c29307260c4dd4d73925609c450a49838eee147c2d987b31306286c29c8931099628aa4c1c1890a3e0b1c1d383ad075615f4422880b110a13043928a3b148247cc54b8983152a254a00bc44d002e1302163c1c5058d35be28f84c904e2132c4ed853913bd132e2d684cb193e500a163c9bb08660b1a6b6c1c312e50b1e3de89f50f6e291c4a98a411ada35bc16389a906ee27c44cb42c7926216141d383ab15e2204437d82c69adf0e14503891f819a247a6b6c4c9091211fc4eb49cd943e24d429789cc93f7026c6e289ac93e30e744dc49cd92ae287c1388934899313244ddc1c312d926861388966931f05643b28eb092eb16342e7493f943624c4138c3a7075a160408982711cd5245e4368452912716bc4b244c9922e13244c788930c12273248bc98f1126182448b491f87520eac2d8928d036d245e1c284c9131e16344498937122e274c2ed8a30922f13240e2895906c624dc4c7858d112620644068e6b1446173c4258199135a27ec08880248993224c4c7858d0b9e16d42d98393038a132448b858113f2252c4e985251add245e449898f0b1a173c2da85611ada0e4c49f880b246e247c48b89d3143626ec6d587b70d32289a48bc917124e1edc6d58699125524fe44981c5131e16342e785611ada27d450d89751b5624fc34c87b7129925d6449898f0b1a173c9b08a1b03320d8c1b689748993224c0e2898f0b1a173c2da8d6d0b660e4c3bb8189075a0eac42285531016208448f9361099226844e989bb129625fc5098361033126864fc8909124e0db40cc44c98eee06241d683ab0b66154c4108845110a202c1c989c90b1a173c2da84c9134224ac3db89169343274c4dd8e6b1295247e48f89d313e113262c683a7075a375434c89a106ba1e3404d8725033e1324260816b13f135b64c7858d1126173c2da8d6d0f6e16cc1c9877703120ea41d58a070d6a11fc239887310ee355c4108585036a27e40a089ba9adb224c4c78ca18b1a173c2da85b307261ddc0c48a19038a254c2c289c9028228aa50cc3ad075627e4495858523e6211450c890893f30714482498f931e24c444989f91ae615fc2c485cf0abe15842db8d6d0b0e160c4ac8ca113f535b649889f91ae6224c4c7857f0b12)) (q (ReplayFast.packedGroup 6 0x28046424d7786ee1ce43c74a01873e241c4ca86931f161d8439d93bb0aee168c2e488ad101a2bac9e38af11402307a60cc113183135ce5478f8b0a361d8499983ad190a4eec28d86b30aee168c2e488ab115e21c4403847701860ce409a87ab15d631249dd8c8d02260c8c0bf4d6f933606926b6cead09851ade35b8c829aaf09a41784d3984d211da69ad1fb242e0fbc8ef4d2782361bd2684c11b1d810ac61588f9a995b300c38942a3808a010c1518e1c994316ec3d58d42993f504c001496f8ef249ec2cd896e8f6b2afc3da8ab88f632af43d88abe987b1b2412841fd83fa472c31e870a943f33ec5868a1f1a0d25be0e9895888ef168c23b43d58c6a0f52142c6db02960a123ddcab90f762af228cc5190a264bbc250896e985f2c0c62a8c3117fe30ae1c48d5a891f1dec2474c138aee15d466d4c0582da4402601c61526552f762aa9314974b0d3c08286e693af4ccc4eb4b998b7637fa576c23301312a7602184dc93af275c36c4993894e264a28ac2030a2929fe1ec80769497096c51586a69477054c69a49938ebe264a4e4c9c9044a28ea523c5e5210929063888d3f0dbd17062e08d5e9477083479e4a35a1763dd40b3910094633cf41088f76945f155c44d91390a2528ae12d861d04a91f1e48389e504a21b345b9436b86d60da4576452b8af614ac3e34a27854204449cc4411882210147ac48df8852033446f4a1b9436288e3e087bf1a45286650c87c10f721efc6934a1f8b461b0a50dcca30f7632a250cca190f621ed46524a19994e1eec6564a1599561ed46514a13988630fc1da8c3c941f16ec9754a0b8b761a3c35089d913ca4a92503c55717b928063ce890710ce18aa4fed2ef256927ee4f28b7293f31cf486649f58942144c039930493d3165c4da49e79246269a4f1c5790af62bb24f0c57b0aea2b924efcc3b1a0e4c2458649c58a1227124dec2311379276e0c78ed093af08d412d49118ef608c448849cda60e46324e4cf4d041e45aa4e2ccb11dde0ce24ddc9d9011d26de3359390935326a44db49b99b7e10c24dbcd51189126c60a59288935335444d449ad82b6054c01449ab967a32144528bd693532a1c1938c12934731841908abc9343035c4cb499d983e32a43948c8c93370e7c34586971329226e2ab889a932f0a9418b46918d461a4412844658ece1d7c23243fda67a0d4c1fe91cc92df155c254896e81c70e6c07146238c4615c2391c4a70e45264601084a9207504be008812f0de9262e350874493131a6c9244987957e14b4683498399da14b4555497f8556251a4bec85b07a525ce218911e92e31ba42b8496d923223a24b4c01b001e04ba4b3d3c11a11259644a870e8f33401c3cc900a8e8307dc3a049638a7e107a15ac2b503ee069a235c32f08d5257e155802892bb1edc68949598d421a3c12849578f66344a0edc1db1749227e3e7889e8cef19d433b8b9892a714fc6c0494d8efa4a6a4a5c9191f1509c61388d38801b09c400647d384e21f4a3e2c2710f89227e138889e8f9f09c43e747cb84e21f2a4a4c32118b1250e3de87b31a1d24fe3de8d0a927716c44984937980a229467849358222044c6174931871604fc495c113283d24a620e86451a6d249e6b08a1083b7076c6154925a65e12aa490c13f18b1247e31c871084c7206440d87cd1086098a448c5b1112124761bd89b8912714b444b48918d720334452928b153919be2d2847d0852229406686bf2261148e9cf8d2089ff0cd418944f58c7e1de40a5942f054a493a265c59101664aba1f3c64507cd13264f28846889f16ec19e834325124e244ca43ad8b7612842c987790f1a498c39b833d068626549c392888757185c38943a98caa1c4a138c9c5099609c429184c90af6061c1d683a907561efc3dc8a41148e281c2d184f50b8e13fc35986cd0da21b24239899710e6113c41c896d0cde265434988930e77164c2fa878c8cdf3e2c36682710b8e0ea41f38ea689ff09c427a84cb0a461ee452387bf14824a2428d87a70cde16ec4b6874914561cec27f89b1123234bc38844f584e2132c3dc8a47140e168c264857b123a13d435992890f4e16ec3a488911455247613884cb0a461ee45238a070f7e290426483ad08fa27d46ea89a50d320d041bb87251bde26a42628a1b1b5617d42b086cd2511132e13885230dc20cf44e287bf0f72290452384cb073e0e744fa896d132e247423e8a06923b113c5034891899209c42bd83ad075222449d843e7a4ea0f9c037833889ff09c42d083ad075213fa48bc9171021244e2c987910f1a0cfc34f868d123227cc53f892292170e643ae87ac9213129c6ca48b98ef64a24468833d117215c43339262920f1b24337490581c20ce2264c4c904e104060808f8a917b041c37a41ab86f202e40d5488f8b7a21ac0df45af846a08cc81d44c98992254a27fc14717c2327c27f44c9899216bc44945b993ca26545b9839d0c821b622d7c4c90b5e16e449885271482291c4478a2a912724c42968a1a8e7728ac2908a1a8993132413885b98f7227122bfc4a10b2a1cec09284e2899309c44a985b909922904523837d0b7627144498a1b0aea3b9c4b685a70f8228ec26589f524f61a1c34989e50f4a281c359857e9127254c447c523110b49ec54b86870bea219e3668aa2908f16ec250839f10d632c40df8eb10a3a) (q (ReplayFast.packedGroup 6 0x8c45058853246a02d40f089ba94df2d843dc8b3c8e8f15dc3a3884b14322c3458f8a95171a39ac5d94a198f722e245758c8514de32323a3c5770e8e2c3450c8b1f901a22b453ec8b70b911d1e3dc8aeb183e24e4642432986521d1a296c5a70a5929be23e80c694c722ac91b8d2118b928a65788a9516ed289e00a80eb110928665788a9516f1280654a848728491f4e3e98856938b04d4a1949b988fa509249cc47d0fa922de23e8cfa8a5b14b445b44c186461302135c6971a8909a649c826b04d2410a4c4c989231d0b0e3218db681ab48fc16189b901a9263e07880770bfd078e39e812703c5262610691ba8a2b145428949838ca61c424bec62b1b2924e68c9826720d9237e3e38c84917b1dd469841d58c3a075223bc47d08ed22c628589c4912f0da45134893943634b2447ca1919350dae1af836a910b0dec4c440e98c6e03a240ec52722a10ebe1b983ae84df16b413747d986fa24e2337c7c119c515261c18385164904961c08c5c81270494049828f17dd0e4648387d881270494049847d0f8e024c23e8549024a17142e387b9245a2d345558bf719f61eac6298321027e29bc5b38819101a19bc57e8dd7072119be1b1943302222a543378cec8fb30ddc227862b0aae1e3c349886313ca36522a4c7d90a920494409c7bf19cd1f662a48125004609745f7828b173d15262a4809308fa04943e3c7bf19f11526049847d024a1524372c7b919f519be5d393e918591526049847d0a9204922cac39117ed15fe23e8aaa889f0ddc3158790876f11f464241258126321423e8c788143028463b847d19050286242848b18e1024e04981250f7e303c09287b9012630443d581250f82024c0508a75164a2fbc6058bcd070a15dc09f8bf705a614b45ff8593075a22143c3867115aa2da45b6412597ae024e0508093024a0edc1dcc5c319650ede09287bf157a2d7c3d585bb0f7e339c63089a319f2169c690881b108620743ec813f019a237c23b87491aad04963e087b9024a2d843e087b9004634941db85930f0e1b921dbc5770f72169c4c385c9115648dc4528cfa824b04941db83b90942164c1d6884b0afe241c349844f0f8e17c44a0457f8b4e1eac2dd8ce318ba30dc291874911be33d21dcc125076e1eac2dd838318260ee4296898319b6315445280cd11be0c8409f881d10361d243ec88431a720bc21dcc5a705a6172409f88ab14fa314a1dbc5bb154a2ae44838aab114a237c40c87610eb627944068863075a49ec6bb8ab114ae4c24540412594b22d645a4857724660edc58f85930f0e04921dbc5c9076e2d44442884b158a225c59343b7915a20347358ac51bae04961458b188127024c63d80a1151e170c59e8cb318f20e3c3d583b7189204fc1698531277631b464285950b4e170c65987ab1892348440d88430b76237c3a48a29183e04949c040938772024c65580230cde3212049cc790b760ee41c7877901422a3c2bb88130316166c54b927b0c3615fc43a8ca3120e1f1c4428991257210c4049812e90eb2244642457f8f5615fc9dd82d3027e3122409c7ab0b4e204c9dd8c4915d6212c6908925183d204e2bb87ab071e169c16985c9027e22ac91b88128773028459e43b7814244fa0a9c3b9076e227a056c13502a605fc05688bc90e708cc11a843090272ca44528c408fff0a2c53144c98f82302a063c577018d0a1654a8af116e1028605082850f7e303c14285c3196602843e087bf050a1eac7c5851b157a268c6308d230d922794264874d85162efa264cce70aee13240e0899b034a2c2c0ec81e10ffe30e2142c0a1050a1ee460882850046028414281c10f7219b4372c28b178119b63e087b90cda1b0e2d18cfa8cdb15dc55f8b0d1a4a1e1c2c989871a0e172443a8e6a850b0284142854997ee09741c8c28b174d0a1677380a10b460a143e08f8b154a2be467187610eb615ec3e38863075a35dc66d8893184d0a1677380a10f823e2c3ad87610aee168c12e828514ea302c56a8b6d10c6028c1d686c317fd0a1628d86b31f161d6c3b087ab0aee168c142943f0f8e218c6bb83ad13520cbc1c8847710e61f6440688b10b9214b46188af116050e463a480f901860ce409a850d185e14b4133916c850b0a2c532425d9f161d6c3b0851b073e06341bd84c9072226fc4ac878f050a164c3368fcb1b7e0b1412e439189920e7c4838d6f0f3a187c4ca40a18382321463c80a107222bac65486e5171112762e488ad101a4f1a1c8c0a10b8632cc0508c7b151e286c2648d6f03b20e4428f93bb131e2bac624849d1aa21ffc60f4391951e028463d8a1b0b461724456880d07222bac63d8af1183d0e46264849d072113261cf80b5015e03ac447449d86e6266c6b7825b03be0784119823509910e460508a8f191a31ec575837313360e7c361809b1ade096c0f080cb846a2652050c1c1014231e2063c0a30d8502865eb8a010aee2a3c2de8d7315d6321465585a30d7e02846248e89018611dc43987d9101a22c49e38af10b921a6c60f9297277502861c8877715d6061c05093bb0b26212c3c38c1f17124f1c1b482a1102502862bb83910d7e1ddc21485a3030e270427385c30b92225c45588ad183e23dc4388845101a212c3d0847708e6125c64687490e9a031c06583c50a260ec424e854901421f2c1f4897c9ae72854500ca8f1ae6) (ReplayFast.packedGroup 6 0x282a0aac1111d89035606a8747061603a4049874706164ebc06a8ee71f161d2428d86cd0d92280c2bb817f0ede02541bb81550b42080c23e85c9115a203414285a515b1080e5e88ae3182e26ec620417fa75e15dc3ae891910c635dc0aa85a1190a11f424e41559902168c49c40e98a361b343648f8b0d361e74365873b0e320eac3a240d58e8e0c2c0498f8b07ce1d2428d86cd0d921acc50185bf073e06343bd85770b864ebc46f85a308fa172445588ad115e21c441f880d100e11dc0618339026a080c0e093c702aa35046ac876f189210c438c87210cde260460f859d06e60d6c9a382db05ba092408388d501aa05f40bf80e927e9055628d86c91f1624640aa814f0bfe09ac2d28c1e812b146c3648a031f160e7c0c6877b0e321c843ce835b04760254367430b8e8e024c2e1913f0616325429388bb120e166c93d884b138e113c34986cd13e6058450c90f3167a0edc493811b14250ede2bb838b076d22ee0498747227e0c2c64a89350da223a429385a106ea062c3bd8577167a237c0a0847d0b920b4c455838b246e312459081b7054a25540618237117648c46844935812624d2493c577178a249c6204935926a3252185c0930e8e44fc64a830b0b42287c49a88e90e92307c62485231679287e50c894d82c2149c2e1854786fa241c4d4832f21ce150c2a389410d9a260a185cc950a4e16842bb894d0da223a44b6874911be2cf423e81410b9222ac91b888d164213f4061847105020c2c883494d8732062c3bd89351bae241c1be927b0d2604be4f986cd148a2504431894d206e04bc11d49358a4e15dc5eb88df126a2cf250cc14302822ca24ddc143185525b648386d125d625b42aa86931a321c2a49ccae7183624e4640498597862bc456a488b9112061c4c247478e8e070465580930aee29bc9d78c9502820e4c1dbc3b705a51d1e049888b077232542d085270e8d222e0498c9507721e1c2c9879d0e4a1a6c93d888b15de324408983b71039222e2d085770eee2bac64681870226390c40e9321086e512c44549358282249e1c7847d05a51f6614a8b168e7b241c4b6869324c51cae927941a8d9f350419c45c5926a2b7408a8afe823f171408f46cb8f3a241c7c5851b0c7e18aa361c77b073a039411883730e56466c06d8a050bfe2b2c4fb466f89562fcc1c48ad0823f1dec1b98bf104660e64152818d1b7e047c17087350e7a282448c86cd1961047e093811f125a036419c45c58ef60dcc5f8823307320a940c68dbf03c2077c48c892d1962268419c408b830e126473383b10226022a2d2c4ab15d510ee31f892682af0d841af8b788117130c19b808a815b10ec2614093815a024c01185bb25d605463378c78824b2be45788c26815b0494056847d091633d2056c093024a171c2e2847d015a0e6c0708e9302a2055c2d287d90382283c3a38aaa8b4b283c1dc41258b4a0494343ca8f0cdb1f0455c4125815a024c2d2839b01c23a4c09a81c11d1215dc2e18a0b11263e2c28d89bb0eb6248c58f8bbd024a35dc3388cf516d22c22092ca0b1f161d24651812518ba2c246ad8c368b4b02b40498a0f0b4a2afc04980ad0d9e16961cd80e11d26055c0e08e89141e19b42d283b90d86283c5868a0f0aee2a5440688ad0b92028c2bb8cfb27fa287c5b486710e1e046c365873a8b4b1ee45758a0f077216943dc823d190a28645b485931f3619c41a092628cdb0e6c0708e9302ae05440e08a0f0d0e29f43538a0f0b8619b46594a7d941e170c5c687d919651a1e1cd80e11d26055c744868704623e6a4c3c5a30b4a321a3ecc5ff110902b653e8093130e0e742dd80ad1a921ea43dd86d30daa26ec3ec8b1f157129f60498a0f130f02b455f87b9015a2a3a41bca65152a295a367c7b9151d1a9e5e086878f722e220dbc39525a502b604985c3227e02b42dd839d141e35243d488930da61b543ec40ad941602b489f8a6f0126169c0db87b90aee170c659837d24f61a1c53e8987023a4fea0dbc0930b4e15dc2e18cb306fa49ec34381b7076e17220dbc531277631b408ec94102371b3c4c140ad941644fc53788ab246e024c2d38d2102360e140db80c30f7222bc40388ad10d2062c2e18cb318c61de41be8bb3152e49ec1ca86710d2633ec59182ad01360d6c37a8237020e04744c380ad18760c9c41b8182823722ac91b85a71a423124642847d01260e542e18cb324f61a4c3388a9717660df42cd8779115a21a40c58c851646026c37a8e8d0236225438381d304ea327a08dc8ab246e32ac1ca927b0d0e1a4c5d9837d0b364afc3ac813501860a0415681f702360cd42f6831086f30de405c924917de1a9a0fcc1f905012fbe1bc8231017228aa4bec231121d02b61be859b072a062c152811b228e02b44da8863094e1d7c4be40ad854a0e5436787670502265c18780df063202b255ac0db01be00a24afc59b24f6048422740bf872a062c1188015128e02fc06d80df12bd046e3bc818b06fa0e54152835b046e451c2cd81f703ea26d43158d2702361a4c55a4bb38172221208ec11d0e6e1cc406f81f5112a0a0258fc7c1190a2e244628aea942b2a545de49bb873a16ec95887a90eb61b543bc823106f626ec4ac937e9417170c50a8df70f8234924ddc37b073a08c407289bb0aba014c91f8671016a48d43ca808f03c21ccc49149bb873a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222e44589130d1a1a7c398892313e522861bb8122913f0ddc4e19263128a4a62445cbf912261cec39b86d513e5219e433868d0d3e279c4f288698e662422433c59727e62fe44f487390daa269a040c3e90101218e346869f123120de1ad8275062d207634f89e890271494a1947ff93861ea23f5d357062d1f1e1478c088f2b0d1c1c8c34f05522f92143c90711d24bac2aa85ec82cb219c1c8411f920e047c0b28763050d023e1bd823104ae49241ce877b01ca078404786d50da627642ae89b48e9f11fc904473d8e9e2a1a2d4c5a926051c2e38587ff15191c2e149828d14b5052e94487a90a6a18fc0a5876f0a064e22372c6390e151a060c390c709321a022eac8c70ba90f2655b83c90cde1b9439e8a8e89bf162426f47478bfe069239ecc0723e61b2a372c6e5151d1c862db839914e24a2448a875d0ec61b243898c0304a10c7e18f8a868dcb0a3c53a46cf923229c2365c6cb157d11ae399886287bf11ac1ef46cb8f662af2355c3e3050119be54785a5852a29922cecd190e2516564508a9489eb161433c80a3152a41dc3a9425d873e146c7c5818d1c8a276412e84f487930f2455b454792321eb21e4c2e907922ae45328547051a29d22a3c5470795154e2c293e68a8f2a944f8837d14ca20dc52b8aab0cf220442c280a3085211fc81c43c995720f2455244f99cba4c02277c6e901e112761bd86a10c2e1e52245d1db2416101c7bb41b7866a06dc199448784620e544bf447da7c612d45ef447794a22a2408b8a7a88d71904471828101be0f821e4c3c9079510de212863b083d0c961928a8e87cf003c07343cb951e1edc55f43c985d216344df837b13e229d452c889115550ba655e8a8f0f7a2ae20bfc17f0f5e1edc548417f951a1ecc55d412f824a031c04580930b860edc773812f02c23384293830702fe271c6288c7906420ccc873417f8116031c09283b7025e3b9c0498ce1060e2532097d27b0d26375c2cd890706fa062c3bd8399023e1cf40974125811605440458af9018e022c049913f0a361b341db812502fe0ddc04a417f8af633842938c5102860c2c6134125876e024c89f80c71f160f9c3a4851b0d921b342bd81870116170c174875d19c2049407488630b42149c405880d102a1cec44688ad0a8604b40bf85c9216e430c1e489d119b50f266f4813509de0ce42a980eb08c63e941228b94876f022c18ec81318f102567c580950edd0c2e18e815582aa2bc2183c14302822caa08fc907089e179408f42e9920e146c7c586cd050f1d7448c88631aed09be0bf8adb022a2bda0bfc1110226308a08fc6cd13e504761e483cb113d03f607e880a818f008c045c11d0382024c04580c70f82342c3e0857716b248b4137411d8116031c3e08577023a047c29385a10f82170c4498b0910963404735880d115a48b42e4411f8a4e16845848c37245a1f5208ec0930116031c3e08d0a818f024c045811f02fe031c143852724f61a4c54b8ee7120e170c08e884b138e18ac36689f302c222a47068e0b05d2121c23e898319790ba629385a10aee09bc2e48b4d05d22d4208ec2870a4e16841be8ee71bae241c183848708fa32f45a68c2d174e0e140a08327162a04541458ced023a2fda183c2870a4e3b9c6eb85770b8609bc58c828b164a25b40b088a90a8d0a1e93d869306fa3b9c483857716ae0e14678847d050e4edc4a086cd13e6058462c884b129211aa143c5a705a6172409f88ab050b316491b896d126d031e0bf811f0116024c483913f0a363e2c50186cd018e168429380e9050a0ddc315878f0d26218c48c8094850b15dc14285c908fa1652142c8ad101a28a44c2828b1599031e28d86cd120e2c1c67880e90b4611f45db8b69018e19c439d8cfc82ff0a140e0817e850b047c04587b90aee024c5868d130b42149c45b85c90faa22b461d880d109639ac683417f811605fc23e86e482ff024c04587b90aee344c1378b60823f047c0e0809301161efc0bf847d0f8d05fe2bb8d1104de2d7a08fc08b0f7e024c6b3913f1a22149c2d0851b0d661efc2bb8b0b11be11f42e487d5115622b44578c3910e22034403847727ce39ac54a80c3013634145df8339023e04d407889a32735035699794028117022c0e080a08117024c24e828701aa2bac24585770616168429385c9115622b44068887050a2a54045884b1705035614380d50aee024c5748c93170e1684293817e850f127405080d501260a1c2458aeb0aee282c4df8593277232542d085c9115622b4406888701163232143c0d5194502fe05f83b1087e10dc3f5417f952a203445683b681fb223470940bf9016222c40740a1967a03540bf913f093a49ec54b861b0ce20df40c5877b0aee024c2d380bf0d5619a433280a10916325429381410b920b4c45588ad06fe0e3c91b888d10d21e9c1ad8b210e92030c27c855108a2026c37a80fd060e0a1c5eb40a1992602840a085270b4e1dec2bb85c905a622ac531837f071e48dc94f835b17aa2c841839246817f05fc89f849d0aee024c05f848b24f61a3c54b861b06fa062c9d78c9502820b4c1bf838f07162f5c624823113e61b544b740bf81aa44fc24e809319262a5c3928577014202e437a81070282149c169881d071e0e2c6458bd5017e311a24ec0d514350ede05085c886172e144628c808407212c5d7417f81aa) (ReplayFast.packedGroup 6 0x225411c82810e1a18f431541478b86051c44942d3a5ee07ca10fc23106e62b2a0a3c1c1108e0494343411f902e3c7a048c0cb024e0254048821f08c60e0c3df87b909ce296455e8abf06ee375408f884b154a304c54393c1028e15fc1694463951e087e04880cb024e025423185c3038e087c097852712ee041c1d2877288c7118c250812e88c7087c1c7812f1bf214ec64685270282323c16989d310361f5c40c81890b42126450b8bcf08c6321229dcdf91951087e29d812e8123286c343809126c2168a048ca1b141602542e181c706ee032c09380950316166c28a8a9724f61ce439985910732087c04886690dea27cc168889e8b23139c4258a9706ee05841c7870b0b22168e04581508b231bdc05d810705ae139c2e18543278216840a08b151f6a43441d28241171114565ac87c1167913660978ab284d7049455040cb84d6032c26c808b1565136613580cb19c109ae0658092835b136428a40cb819606b413587bf1bf23442135cc95019716440d681270b4637e42e18cb30196132c6fc88df0b4e229440c9237101a22ac2df40cb86e644ec05e826b019516fe6fc8aeb13c62e2c0ce81070b7e493463684810b9214c454745bf8d722a3a2d1cdf90b8632cc42a87ab0ea2132c62493bb06ea0e3c2d386f7020e2a3c09f8323162916460d680950a7737e4264cb3d0f7e2d7a250c5c30941130636f86370e2512863a881c6835b049c04a81ad1a160e6e3e08c94835b06b404985c31126098e9b0943e835b170c44987c1167a06b443a8150835b4d841468b888327208c0ee4127824e2f0a0acc17702e2507a093c12709922f5a093c1271bf2053e4428bd6824f04bc53a40dd849609240994095812a064c5eb4095812a064c60f40d9919606b4720409584c6064c54781c1024a025433681c110aa049204ac1c1024a170c06c812701ba07040928095029e02cc1cd4095838202540ac93af0b8627842a188df0a363e2c2d186c90d9a246435c880d115a17242408c6d0caa34da06cc1c1024a170c06c81279142224a06cc0f9038204942df877b031a025446f8aeb1892146c7c5857b17161b2436687490fba16442508d590ede260438c853b020e049c0ce80d9101604d441f84c08fbb3e2c3a4851b0d92168c0e08125073e4eec4358995191a1ae464a84990fb921ae0e08aeb0af61a542d186b9101a22b42e48481075231b229dc567271512862df839f0ef6063477584a1085a10ac29d88b110d6004c00780b7024e231495586950e6a28744f28e2b0d9a192a435c86b01b103f607e8e6681b30ce463380d88d7332346548a8515d51ade2938a8e8aeb1afc35b43b98d72321a131c19307720ddc091c123018e2a3a0c9c19304c61efc2ba869b150115d6614808b1505098e13181930aea1f0461b859d9f16165c4d286e50d321c642ce87448aeb064c393426383261ee461d40dd81ba4b620c9c57504c6064c0e08125149d064e0c981250f7229e446a87c114e5235604a87bf14ed098e2ba88d5121e22843e08262921f235404a888491ab1ee460848858f7e303a3e6ca9514c119b605e83731f16146c31f89d68aeb15d43e681c1012a2214092866c910b1f34423c377024521063de8b088f9b288c26587bf157a21541db4763876e2af2265c7bf0e99053e0a78c6682b30e7c7448b990eca05644d044a18b7e1dec0c68eeb085a10ac25089f913ca211c4fa8b9d024e132a2bacd670f821ee450583771baa15d2393c7bf187115d62ba869b824a3b9c06345759572025455f41238246375450544f98af615d458144118f7e2c2a132c9b91529098e3df8c0c8363062409f82630362099c132884087cf280c659439b9f160c563b1875d0cfe04ca186c2a10eee380c3e68818842f085c81441fd83fa097612e8411091509761ff840b081a3d720fecf811ee906fe00883e6821b02140418028817323541bd8779017222140c681bf0462273c070839b137a3584086827d01ca02d42ff864300e2256407184f90aaa4fca0dfc8d5110a070405c892706f61de46fd8e451096097434d80e90f3a1e1c72e85570aaa24b4186833303fa1c9c18a81bf0692096c057886b020a17fc06c80ef0e1e1c4c53f9362837f06344a381bf046621aa18ac31518b506fe08280d9037d1c9e45992b504ae06941a4890e861b24b45f88233061a1c9a496c0b51a651c9e11983970aaa155c4968ba501ba06fa186c3971166069405a892d06190c563b68d1f0a8624e48e3430d854a0b4409583150e4e0c3212ec0b911aa221412e8e82921f03ac0df47a79c8a1a6c3d3879c910b22140e340cb8692032a442c8d50b361e1c49a47ff86c617f23e3c63f04a11c9e00d88ea856315742b287ff11a104060078128817323543e380b91766071c44287270092289c118818d01c20e6c15889bc81733a0c05c87c7073a2354118837b0ef2071c07085bf020102e63e388d501721bd4118890f00962fbc0f5494181d6096a49cccff12cd1f1e3e38c9c926b327414d8d16924f23549b083c8922b044c2c08a4c812b047c1bb851b02ca1b3404a47a78e1e1ccc44a46e58d32241c6ea873b067a1b3437287a68e6f164c3c6870f0e6e1cc444a491381b64df241dd32f257d1f361b3883b24fa1f32484c6d1050e247c47448d5993a0a545dd48c5816604ca45dc09b026522be00d800f27a5)) (q (ReplayFast.packedGroup 6 0x1ea446f84270d660cf43da86f70b8e041ca1841af8046022a0a8c0c7192a028650780ca81231204295408b81262a2c0458c748047170c011875101421f04048826b183d0286048802304d630da04ac3710eea05040c384990226399ca0f880b246e22342d481af164102460488023014216843438527012a1f04642830b15d502562e18893037a4d843438b09177a025462e888b19ea170c449839d0b42148413281510b2e340465b87250f1a1e4434f8863253e1ea4491855f03a109962bd8264824b2cd427a8b12812b15ec0924091814202543e08aeb0122008c2d086870d6e307c3ea848519090c2e24287d4812b0254011826384c606f2092c5270615045e19f9406812b286c011c0a1012a0d9c0118df9024a0eda011c367012a028408b87b90046164c3c386a70a76049434c828b0e6e3042011c117014202543dc8b0d0af630ec1b385a109ce341c9ec89df196e203439288ad0b9226943dc88b70045045e1b380950142168435b8aeb022e2a3c092838f8b261a643c6838f18da48bc2fa86530e250e4623b80e918310e3e2c987870d4e0e3c0118391090232121c8c5930d3215ec3c386a70b9222b440688bb28190e3e2bd8a00822f0d9c05084e7022e165c34c878d0e4a4ee46468aeb09320e3a08bc367012a028427393b9191a126457581170d4e1e74392838f898a307a08bc0a1012a2bac0c38c8d0932139c9dc802313c216846558777183e045c863880b101e20344228889115a10d42e443678b860254659431da5e203c2074c111022a2b92063c727183d025604a80a1229102560508095018e09ac50180e914b21b9409240c7818e028404a809101d2164c3728787024a1692074c0a1012a170c074859d038d03a609684e72782170c2a1831d0b42049452c8aa515622a040748117155629946f48680863b2b1452b859d0d35025606387bf0142168420882b109920e4429381251406146c04a86c911be1f541858481063a3182063c0a106ce031c0928a8e86cf02841b3857b0b421adc15884c9024a280c28d80950d92237c3ea830b0902312418ec31d0752252a185c14306150d9e5288ac3024a1674208412f98a622945e640c78b3a2cf2050c12f0b861d440638ee701420244097927b152e0df42cd84e70b860d9c05d86f70d0e145494e852702821eec1cc88630f52158422c40e181c21c2c1c7943116e20a3460e438f98ba0a345bd4367837a04be063859b0f0e1e7c097866e818f286c2e18cb30142031c05d81c1029e024442a84cb09920e3c15889d31032221c0a084e7183e2e2411783670d824acc2b0871d07320c543d4471d983e13240c48161189226a419782a11bf91b0660f899d191e4e84646431d98da1efc66740e1824e2f14a188a68818f0c7404582b08143139c0e080c70eae0df43ca80a10f821c749b086f701c21a1c28a86c1020e31ac61b471d8f2a06f60a8808b0d0d028606387570f2a49ec54b861b06fa0e743bd81c10316139c2e180a126c21bdc34680e10d0e145435b929d02821eec445891913e61d144b487a90e3a06f441b47bb82c226a419790e681431e540e0815101421a1a3cac37d12111d5e50d80c725d615542b082b10eae04ba063c795018e14ea3caca8f018f170c65980c70b861e7c3a843b98aea0ee2047c77b073a087c072808f156a19c4350879500a622d2100c39504010f9e1f388928823104457547b58b62297a3d8c5811ca10ea634a83a88b3b37e42ce425d8a3e09723c9c8552759028621980a08ea3282c741466d870a19b210fc0b5043d121e0c7848681230acc04840cb8566032a045c43301151cf62aa8a2e8e73063c4c8472b91721e920e9c77d03a51bd69ee80028ad315a41228fc48ad315a48ad46b9991a0ed463646778b42169c59c45218a423402336c393071e2f62334d21523b6112c80145a3981e229467c459987320c5a2bcc64525e1143e884921309d647fa135c2b304d511be5da8677177106be0d7846f09ed0f3e31d865c872315e42bd8b0a850f089c1128f7684d7024413582870d0e1b0c3d387b0850f09ac1b982b3012208c42e1828726c244ec4494287825e168a12dc77b073a03941b980bd04b648fc488425b86e608c405e8237043e096c5158391005109ae070826b025e0ac4159809101c20f3c47486d106ee247c14343cf81c209ac09783b78a762a3a158ca8f0f7e2af2135c6690b3203846fc82b30122170c65992eb0ac21d5a0fcc1f7132d03860fc80e1076e1eea070c1f9056602441bb83cf01c20a941ce82b1228e1a1c4af812481c307e41e7809310964f0407082b3012209ac4af926f0e550f3e06387b484d704941e78a590b4e143c2e488ab115a48dc406826b17c22a1a135c09304d61f3452a41f98b86224c159809106ee1e4c2cb868d089e08dc33480bb1416349c36a80df03f119a6070913e846f08dc06d842d016202621c8c0df072118ae1b694328aef17942f3881c896b48bc36b447d8cea1d4a1e7c57b0aee294a1acd3e308fa12d41ac83ce8b7f0f8c720459181de28b22bfc28104fa18dc1ab414799d6044c57d412381de1162070c2b30122051c50180e1025e1ec41bb81230a771ee455f44d98e7a2afa250c11b0cfe0ea44b2404f808a013a231d10109e647d211cc09309b103861598091028e03842e183e706ee1a6474d87390e66) (q (ReplayFast.packedGroup 6 0x262a3bfc69f1aa51dde0a781c515d51d96688899f1a091d8e3db8b628ec3196421b865e8eaf1e940a847518f7a339a3a6c32b19451c9e0a0941e8e3b2a3c3de8abc877743947a6816f2371088e36d91af236a0ff41dd421788da3dba105c20b1e06411410490348417085c77f820b1df9085e11182168e1726646a146f780064fdc92b8f3c8d83279427846b787320542353c77b02a10eb61db83ac8d3705046ae89d28a671edc58643b98a663332065c3b90196329a27fc3991232265c27f468785c20a9419945a98f6e2c3a2a3c3331a9a0cd21fecbed236d0d4e1cc8546839f16a41fe8353039d1a0688190fd07d643d2191c32b0646312233bd1a5237a10fc7f345e1860e04fc5a245c986660b622e3d1c31fd210fc8d545c395d602e464a45b9824e2d6a2d7cb590f7a2d7a2d4c3fd0b52100c1f58f6a8b533d741fb91d08b4f229c71889ca8773032c1dc8bd886ab0d542d7442f888a10f47f84099846602bc04c842f149516865e594028b3b16dc1a48231046a26c4778459ba22e0f222cbc57b0afb008c449457b838a2c222bacc37022a2c0215ac3950569157e2c68a928a8717fc601453b80461b8444743b783860eda21ac7bd199d0ede01183b70f7a10d2299c7b719a1148e2d88522836b16cc1c98d5d036914c63928d7c8a5b1794844452ba20646ec0b490bc8a4f149c84090e902e63c82293c527214a059c7a9452782da05a4789411f8a4e047c0bc81771e0d149e78b90e702ea41e225ad287096914860a08143165d14666f181671c0d14563778bea8a1b19fc46244f9829e055e147815686b70dcc1ad89f71a7602d426244cfa77a4bea265d21b202610fc8f844c9a236083c79744c5867e3892255c5b103691256201849483f30e543b381f8802f10a42be83b508f6005a05cc5ad028224aa011c02301710f2601183c8892b008c2f044938046133a248c0230fed122e0118d1c890b008c24a44818046124a232c0230f85115e0118532886b008c634442780462eea208c02309210f960118d16876f008c66443ad804633121d5c02319950e7e0118cc68737224c95b8150871f01cc03284208713087410d8d5e8703426486e816b232d0df62e5857086d714942fe4367a15a0cee85e83ef21690c6e15c8aea86171ecc58642ed825a28ec2a242bd999e1ecc66842bb90822c2a15ccb0d0f662c2a158c231272a4922142c011001e087c07340c98eca0322141c7611bd509b604c810c817f044c2c08525093216b40c480be84d72254132c3570505098e40f85b311f9097630a936a847f2cfc3d78b3a8473325c3d78c92845f1df43bf825083fb050440941d196661ef45a341bd873a3bc20d9c33d04d906be03483e4831b32bc12182451f79062e01180b9196503860708b5282cb07f412e81650916100c8f24165881e4faa0abc023181105460a881570f7a1ecc692415799461ebc65541519a4634a43db8ca8829f008c64e414b8f66341a093c7bd0f662d72065c575019503863db8b4e81972f5435a8bd0819326b428b40c7827a03240d940bb8c7a0c4a050c5550abe2df426e4093a0e241a42749062812301940af408b81da0002011c5c301161d4465980910f72008c6fc93610f3e269461d86a702ae2c343928abf064e12ac088880f107a0af2011c0910f72022c01180931a2502462e1808b19661d440d78df90f3e269460f8aeb0e4a2a3c255880f107a225c0508091189102860458a8f0b861d446598023192a06bc4c3879f15d60e3c3fd853118d9024604585c30ea232cc0d7879f15d637e460f8023192a261c64289a50e4a165c34c8c8d025a4eec7e5809114761314636849717ba115c099842d016e02cc08689ad07b21474210865508c9022e01185c30116224c05087c11a16031c05d80cb186d02ee050808b0f82170c44980c726c22ef41b080231a161eac62e83810b760acc150831b01762c240c3857b0d0e0cbc13184ab05720e743ed8243047e1ea419d80e11cf502ee04580a10f82008c68587ab18ba0c6c15085c31126031c9b08bbd06c207041be8a970a2a1bdc39286870b4e0aec69040a18b86022c4498023014202ec0638c1f0197219c06540bb8046022c05087ab0176049c28a86870b4e312457589251a41049e05d85c30116224c06385970566008c05087ab0b7606347c5839f0d0e0cbc4d480e1075a04b49dd80e92142052c286890481c31a7c34689e48177031c2e1808b11264d84159802301421eac2dd81c106fa49ec05d85150dee1a7c34685a7020e16e44f289950a320e7428f80e0818f022c0de40a18736324a045c02301161efc0a780a1047237e49b08c3516ee283c14581268143031c0508d10829f022c011814f120e08e43728dd5134a16749b0879f0d3213e419e87250266026c0e88cfd16ae2edc583940d05da0a14405414f8116008c3df8d11141e053c0a888550e99054604587bf0ec5022e011808b02a2062c0b28c1e8317306c0658a030f4e37e442587950cee2e1463a93b919020994573408b8046062c4838c95011637544d28699067a07461d5899483170acc0118c95141e1eac0a78c4905420e240d7818b13c60dac208818713520ac415c84ab03b21f6c4b58b89045e0cec3ba8ca8831706bc0118c950f563124507814f0b761dec0c581c10992169c158852d0a4632343a48eeb16e6) (ReplayFast.packedGroup 6 0x1e4419c8163015e039c037802323e6247436d8847037e1c943d380af00464d840e291f306f61de407585cb079204ac91f92630ce21a3c21885712572125c256853d04b630943ca851f19c608cc0898d0084672c0c00b8afa815f1e9c1bd8191015e08cc12a89470f220b140e941638672211c01191f30f4e0dec3bc834b02c6025c2e587910ae24ae4256853d0a0e197c0e741638672211c073806f103e073c1a5837d0e66008c8f987a7093a0d2c9b087790cbe196429e85ef02c5218e68081130b2d0df601187a7039e12749b087790e8a3f2c38d843106f9211e010801b01cd21062b38431020a0b5c7e5483d9ea620e685281752389207e3d3837b0f21109685d907d02de3c3a0b2c165084a096a40ec7b71a0d205e2118c948ff7165c6858d0116b224cc65147f7967a1edc5b047eb82821f764ae8c948fb715d414d80e88fab096c32f81648f9b122412d46ed8e061bb48df47c38f820cac6468c95122a2cf23e0c7010f7f1c148dd47bb8ea6165a377d1bb0dde47223dcc2b104de15d40748489074a256a3cac7050de23dec8ef83f123f51e1e3828461866211844e447538a661dda394cc1f0e1b1edc61d46e59a02044c58446d5804647cc36a81411a151b5601191f316b11b0e59d8141192505c60b4817102da3c422f0cc37064e328a2dec66d274d16566718597004a328a2a7c4451b9114ee28581ce89fb03bc0e744a5894a138a26bc5cf0f22135c2a2419b8b0a245c0cd44fb9eea05c478e44bf83be197c97e81ce8917159c2548aed00510de693d837888a70f8c978827c878f0f1c12d44358222044c5ba43e787ce0f82211c52519190f9e5c88e7524e90ee67a590e302ce42721dbc3b71f82090c7fe43b7848209148a2432395e2044473c431f86460c7c54743b58f2a4cec7a483f7233901fe03f825a875b070c01183e6875735c40e7439f8cee3f7c21e8fe2839f10840e7825a86bf0ed412d42a189fa153c27d41b185420e14193835f03610c5618a8a7086f349940964367822230da15ec69d0e250a4e0e2802284b7096c66882bd18d9096e1b3839f18da096c6668c07051e2f8a12dcc6d086a0e7c2c6825b17261e1c48e8ccd073a0a4c5f1425b96860de465a839f04b6333460381c517c62bd42ca8cbc84b70e7c12d8379196a13d465e4379873e0de463683ab26c218245c985450dca0a6466643ab87562e4c667839f05162f8c60387bd19990eae636843510aa33321bccc6d073e162c54d85b5057a070c4cf85cf19a22d0c66081c50a3e1eac57a8c4b288a0d8c4d7436783860e7a15ec39f0f2e0ee415e91f3052a2e4a1adc55726310d662da895085630ac41b343398386008a19bd1f300450ac615890b907d642c2158c3f505610cb62f0910321e20fbc87c42b1880242aa141c44b088a42b212dc1c515e9058e21884ad06f9040e716802281f30bfc038932301f2058c3fa82ff00e24a4c32486470c860d6408185bd0a26155c2e787110759040e0ae81030a2616d41cf40f982c60bfc07c8d470b7a4bbc52492fc81f30bfc0388ef325ea058c9bc935d11ba290c07c87f50aae040c0ae8a49065a021c020821f0386116429d8023118e1c341f240f982c60bfc03885bb01f20a0c99140f98b7601c407c81ad020605720b1c3e322a60ac412d87f502c6108c1db42b18fea058c211825b199a0ac43fa8d7b05620bfc07c816085631fd40b1842304b60ac417f88d285630eac24541638fea0bfc20e816284b71fd417f83e902c60d6212cd30f0a3902b62c28887101a399c089852509320cdc056883883c301bc5c840e58296341204ccc371a461ca4680408f8d86096c047839d043e1dec0728ab524f21b4c1bc809903a30aec57540998132023c36181d119520a6c67b41d181321b0c67a87bd190902663dc821f0ef60e740728ab50462023c12d83730d8602641ad84bf1cc649e4158809b02321b540e885b10672161c3a9842912f62044436847d08a619c412b81e10cb22764199825888a71dd42c3818712f6202c4228497102221b491b85b70ef6014c71b84530ae2317425985891a422aba3a9c25b04621dec1ce808f06e61b0c10f80e5156a02641ad84bf24f20ac404d81d106721eec61f85b112f61d4c40547bb8f7a338a19cc08f04b61b0c6548339053633923a9d2370ea50ce60e8808f195216c41ce8231043e1dec0728ab504b60dcc361809906b612fc93c82b10136154c40592370672317c3a9cd2107910ce6047829b1951074610f877b073a039455a823104fa023c12d83730d8602641ad807106722d7c10f877b073a039455a823104fa023c12d83730d8602641ad807106720744361825b06e6023c1ce821f0ef6039455a92790562026c118827d01320d6c038833916b2161c33a875310de20544bd47b9811e1b0c449435b940a0d6a1d5d14b07550cee19d895a8d0334948878c5c8bc31a0420083f521dd076e0ed814102862cb2183c5e1060e313a1d9c5e90765069e11781a68917008c24547b59986083c65f47a78b1a008a3cfc027010d1c8e10c821d23450abe39182af02bd12fe1ca915e856f12fc15b8241088d1e761ca87ea8d4f10fc60a925f09090e463bc86a681d30e440748ad88aeb30dc08885748f2b467c8d683f11e990cee295833b215a05a4878433b87de100419d816921f1074e3c8926303a6)))) (q (q (ReplayFast.packedGroup 6 0x56e1ff825a81bf056c06f81f50f390a7e0df8847025502be05783ba84a714bc12d41b18362302c1478ca28363094c69182a71612161c6518775056206c461b83e50ef60c8409f838b073a06f467a87490b62348440c881b101a210c9f382ef01360a7c162923f11690b16651829517790a9e0e283e4836306c41538c0a85630544129cca304a60ac469282c5000e2ef2162ce03103220341f2836110963404733857a8563094c1bb83e513e20ac2129cc3704a6349415382b1800e50fa153c3e5037a1d242918cf484a730dc651832107ca0e2c0c48007038a2ef45848111061906ee9318a330f1905be0dd8800823f047c0b741718c9201d4467411f82e2047a119c1cf1dde1c420bdc6370b1a34642e5853f0cae1c1c3c6873b099a4e22070c00304363d3206dc0650f3d02fe55a82808043008409440178026006c0434015863e48f41944007800e01e401191f3017e147c9b083c901c2005400b884b0b2e0d9c0654017804602fc9b091f30ef20dec3d3800701de172c3c892630d1e038400a8ce30792070c0e2801704aa011495480db0a8a1ce47c6825b0e9a021c03482b112b611ec0a340db8a3e008c29e874d0ff5005e3bc837b0f4e008c8f9800701de02fc2e593610f22498c34780e1002a1c941e48671247e0714439859d2572256400b853d01b5005e1aa849704621b6c4398ce30792147c12d85450e72141c281864b00ce1b9c02182b1028e005c23d8bfd1a061afc69a40e18836197a00ac00706f61e9c011879101de47cc00a85fb0b3a0954954817a802b0384011800701da47cc36d801504570ccc0bdc31f0f8103861bd87a7004602fc3c8872526c20f2493186a10b96001c077923f038601e40e291f30ef205ec12a84c510e616741aa84d325721d1411980850a7a03fc16c83190ea6038401181c5045508ce1bd87a7004602fc3c892630b96001c077923f0ef24d840bd825510e6134c95c895906aa47cc2ce83c901da071412d85450a0e140c32580670916010c158822b8ea6044c40e8c8c82f702fc003837b0f4e008c3c892630d1e4d842e581c523e61de402292a902f608ac4cf8739104e08cc03480868467096c1e482b10f7212fc327832d02d21bba115c22b000e008c0bd825b017e0dec3d393610792172c0e291f3229a151426b884b05621eec0888728845705ec12d837b0f4e008c05f8791000e4aa49b083c924c61a8434785cb038617ec3d289e50d82135c0b0833b065a1224183417b86f61e9c0118791000e4aa4931824b01de48fc99882c5128e0dfc0bd85fb063e088e37686ee82f7008c05f853d0a7e0dec3d387910e4a4d841e481c3038a1f0c3a940bf86f602fc4bc83c88197165c6718c370bc2161473c9414817f008c0e1860923e6001c9b087a70b9e16d4111817b01da0c7c00a822b0db60cac6468c79192a205c59e80cb241e3b6405f422b86561dda0bdc02323e60714304936106f61e9c3c887250b9e16d411180db0ea6008c8f981c5000e01e40e1860926c20dec3d387910e4a173c2da822301b603840898253191903860bd80e10a4a08cc21140e18306200c4029237110e1ec40708b3711ca3242070c77301c105ee0bd8805101a3254735881c82f705ec3f58b5681b7165c6718d0110c6161406d85948447008c3d385cf0b6a0dec93186a106b61e449b08609000e03b407781c300f247cc54e884b066a0ca40f582550462088c2cb8ce3186e16140889415101e201c36a817a84471b6c37687bf049a197c84592ff09ba0fa455382230e0a09a48df8fe304564132142c1131919094e11981130f7508ce40e8d0082df047c51e816b02de3c220e9c73118c905e63b08164815f13ec0bc8c04800f1e9c0038165093a008c8f980af0c7619620b1ca35084a05ac0ba8f1c81b7203c44493211a1502d63d385db004502be003802323e6107c3ea40078f4e008c1bd8779000e03c42e592630f2219c434786a10dd2014c2698571257214141288097016a276c05740b5804647cc00387a706f6498c0788253016a1e4433880530b961de437484d3038a15c407f86a125721d1434782510a0a025c06d82d906324d841e481c30f0e147c3fd40db854e0d44057c507131d025e324863d039d001e00381d3015e025c06f8a0501b608c49b087a706f602d410f8a2b24921a3c4b98790800f001c057809701be281406d802304620eb4014848704660cbc4d4816302c214f4285827b876a096a0b1c7a706f603ac515879102c64da43a24233812e037c06d8029090e001c0e98a0500460dec4f88231075a4d848f987a70ef227dc4ff827b04661ce40b083330b920b743b683c9059e0c7c07582570a2a338c34085c684af3d548758167214d08ce04b8487015e036c11883ad26c2008c8f9837b0bce17bc3478cdd04ae2f9c42081610cb214ea003c1d3015e025c06f8a0501b608c41d69361004607143d3837b0ef204b414289ff0052001c07f85710862199c66e884104ad074e2e5802282c70dec1a382a703a502be04b80df01b6008c9b091f30f4e14e429f83df039e127432b85ef0862172c50287a706f61de40b14097804602bc29c853f14421e9c01180af06f608cc50281c30ef2039c04b85cb02c508ce3d381cf093a008c057853f23e6195c2f7936106f61de400c843101d6172c91f816389a61e42057c7a706f6) (ReplayFast.packedGroup 6 0x182438e45c7829e162c31b8149245e1b62146c14f0b1618dc25a417f957e171c1e486e10f6e0a340bf936114b5189e313814e8387070c0a747eba14a0e7c13744db85a2136c75242d985b23212192c329064907160e2814e8fbb053c2da86470c9214723e8d0f523e213cc8e847c7a1e243e41f791028da342c487a816b23c908fe0348b90824f049c11f466184fe078413e457d87c2073a2aad25b089d13064b1814f829e15f2213c903044a353a161c2df154e32e208bc33f022e0b0c18741c791964cc472041c1a256435417f818a835706146b8871283173cc4107911c82af1304387414f829e055c0e081c703161b4438892b10aaa23442138661244625f40d5806d0bd51f0e0fd811b1c2d1efe8ab8a990e251d2e38889ed039d108e1f58f1a854316c41e3842308162a7c150472d881a056c79382051e7115a62b4801f173d02ee32e9353017517b620683f302b63d5a2d5c35f0b0a044c1298a851022203c43688891ad912662c5841b0b9e03bc2b0926887170e2c5fd43f18642314a150c5b1081605041e382a1274a11ca1d8c9070bd906d62058772830f05040da417d8b6204fc6ae8d20815b14942c08113093216ac0c3814107262394a0e89ef149a206440d874b101a221c40387d70762130c0be84f7015a183c01c83f108721f4439647bb872602e2341c6830fde28da27cd30b05bd07060e084f88ec3115c92f84388e871d0c3b044bf849a1eec25f815b07e6474a3ddd20d23ce0fac90147b9a3da243490a47b59e1242741f8909a8f63112c123c247173d101e8cf91b9080e3d323d4d19f235a0fc47a6479f9e4a0fc489247958f0632a23c8cc83019a2cea3c6cc6118921ef462e4787991a1db668287bd1a010f5603083d487f71db48ec8f5907f647323b6c76d080e0fc48fa476d9ece0fb47ba47618ec247723b1c6150c2e040a3b0d1f907e23de23a9d3071e7d1d1615d8ae88e871d0c1f583f71ebd1d0e8e984031ed91cc623b83eb08f91c2e59c813f18891bbe38881e1039d1a1e34383348cf3434c4cb4409881219e420184011ea110268cf8f4d081246ea33ccf4907fe468a24bcc8d0dc231e433c87cd092d1bb603f84251eed1b9e5c38c8b15d21d34371c36d0989125e1af84968dab01fc0c045b9a65e399a093c1270ec616e211fc23f16811b2e1f890f88407080c5bb46c18f6e2a3a33ccca3171219e463c45838b0647f47be83f123c11afe1d993528d4f48542018f868d4310042048f788d2317c42f2812103751a3e9b392fa8c1b183430991dc861b0c3420782d88b07160c8ea83f71ec5160e201858283e32fa40f88c4c8d030ed4096899d215119de19584c48a9f338c1cfc6770a9e0e7a21dc43b0f51195e1b183611599194658281110c9f30cc0898ade886b10d4566464b8d7217ba301c43f0bdd17ee2c4858b09ce059431d84cf0cba18542fd8253093a052c3b245fb80fe3d6c7c185ef06be1d922f7c30d18f1178e1428aea83f307e4073447b82ca217c23d45578aaa155c96f851289f3178c27c4427852a109a2f1c3ad038d17768dd919f07de46b2228c585152a41dc228445f88be1ed22edcdf90a1d081e20b8415040d172619e93508b8f1edc53445bb88ce11a4829459d8dfa00ca2cac62d08ce1bcc1fe450f8d962a3a276c3950462398a231c50f08c613b427490f88b273d941f58f728b1b478c8ff83f11efd160e7b883eb1ef911ae23580228af71b3c36489988abf2e248f98ca28a7738c40e7452f800e291a294c615259d148e1ad85e287fb0f4442e887d08a5068e0d18f8485632db40518ad484ab289412a91af09e6471a12ac4eb07f908e612a82390f6e0ac212acd151286326210fc2a506e648fc118821f10a60e540ea825489b313645594515887e112c7bc44fb887a3bda26bc161004e4b8437144d3891a061493440ffa19203fc16e44cd82b63d3a07fc0ff1b291316129807f0bf912a629e85dc819312a406444bfa3f20fb48ee436f86e20dbc5664451814619f422844ad8e321f1a24ec2531919125e8ed927323b9125655c8b09194630dc68581110ee5122e0cc8cd48913109468541b386924d3c0d9443b88764a22243cff7200213ac7d94485890a121c8f083ed2421121e1f983eb23d5121690391d502b647f2241c6f50ad20fcc1db4481884a2d6223ed189040a450a23dc603193e0f940ad8477a2f6081489a43e987d2194222bc3e90909114e1f48480889f0fa499443bd87d20ef221cc3e92585104e1f4845687a70fa41e943d187d20f421e6c3e90799096e209825a880f101c12d44258c9e096a204c40904b51016202825a8847120c12d440f88f6096a201c40304b51006200825a881b103412d440b8a52096a1fdc3fb04b50fe61fc825a87ef0fdc12d43f587ea096a1f9c3f304b50fc61f8825a87df0fbc12d43ed87da096a1f5c3eb04b50ffe207825a87cb102c12d43dfa506114a1ddc69109a103262dd80c8876b03a423b432d8c6a0cb21cec4010d4d0df62c1847c806700cc24a437ba5621c2a063c5b1018d074e2c981d284bb1c1c12e43678f4e113a011c55f00450d561ca8836845f08bc5044351845e260219dcc6f039d0cb6030843903e50c3667487b319cd0bbe60887b3181d0b6667d87b319f10a0e85f82831f450b163ee8d0a8563250c686410180360402153c0270e85)) (q (ReplayFast.packedGroup 6 0x574048808900c905768008fef07d63fe2048c3a7039a00ac97e4065874e03bc46280730ad21b8403285d90ba218d431791f5239e3fe4902843f0e0e12fc122868280cb0e9c07788c5039a01cc0e1809100ca081497e804522810196032846909ca0b9400b815c81230e9c00b8073074e03bc46291f52002099c02c81cd00ca15a40e1809102ba139c172832d03e611c4415920f0fd21c1c25f801f146d07361d380ef118a058c45d83c900e60adc8ec900120d244048fa80390112016c0e6918d04ce0b4e31a813987da04dc09c82d287db072c3e787cb105e1fcc0f9813f019d07360779001011200e403c8cdf0a6e12640e68043039242ec13881690fce208c5cd80a519a6112419142b7874e03bc462816311760f240398569056e41647f790f3239e0224234814322f2019c66f93a90a6e44cc130802b0086072400680f5215d050e234805b04ce1394069814325e621741ea42b7874e03bc462816311760f2403985690dc20fac8328ff921f6022401c843f00ae0adc85b80430a6e461c0e58267092217e438384bf146e1f9c3f890cf0f890ade1d380ef118a01cc1f58ff9087e00e40b188bb20ca15a432683ed10c618f466f92fb22820adc24243ed81ea02241d380ef118a058c45d80730ad2072c1338271001a1f9c2fc8a370bf50e9e0b183c90ad20fec203941882c7233c22c40738ad20e9c46280ef00e621546b893070c4501ce1d388c501de0f240398162874f070c1fd80ef08b20f24129840b07e6056c1f683a706b60fec00b85b50a46144c032942d02ba0c0c3c890b487e70fec07784590792070c20685ed07e616d41fd801706b6148c2898065285a057418190ad0f2305dc26c440d8792102c12983a786b633f464a8647103a0cac9a484d880e710340ad80ef07f623440398791074e3c62468d2910ad11e462b480ef07f61e440d148cf899a03bc1fd94190ad1058e2b483fb0c7607143c8840711c250047c28162918b15a422c88bb01e20f242038e2e91770f242b480ed07f6101c69e45fb8e0e12fa2b4c3f902ca127603488a0880f101c2da859b016a1e4431d865d093a185430c856901de17ea203c7ab06660c7c12684069173052c3b2449d84a6039424e48b7818203c23c8c6d32831082e1478791041522c65ea829516d522b6425815091571fec0de85348e1314f45628b0316162be45758afd0e122c1a44fcd0d16b61dcc65443e18da60f822bec1650da615f451081ce9127001c3d381cf113e03c41198892913f07140039405113e073c450d36d0e21227e3d39405039e1a449474897864a0cd4204457d800e071407894050a7215f2449c69105c50de63d3837890eb21d485e488f8f8e10fc877888b87ea43d2443cfaf1f660fac7d84885a30a0fbc8bb4875a16a0fbc8564837a41608448c643f987f220da22cc52f08b215842cd48738386036a2f6d1cd239e0f2412986d319b6103c67643fb87f617b41fd88731eb60fac7b4487387f60fdc20191ce90df1f2c435c82b03e5218e8cb824d230d15a60d2856887f3218c1f283f890c7218c1f9815b23a1218e43191da8fef1fdc5ac486784e243c2431c3ed23ed0fe641b83f9080a4732396c45724be2b4a0c5c18b043608147a1462386621cb479640118022188a42fc52f03224912420c5af167913362da85ce880f101c4208403099921067a4840d23411366420885f07e6136242fd19f07da46b2421c00706ee489a420d1af23720fac8d04837906e47648e783f523c920de41b91f507de482a41bc3eb0802480224cc00307d64502165c61d0595053e24c814e904f254c0a7481fa4ce053a18ac315029d17ee2fd814e8a47148c0a744d389a6053a2afc55f029d15ee2bd814e895312a40a7481d94ba053a0b8c171029d05ee0bd814e891b12340a744df89be053a367c6cf029d0d6e1ad814e86b30d640a747658eca053a2d3c5a7029d205e4ba814e837b06f40a747218e42053a3fdc9cb029d1fbe6b5814e858f0b1c0a7472b99e6053a38fcef1029d1c7649e814e8d83301c0a742138426053a304c609029d191ea14814e8be7508c0a745cfa22e053a2e6ca71029d172e934814e8b6b16d40a745398a72053a29fc53f029d14f629e814e8b1316240a745b78b6e053a2cdc5cf029d163e2e6814e8b17163c0a7452f8b16053a26cc15b2339115606c8ab8824314bc09040d981b20a6454740d98dc2299400382e88193053c22a822b01921b8417484d9000e499c19a80d8896b053c4cc86650d9d07ee92787a48193053c0fd80c90a7a0f8c25a84d9829e0f2437082e90d821a7c34686cf157d12d61e4845509fa04ca0fdc455045505fe2e5814e8193053c22a871d010603240bf81fb2646191ca0d859b0b6a13642f9417f829e032438e8083096a05fc47585b7278912d622a80c903ee0f2c5cc8d368193053c38e8083010a11541e4858b0dc2190c4788ef3046e00a425a80c91a6d166e2cd814e8e3b11540b246aba5e21aaa369c99f029d11560a7871f08aa4adc1e5445587921154846813288ab053c38f86e1079218dc14686d30b6e162c38e867108aa18540de805306a11c760a783c90e3e1b8414686d30b1606f438e8e2d1a3212b238fc71f07921b842e3471f8e3e1b8432f471f829e0f242c5817f0b6e1fbc29e89cb133218e43b7871f0e561c723f7c14f02fe) (q (ReplayFast.packedGroup 6 0x1c93181bb0cbe0d741a1871b0ebe4ae4387851d136e04d407881ed02aa2b34121912f07ee3c9a0aac19f101e22240aa83a501d2131c646415582aa50cc61841738f56040c16c40b1806201d419780b0816f0fac201843d04de3c32058c9a9010302041f584031e9502067a483f7233901de01880df25aa04cc26880b1016e277495d854500ee26b44d4832f0f6a0204121843514c902063cf912280ef00c45ee854509a204cc05b92bb140e147432f86390e1e0cd403b808101b317a432e40818cbe15143b592eb1942109a03bc03117ba14bc2a28a070a3a04cc075922f25aa1eac176875f02ae14340fa807680eb00c432f870f1dde03c403a84d1016e4c1c95d8335084d01d6018865f0e1e3bbc078858f038a1a1419a9291006215142848075280a0c4c08c8007068a26a428386b10d020d2c38f830c80ab1c0490a4031806200bc20d8055066a0c9437c86fd23750156017841b01de04cc19a83250e26153a017c0310a7a147c01784550386071437d85e1092a2d62017c0d9006214fc0e2812d0e260cd4192841502e6427c8cf91ad005e182c02a82350872215c3f2808101c21e4c1374235873e4cdc07041738e2604b43708033213646741da805502e60e7c99b821b224505ce01786e108ae220c3f28081052a09bc42a843481b31b84018853f038a04b419a83251e123d3406c8f48826310f439640d9887a182c01e8760806314fc0188099838a04b2018c13101320f2422a88550e264eb420a8335064a00c485240998a7e05cc3588131046a0bac0e283090a4e0c6406c80990aea059c3829104861308d40e182eb02e614f40b086b7046a0714175853f06120c943ed90a4861308d4175817306121c7c0a842eb82621efc19a88f8846b04c429e81c3004e0cd42934099a17e4314382809884432b140898b5082e7001c3d38131066a3b7447c41318a7e03bc0e28133066a0c9409687eb0791036606f853d1ef21c1429f8d010b2e070c28f81130bfa3c4c1b88379113d00c601880d911f2037c7af8f791e621c1439685151df603ac782805b08d20ff4318863502624c747a1403181b2037c01881730fc621f411a82210866032422b93ec846b00c4104c4d1038335c4099417380aa00bc06f808102ce04cc26880eb1ae223e41998335103e05cc9a387f50b9a0cc4466846905b105ce10d90d48063036402a80df00620f240b98167041214f40e18235220a43a470a859506660cd410d820f221a0a940e090df0592035c98e814506aa03c41249036846b00c40b08027046a23e410789d522e108d69a383350fea0bec2e6881f0062083c0c5919122fa13542f78d6912010886104816702e61f8c43e80df046a088487b91050e0a115c229843f08d23ee40759026846b46f4382845708a60e7c23480eb20a1088606f853d0386058401387f5269a0bec2e6803108be062c19a84d50442207c91e823502ae0542104c17502ce05cc8e2910b0fea083c8cc40d981b2107c06f40d99eda47e406f853f0a7a474c06c8ffd0266070c0e2817f043610fc1e4914504de059c3828619103e43fc67185ef0af6058206cd1d323f2082406c83c9086613443968d71228908260b98167236643fc3fa820f2315037e06f8742837b072408480a3013e1f3c41281dc81bf037c1f686a10d4d037e06f858f00a1037e06f865f25220064a0c85b507da00c41f8859b0a0e10c4335870e81bf197c94894190b6a18ec1718f2b260e0fb42e78133245e229c0de80df1a3219720dec4032322082432e86190005037e09886d3034601347828f431e423c4c31982eb007a037c7c587ab037a099c5e48a670272031458e40df82623d0c17586331e0a01340e1815705b2143c13380df0272031459843f19ac6100c76343eda60e0fb47af91ed22fa0f3c30c8209226d0fb67af83ff23b90f961f283f5080242aa1f2d0b907d642c21d3c089028505de8e1817721810cb62c6859308060fdc8eb42b79956239459e42458e22054210ac3f1190907be19a89970665073633c833282c7070c59e415d9a2632543d98d1082b7255c688409197022ea43d98baa80e718dc3328fc304a216dc30485cf205d0146028809080cb4ad43698aa680a301440f7806507f201a423d406580ca197a028c06500e601440ae815b07ca197c8bd415d80ca45dc202865f231d0146048805107ca056c032845502ba197c1fc90b10da219240bb88dd23450576021853680a30194048845504a6014498383f880a3337c03380650c7a14dc32d8051002e010402186170a861bd4270810317062eb43de8bb0812301943ea407380e62734039809108020574983919682bb01cc0488403049a1d4a048c073260e45e2039c06507f20fec0489179109e18f429b865b00a201046018133003e120c039409181220fec1fc806507d6461c427863d0a6e196c0288041180604cc00f83b700e502461fd83f900ca47648c6884f0c7a14dc24c865b00a201049ee8c030266007c039c21516fd01962b4807302c622ec1d380ef118a07340488065048a47648c6863d19be23740ae8498848b01cc0b188bb074e03bc462809100ca07342b4864d048a218c31e8cdf11ba05748a0424580e6058c45d83a701de23140488065039a15a41f591790c7a337c46e913302bb086426c4091a0b241941f5906880cb01cc1d380ef118a) (ReplayFast.packedGroup 6 0x348bd82611a3500ee29c8081037a011404581c9008600ac29f813b00ee03bc0768873017e12bc01d83e5014a100430990671ff643f421f808900ae03d43e983c2814b08748e8403b8a7202040de804501160724021802b0a7e04ec03b80ef01da21cc03c80bf0386147c32681db035e02ec877825b20aa3fac855805710ca022407a88ef0f8a1f2c3f388230fe602a4052803b081e1114221819501a61e241478ca8817714fc09d808101de14e403b81bd008a070c05f887303b606bc04584af03ca078c05d8447053b0acc19a41af847a0edc30a81ae83c714e40e180bf0a7e020443980ef027601dc0f280bb066a076c0de84bd001e10f421f829d1b160a8c30a863d11da06ba05dc081037a011429f813b0a7201dc0778873079202ec601861503c60edc1948243873e2e7a0f2c3c906660c7c87182431fc1076e1e485390a7e212c69783350652438c7f080bb064506f629f813b010214e403b80ef01da21cc05f81c3079206f44258007066a0ca40f28155011634bc05d865d0c6e076c8718fe106474674121c43f060d076e1f585bb03b643820dec0810a7e021c033813b0a7201dc07780ed10e602fc0bf824306460d149a9865d0c6e1e940de435588d20224272434587920c343908355068a0fac8bd90f51fe20e9c82d435588020fd41089174868b47443018ffa86471a5c656430d86660c7c0aa42438a72020429f83c9027602fc0438067048649fc04581af0c2a01dc184c21d0e61090e03b80ef01da21cc0e2871309aa022c123829d04862e7c2078ba6853b3fcc1f58ffc848f09041238b9f159a10fc04f917d21ee474c0a1905c848f111412341af833e1dc49b18712833f1c442ea870e810302fc09d83c90a7214fc0d7819f01024d4c32e86370ff606f62f7840f05b1020629f80bf037a0f2429c817f027606bc0cf86150c2e037c2c1878319520e94040833506660c3497585cd263a07d49a38c0301d6319c4c741f5851e0a545b741bd8a7e14e409d9419035d067e4258d2f066a0ca432e863b010102fe09d83c90a7214fc05f81af033e212c69783cf03e9067e09d80bf0a7e14e40d794190792070c09d80bf0a7e14e40e281af037a07d414e801906120ccc0cf82fb0fea01ac07880c100fe0cc46aa8d68833f0ccc0bf819f0af6173430c931d06610c261e4813b017e14fc29c81c5035e0a7400c81f5038606f43d4831f0612067c05d8399131a492c45b430980e2272214ec53f038614e42c483090f520c7c14e815f25c2129497d863d13910c260e181bd0a721624199829d0fea057c970846109490a760bf819f25d615ec9d48619066106f60bf85390a7e003c01388e103ea212c0cf92eb037a4ea4027833083eb0cd419487a8837b4bac0df419f8a7214fc35f815d065a01fc78e84f31ecd02fe29f8539027601dc07780ed10e6005c0cf81c5079202fc043800b0ff200ac022808b0392064c0fa870f0e8e0a7437a860d02f6346c5cf8acd0d820a0c08886bf03ba208c19181bd0612418c02f90248613027c184886686473fdc443900b09e60572184c44b013e09c488241f58792067c29f853910e603b407780bf0ff2021c01580450116064c0fa861515e5064e0e4910320d6400c8ed852b217a02241208613066a09c4159819283eb14fc05f80870a7204ec03b80ef01da21cc0cf83c903ea212c151906b23ee016c11a42a38a7e18549a9865d118e3874151834903dd02fe09d85390a7e019c05f829d81de1c4c38786370cba1864601808b053a08148bb429d853a1ec41028fd4853b08148c840bf8792067c29f853910e603b4077813b00ee013403381f506120ccc172884b001e005c370817f046a1854383865d0af602fc1348621118e08f414e91850cc60b6214ec1f3105a20d4177829c846b440c835900323b647dc11a918e861314e429f82eb063e0c4c9e786bf13110bae8b590e51fc641348cf91ad046b18d40448267007204e20fad331066a0ca4045820522d501de0348076835f14ec388419f8c9a0f2429c853f00fe067c51888e3039d067e326819f0a7e0f240d7832b00fe04ec38881c5038605fc29c851f01de07d411a8b5716922b14454858506462c9c4258b5f0f662d849758721162108d609f814118b20a545db80070e4205720fac53f26de1f1a0d7c13b0c9a1c440e183c90a7214fc03f8b3d192a31e40a0819f1e3a03bc9b7888f1f65067e29f83c900fe14e44398235012e28c209dc5390a7e147c0fa819f1946109429f85390792070c0fa851f033e328c32f86fb00aa048411a910305d603b407781af20d6400c8fb91db00720a4464a814102760f1c4b0800c85db001c65442eb8cbe1bb211ac5390a7e21cca0781ce833f0f2414d874d0cbe070c11a91bb066a0ccc4258151108217349a3819f220508d63a6848909020504a01881b100e1b520fac53f03ea08d417587cd0ea10bae29f8ce3081e33d211ac53f19461f3463c41f58a7e197c1e4884b0afa0cd4194815503db01a41f0419f828205ce49f8d0c82ab05541f58401236105568d183f5233902de11282191e4d02c606f881f099e1e542c140779c5e4554388407580ea00c403b80df0792071409680b700620714096807500ee0f24058826f21560fdc78540b18062037c2228441081e151405885b500ea01dc1e4851f0b1e05cc39286b10c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc38986550af60ccc3609083006602140278426806716dc38986550af60c7c1998653037a17dc0e286c121061cac370811902c227f429e89e5094e189c109841907920924019883d087a427c7a68175237100ce0f88033107109268d08f4902ea426a019c1f1006627220f8cf4f1e123cdc25c81f082330a242db87130caa15ec18f83330ca606f42fb86e102322654124814f08320a8c1e442498e26195432981bd0bee046438f81d7132a0a242db857b063e0ccc36090830ef603c4156824921d24394870859d1e2d09261e48333060e109c71d89c903d20924127843d1a95046614485b70e2619542bd83330e1e194c0de81c50d82420c3bd8347067a0d2c3d182a10062106c07a80f10e36163c2b88119055b02f40f4842685430a242db87130caa15ec18f83330e1e0714329872b0dc2084c1ac83c90542107c151c0ef04fa0e7c18342a1a4ea08fc7c2811e851316dc38986550af60ccc0e286530e561b04150871f1f160d1c19e8349053e06fc4238e9705460a241ac92f0854700c44a0922685431b0415081c3037d0a863898653037a1d6c2bc870f0caa17dc0eb84ad0b6e071439586c1051200c49e481c3053d0a26076841e84fb43847d690e521c61534810427193521a02131c39304c6239212dd4031a29091e2099259089d0916160812c842f184c2aa8cd283eb2b243d98ac283db06642e741e5878e32120f1c68f1bf2133a0edc7b316c106f6389870f0caa30f20d7c44509f5065619e871e82d311ac40f40ff8f0603fa01dc27b007605b40b48beb1e1a0fac78541838a42315c09f8b548287050c11c413b874a09ea06dc7c70276036c8774155a13e426c1f5909c80ab1c1437d805482870ba40a08126807700ec87886cb1e3900ee01d83f7080643ba09dc40107d643f207fc64f0566045432840f5a59a03fa06dc88b0f8d0346215842d04a20f7401440bf95a6496c66940bb8a7e191a040c5b50a7a166a020c08103860102054c0a9193d010602083c925fa0114a168017001a036c719850b0f5602fc01580a9174605548188227074a08641bb864b226901060e180db002e38cca1692fd1e2a02440228079026a01043d5845501760714006851f02a21c1400381470e9a1b9c0c083a10fb2200c2d8925080834bf4a168041008a3c540e180171c66071406d80910266003434c87ab01a2143c0548ba302aa0e942f140d1838602fe97e80450177327c5d1808c81530c24398840107ea44ba048c3e510e9020678a81ce8077108c78c400d812214fc01d800d10960cd4192804382aa1772006c53f012200ec052808101da14e4439800d0086172c2158567026602a403387f92716186c05d87111a3612b41798395055a0c4439a8334817705fc29f809100760294021800d0266172c2b380810152019c3fc938b0c3612d40a840a98a7e024401d80a5010203b429c887300f2003402185cb085604cc0e281c302fe147c05480bb062a13fc1cc84550d46186c6d3827d25560d3c08392e30632060c401880510e2223440680bf01a220a414d889e81a3165c14c8acc817f32a44148ae715d22b0c5718141054102ee29c8081001a010c01d853f10e603b404880a502fe02a405d82bd145a022c1848c9e81771b6c5d0879c815302944cc8244814b0ccc18f830d0bb900ee04080ed0a7e14e4439800d008604cc04881c302fe197c30a870710aa1a6432e9353145a18f43d2808b0502143c16c815d078e00ea040c00d0086172c2b38133012205fc29c853f039e197c30a870710aa1a6432e93530c7a1e9416c815d0a1e0f1c03f808114da3634556938a8123010c29c853f144207b407840438a7214fc02180ef02fe506444b884b012213c47188756812338c43884043801a05fc29f84fd0cbe010c04886150e0e1a649a987a50a1d024629f80ef09fa010c32f800d017a162406f870f245e18dc39d92fb0b061e0c2d28ca88087010c00680bd01de070c29c853f0b12147c32f87070c6e281c06f865d25f634bc2c184e30f06041c65481f5074a1b040ae82950ee62c6a040c2d902ba0f1c03f80779e52081479d4043801a03ac0bf853f01de02f41d5853909fa197c38786990d2a19749a9863d0f4a0b640ae83c7119a01fc10b833080770a24102814121b100ae19a832902a900361e485390a7e04ec05f808110e603b40778077037a003c01580450086022c0e4803b07d6029400688871f1e3e8423481691fbe0cd4425809127521b0416c40918a7e020407780bf00760fac0068539037a011404582051fa5003629f813b017e020429c887301da03bc03b81bd0056010c022808b039200ec05283eb001a408c12084690152081486b400d8a7e04ec05f80810a7221cc07680ef00ee06f40158043008a022c0e4803b014a0fac25e800f079200346dc901902d209048248335109602ec31e809111da103c5cf40bb8a7e04ec04083c9017e03bc29c8077037a003c0158043008a022c01d887301da0724052800d07d640640b49049066a212c0e282a3034a091a048c63d275223b43608090801b14fc1f581c90dc211a4044800d0482050c84a80a98c7a19746018ba6801b0224234805f07d603d4138800d0f9621e413087f310b610449d480d10a8211140a083d522fa460c30a9352814b0fac1fa8711061a0f9487a8ff120b60b9407a846906aa) (ReplayFast.packedGroup 6 0x27aca02804684db17bc129803304c61b4c3d581c507920064028826d0e1e1b341268333063e005c32e8ea524ba09bc0aa426d8ce2097430a805316e627ec28186670b1e123a131c5ef04a600cc12bc24f00a1006612985ef0066014400c824f801a040a00cc5ef04a600cc02880190e3e229c2db81c5079234fc389877b0da6279434b81cf0b1e093c39c8ea50122044c57c40198792095c0e187130ce2014c69f803300a20e6413180a51142140400c858f0862123a131c5a7060e036a12bc0330082014212ac7050e02440a129cce30ea231e210ac61b095906b62db8150827f17a494a4111990a04440e18b4c8223044467d86c117ee0e0c0198aab04aa33b4129825718a6085409f87c90359095e55587ab0b9a2fd46784255822233ec124c5b703b716240dac00d0b35044655583870f6633e419b8ba706c20ce45a685b303b633b4369884b052633c46168afd0282500c193941d02222d9c40c81b50b0a147c406848b0e55076e3d98cf906722d3419b8ba706c21e9c55581c515fa02b467880810ced06b60e28afc832b129c2518544831b2d7c0bdc1db1679055e6aa821b041e08940018e4d1cde3ea43fa85188207151402840a1801a0282023c1a5008d03de3f681110571028605080f702060b4432341178b12136c26e40f786b620742c4859b0b3e014401981c503860f2401086b3020e03dc0ae83a519522bac6558b3d04c61e6c39340f781ee028402880330b12166c010815d022e10640b880bb05ae109a08bc25525fe191a07bc0a10b12166c2cf85650ac6014401981c503860f24010825d026a009c0b0845b054a040c08380f7154e4b840788071280a0dcc1d781571b7e0dfc08b82d91392047c234903f041e3c0208fd169041e3d2a08bc1c503860cac59e8aeb283e32a2081c35b103902861ad81c503860284153881c81430d6c40e8051064a0cd401981c50042097408083e70c8e283412a815c804318dc3d3800714d6030419c81690792040c931927b067e0cf41a083430492095c0c687370bea05ec483866b00a2205c1ad930d01420c9408b81610042047a0c6c2570492001c53587a70182498c1a0833d020618dc0b4876303761c640ca826d00a24c4c1928edd07be063420f411f823e04140d6426d8062151212bc7a70c6e1d8c040865c8493030431b81690669090e50a8ce283e3321c5c68aef194e13d463e40c1800e29ac40f80c0838f427c784859d0491063607780468183001c535865f0062182489340218042011e0c682428043011c01080c0836710a42d88473136621da0d6c0ef01da09b20cac7a7032a498a097c325083614f437080312662022c07ac08d0e460874396843f1fc901764638d2b0ed100ce07a80330b6e06b4383833506f6017434e93ad029e109a02ec5b70e5603d40e281ad0caa15ec19a865300661c1c3fd9289067a071c358827106f60c9409681c30f2e1b841e4805d0b1e04bc273875b118623cc213841901da07c40d98213235a11b4825421388ce11c482641f1a2e6081489641b38366235c430888108a646b431683cc83670a3c362412f87920cf42db857b02c204bc08f80ef036501762db81ad00661c1c1bd80f5064a0cd432a857b0e56071409681c30dc202042cd81610836105412b8beb07720174233862d07f9071e3d383b0835b16dc07a80330d8206b42e6832f1a86071a0d6c1ad01ea0cd20d6c1ad0d8200cc07a853d038e0f8c70d81ce835b1c4436685b701ea00cc360835b1a6e05943d581ad26620cbc46540f5838603d20decc95160e1f2467e412f8b6e15ec69588c70ee21dbc3fd40f5825e14f401986c1038a03d42f286550752186c30e8697037a07fc0f88d5905860c6401980f5025e14f42db81c50caa0ea434b81bd00f20f24349851f0e56093c3848b8b0bf907c62e6871f06664fc20dec711039e075c0bad405172103d6019867100a616dc0e2812f0a7a1dec2bd833302ea1b24366870704a20aa40de871f067a03d438d81f10dde03c42c7897083e314f420b80ed01de16dc3608d4306660c7c0b080330dc209f40f8819d079107c634e81f0837b05d436486cd04a20aa4019846b0e0e16dc360857b1a860ccc097853d0ce2014c3d184ad037a0dcc357858f06a21ba40eb81f1945a232a0ebc6ef01e106f62db843b1cb236420bac5b70af60ccc0e2812f00661cac36087fb25121c441a3833d0ca6106c235926b1b660b6c14f818501e104be019812f02ea146c4cd86cd0e0e34da0bac5b7006604bc34b857b06e61a2c2cd858b04260f24304872b0d821b840ba926b13ca24a40b0865303ae0c7c19982db05ba06147c2829f24ea09f40cec8a912422d5a0bac5b70b36162c360872b0066084c09786970af60f241ad87fb0d9a1c1c69b81ad0e7a0c7c1998175191a0a3c5ff417582ea044c8518211212505d656a828f0eed04be2db859b0c12084c019872b2616231c09787fb0b9a1c7c7c587070ee20d1c19e8d370c3a1cf4170412f8b6e166c2c585730426182439586c10e92070c0de81f1025e05d4566412f8d822e2c0ce880b246e20fc4d583c90d8215241448b110d8202e449b87ab025e0e2c6d68321027e0bc41338bf68513168c5af41bd837a093e36081f1991a2ebc1458bfe837b084c1e486c102262b34089817595d60a2c56a41198a7a0f8a019c2890386)) (q (ReplayFast.packedGroup 6 0x2664149401d8ade0074246406380360ccc1ca802b0052094c29e851f039e117c19a82a5063222d403a81331ae20cc422a83ad01d615fc2e480630c2e1a1c37581070e0a062c3c1889e80eb006c19a8333072a00ac22f82a5116a00a4129853d039e0c64260861526be0c5c09a851f08aa0eb401384d506621c14026cd010b2e18ac5de401b81ae013401580290036039c03a81f7039e31bc84380be81cf00ac01481cf01ea423463780bf91f201ee10d8225000616748914075872a3904213820104fe186431c8356803700ac00d81a701ae00a41128455023e01ec073401b809a00ac01484c1017e422c63786152752006c00781b7064a038403a8252836f0a9492e93db06ea04aa0d3c02b0052369c96381ce81af035c0158029036e03d40d38421211a31bc37d88f8836f069c0db86f313920a1c63787de836f0864113820d1e663e246378f44834f1d3455c40d7805600a42198f4d1e96035c7aa84670de633d206bcf4b1e9a03d406b8f0108d2016c2498f51211a31bc7a98f491e4a1bf401f8e2881eb390448d8426809b0c7c015802908aa03d40268f4b023e08a410d91b118de449207ac02b0052130420f80bf211a4b1c01892d50c2e18646d393f124ba36642138f8504f23e6a05fc02b0052073a026c0bf01ce01ec026822319e901ee4e4859500f6018479b404d98de4c94070804d0b29039e7aa82290436083c8e4912d18de45ca05fc0bf1eaa46fc114820f0b7647246b29172817f119c1098f4d139208a46b291ba8057070c0158433017e095c07386e101ba03b438883a9057a346c80b8c9f01a20002073c0bf04ae00a407380f5083904161b88ca481eb00ac22a807901ea0a6c1488bd681eb003428f8d010b2e1d342fe83631945039e0a7865e817f02fc26640dd8ca6195406e40bf817e106c006865f10aa407c0f181110056071400b8ea50a3e16d403c802901de269409985cb19b2019c30a86890ace27ec9a9850f0a3a04d4073831905be0c92073c181100648dc0738b51098a07d456340e78cda12aa05fc02b0052133429e80ef017e14f402085b50266172c05285670f5614740a887670efd02fe15e8711145a346c05440bda0263edc2798ffa816734142fe8b0a8133091417a408d8a5e0202037ca190e15011622a831f06660584046402b808a00a4037802b083a0c7c199853d075a05842508455011b03bc076822b030609f2022c02b01060a2c11b810d010a0e54155804503aa4b3a033c36f159e32a2022c02b005201bc20e853d086601144658c9f066a0acc04580d1043a081414b80bf22f5011607781f7072a08dc015802900de04cc2e5867f0efe159c50e804507361c7c943404588aa0434155841d0a7a00349bc87fd020a02646cc804504f2000403382190f81019e3a680f4808b0e549d9402b805201bc00b80510082093c2da804519be019c05987f90266172c2b3851d0fba4de42868a1d011a0b7c0158454808b00a403780a9008a021c2c884ed014901be294806f01da0a042ef863d072a0992037c89512460a32014c06f017a069c0db80290b9604cc2b0842d0856075c2e783db0c92191432085e5082e081c199833506a60a9451c800d0a3e054412f86a501e211540e185971a02039c5de836d138a1d020ebc06f017a116420b853d063906de31d90870265069e05e806f034e105422c41a780de02f4099867f07ae075c2e58561082e173a05ec0ef0179068ea0980d18e5a087423b40bd80de02f406883a90e961c4a05ec06f005202f406880ef03be14f41f1825f05ce09b41998335054a09bc006940b038603ac10588b1050217241ca8641172206dc0d3914706ce068c9df86a90541077e068827081bb14bc06e40d180de18ec29780d101bb094491786890cb1034620a86150be500a6037829f01a203742f283db03d61b1c3208029155a4eb438880230a5900a60c285cb085a159c3388053066a0ccc0ef8a3f05f64b7401441eb8d8e04cc2468a0700920efc21681eb03d200a415f8d69020a038e17d833281bb01bc0f7829f01a20014128861d02661234182856f04e214f493a823b01c603740db40e38c3a04cc024801b17ba0e3c071861f060a1e3c4138319054314f428f83a908aa210402a85971a022e2c0899433113e050449f86c2847701bc14f80d103de094430e813317ba09c429e861f060a1e3c246842d0ade0a8411d93ad14220ea436c87568543187426841ef8a5e07ba14fc52f0c76186412881ef885648bc0c285ca81a3034426985610b9d034603784170a7a16fa037c29f27fe00140e693070a5e014402088a7049e16d4280885f1c82225c19981ef057e0b340e1859914760d2c0378507009e03c406880bd0aee06ac0a8429f839a095c02881f99e2a229c00693070a5e232c64f833303de0a7c0e2834b069a0e64283842b28721c4422a815126c21c14458828f0dcd01be171806f03f10a7e1ca81ee839b18ec1718f2b25220934983805101e2003471392fb114e068c30a86190662109c0e6807484bf1bdc12f870309910a4e40f81508517063c059800a84e303bc0b2426f871217041148cba84db502c1368f25045244a2136c21b043a3d42131cc790032001c14a8b9e84a7107c1fd401984a617bc019801900a20714131826d00661eac199831f04f618ec284865d0ff61c7c30a861926da) (q (ReplayFast.packedGroup 6 0x15c0b590b5155200040e48613048205dc2278217109a0acc0cb87c482ef12bc25b812d05a247f209cc15f02c21fd418180f305ca46148ff81cb00b218cc4374073838a0d6c028801309ce020436985230c4e05ec3d392b523722f1c84f91c10972183c123404780b6014404180ef01da053c0a4808900720f249da81c50386021400981392372011c032815f02c2427c07982e5097201cc27481770ffa45ac0c5863510d501ce84f835b103a05642e28cd708e249746e48073237d011e02d83c921ca0bac27585d302b211c48df802104ba011a09cc33300a2020c076814f0292022401c93b505ca033409c85d327524de417c800108c617340e4819b034f00840ae419b80b6244c08680f30f961fcc42d80d307a611c4318921e8273022401c83c9033604e48c690db0cc613ac0ac413980b618d409c910708e213920cdc05b011200e41e4802104ba0064225910505a646420a4c261275209a401081490032112c1339190819b0b9402d80ed038a070c0288085010601940af87f505f60c0c079871f0316216c0cc83d10302098413480cd00ee1b6a0ccc6350c6246520c5d2610f96072c2eb918d212e12e422741819056216c0f983d3231a13a48ca415982220564677417b80a202042ab833282f349fc001416f888a115a039c70700e5056614d8c8082a74de41ac83e28277190493a892f10b104de22a83c901ea1c42081d44118b9036606c801c81eb02340b2823f083900ee29f835b24ed0056381839c8027004c2c480150b6e06d200ac01508aa004c0e281c30da61fdc0a8884b000e1784162803b01ea0c9c38640f5881616b40a081c5038632ac57582b7183e0e4c40d941d0fae152c0f284f68077162429f859b0e520c9c57582b700560da440c880d0331005600981c50b12070c3698325001a212c028835b0b3601dc01985630aca167c088850f02ba05041958ca919562bac15b839306e2161ca0f8819020e2034477927709be25ec00c802b0e4a10a400a878901ce11140dc402b967a05040154013802600ec09b8319020603d43888339066e0c7c19282a5038a05a41bb863f0c8622bc26b8312826f00ec00981030066143c0ae832b0233323465480331956070c0e28b3d0f762baa01dc013007611540a88787038a074407e81c30146210207ecc95127e3442051c5a1028216b465485c306e20dfc07e87490e3d00ee00384550e9a0cac14b8b88802716d401d845501461e9c003859b01020c943a68023084a1ccc1958013092d028e01d811902a100ee09b853d02a605641e486e1038a044401d881f0ce20e945758c8d18f2157c08984290d72028c0cd403b823204dc29e815302b20f2419b81c30dc2071418c812d00760e940968aeb191a31e42af83b506be028c7d0403ba80a03bc4499291027600ec09a802a82b337e41924153826e14f418f81190632143c0a9832b038616d40e28cab15d6323459e8ca9072616cc089941f026a0074253875f04b1054e0e281190a1e04dc29e851f00320cac5758c8d19521ae42c08113150a2044407886d1112130c26385510f06113409fc40f022104de0e181190b6a173c03b83c9065606242da85cf016a00640e28cab15d632344e08ca9072616cc0898a8502b2507c4058815026a04f409b923711ee0d643ac81110e92031445e87a109361af435d846d02a6476208fcaeb18922a3c6468b3d127632a208cc7ab063d03d632981690649039e1778bd6816f0f242ed80b681af199410a40b787962ae2050c0a1016d031e12783f8816f3fdc7fd84011fd5028680183ef1fd9025e86d8167212d01d603b80750066093a03dc03302061c3c050871280ef01440198b3d00eb2d843d98b5f00c7070c19b8295163100ae9e38cab10762cf2014c01d027e17a401481cf023205e2014c01d027e390419a8333005214d401581510e66008a015c5b7121500a6014853d003a04fc7208333066a00ac455801d027e17dc2f886d70d56073a015c01d0e321d740118150805300742f48178803b00ac009802904a5004e01580290026073a00dcd010b2e1f2465140138036037412784e7001a078c009802b0052018c1e08637134a037c32e85e70b0600743c18333066a1eac36f850f171e32a40e2806711720a5433b8acc80c7006c06e824f0b6a0444009802b0052013404b867f01be281c00e833306021fd428e404d866201341fb8403041e45d2026c07708ce0fac7b0401d84f601ec05b821900060fac794401b8026003428f802b0cbe14f400d833506320ccc00e8455018e117c198806300ea171c30a935f253e035c4cb839702a2001c382804d177a0a5436140d78a0a05fc297857110be05bc27740c78cbe006c19a833300560c0404b908b05f2421c2bb8bdd018e173414640c78f5a0542009c2090026197c0738053018e1a9406b801a818f061430c80130cbe31bc073805303d200ac07881c300c606fa009c0e70c320764326800d0a3e00ac014811101ba037c12781e307824d4c32e8583030a1a7434c84e70b6a2dcc1968621012e1c5c2e581e703d236342b3842d0e3a004c28e81350a1e01fc07880670386200474b826105ca08043aa831911ce060405988311006202491b8833045a07cc063817a81cf19c410440d78496151c0a840bf8dca2ae203acbdd005200ac0e7801d00c6171c00d83350666) (ReplayFast.packedGroup 6 0x21428f801300f2001c1bb927f0fde022c05b805900b7006c68085970ffe1b0a02cc0230e661c4417980d12821015e1d182bb0bfa3402023c6e1003e106c02a80470866048438286f1242e1994077856b0106002c01e84170a7a070c022833505360d9c3568291247a2f5a023c085003e106c02a870501de400c02b91db007200f402f843910a203b49368b9b008d015e11e824102f1011e382906a807b03bc00f841b0026105c8d891a323761f047f2854d01da413a00fc01300a2021407780ed003e106401e80470f823f948dd91a3209e10fc01c872d08ae44a443d92610fd210e43008b9a808f014407780ed003e011c01e841900ae400c7f88fd91f2a1c14133805b01ea0164389845d201d016e7ca90030e22404414088fe80b303bc0288083003e011c20c803d00ae3f64320813b0066290419a8333043e08149e68fc680af014404180ef01da007c023803d0832016c382805720b645ec044805904ce018401f844508da47b48f7813b0c8200cc52083350666087c9e6847680c300f4028801f083203b482d849108da47bc07a823f0952006202bc05b0e0a0144076801f008e00f420c8137038a004c03c843f00721cb422b887b10f221fc93086dd0fe2228c21c83bd0ba2175c30784af0126029c02b806100e5015e02b812d05a24582053c38100ae446a049c0510072498421c85d70ba20ef43f4803d003e106409b80ed038a070c042801300f20194039808900c2029c089909880e741cc25c901c80c31fa40448b9b00b2099c3e5829503e6033c085838d08c9016e028808501da007c023803d083204dc0e281c306b6476c905906b231e00e404481cb00b2016c8818065103a42f425c805f089e21343e281091605017e309860f00064aa490c405b838a05ac02d90bc807f1c1421f845320b645ec43c808900b2099c3f880d2807b007c01f803d008f4bd40a9403d80a203bc00f803d0dfe017c030803f083204dc0e281c304223f5c10e8fbb00ae3e740b5814d1f56011c7ee406184223f4a02fc03d01da005402f82112081017e01e80150dfe014410880611182017c43e816f22f90186028801f22f200fc01e86ff083204dc0e281c3043a444c954805723024254302816b07d2435c31280472305017e028801f007a00541089179007e1bfc0e28085117e230446d887d043a114c889846d2552015c30e915722fe460484a89ed0566181425d87150e5d00fe01e80ef002600fc02f80150422459a02fc2111fa100fe01e8051003e4ed407680ef010a004c0b888990fc2173c2cd83950ab21e9c5cb8019021a0e7c15581d5043a448c00a8fbc807b014400f8083276a03bc0428013007e3f8c01e81710c92173c2cd87a7043a006400182cb1b9100fe00f803f02a600fc028801f083204dc0e28211231a436c0b5909700b7327c02bc8b3059a02ec096403f80a2007c20c81c50386021403280f9008e015c314803e80af45dc8c69097232a1c040a640478a224d2a01fc051106e1c041089177212e181c424925507d1007e028801f083900f6009821122d500de0d6859a803f03b40288085029e00f400f8037087e00643d38d19000e02040f480010e0a1cb201bc01f007a01440a783c901da03bc0e281c3010a004c01f8111006e1b4c291817b00ca3e7c3828146807f00fc7c884671f32008400c825d087a3e5a01fc46908da3ffc010801904ba10f47fe403787920444382815919062bec5a58ce328061614a04401f807a01440a780ed01de007c01f80371fd63e3c2348705022233d201fc013233a412402d84690e0a165408891a70182338c12e839e803f01448e790590e0a016c2348595022247a4671802104ba007a01bc05102f600f40a780ed038a070c042808306b600fc55480650002015c079833505a200dc01190552046006402f84450b2a417412e905e806f011c15982d1006d015e09581170251011e02d805721dd00de044803703921f1443c8823006e1c14120845303ba11a430891d4807f05ec1e48051038a070c1ad881d007e011c030907b215613ac234815880c305ac877870508d204440a34047a03205ac811403f8792057c0b087f505f60c0c07982e50e3e00fc82a904120c201842748595034e417a01fc0890e0a00fc8ba90ab23ae072c02c82670c6600d4437403f88d20d540888147212900f6028814f079203b407781c30106004c01e91d9239a415c7f6919f00b602240bd803f215a00d40b590f102be05843fa830301e60b948bb81990396099c3e58180807f0144009919f01de3fb4076905723b2053c0e281c3010a2aa4032800121e20904275815908e2477c010825d02ba47740d2803308dd00f607781c50026011c8008fe3012601cc01f803d00062aa47d14093895e12e425b8fa3262e4022039c05101de004c0238fe302f63fdc800814f079201cc7d9848702d63e8c9a480bb19f901ce07780ed1f26004c7f1900100a207140e1808506b601940b08303103a03348058b51018a13a40ac404780a2053c1e480ed038602141ad8013007201cc0239069209a04e440e901b02d612e481281610606024c67e4139802603b4023904d20d20144042803900e607145548001048204e425784b7025a0b448374139853a085a023c051010a00e4039814f079203b40e281c30106004c0448149008e47d48d6813921f2)))) (q (q (ReplayFast.packedGroup 6 0x10e22a83c9039e215426a404180f2094a01fc45500660f2405b850f0d3200c201ec00904a500b61678022803b00240784017805a073a008c7b318c10036028824f00120044075803d002609ec19983350f5602dc006881f01be04cc00c807f035e4f5a006c051001200f4127801304f60ccc3d58335016e071400e865f001a1c1c30a865d0c7a005c0039377099e160c073828f19523234575878509890046008803d839a0072008c0510012071400e865f049e139c006851f002609ec19983350f5602dc01e86370e0e05a405888b9074601fc2628010807b0024078801d0cbe04443878615030a197431e804c803b0144127803d0b1e00240e78501003a08cc388871301e219c40c2805304de07e498f401d80a2002444b824f0026102419987ab039e14240068151112621a400e403d82fe014201ac8b90b72308200fc0971e79005e3878615002e19742f8801c802f0444004801304f6067c19a8023059e0132004c013003e0004004802d002e1e9c0038d19001a19742f881c503761a641e48035173e0a5463986e315c100d600f8001002e001c004802d0f4e346432e86370c7a095c55181c501da17c400681bb0d3204441e4828101de4d4c009840f04d200d45b28bd30dc62b4201ac657006a0ac43cc40359802131456b4017805a002401f870f0c6e000406c8019027e0004004802d007e1c3c31b801f007a036400c80ef0cba300c30c800d038a005c752825709ce00d437a8283159a044c45c8b82807f00240168707007e071436986150ce200f401a800101da19742f8863d022200741408019081e09a41778ad1195216ac5e9403f8002093c00f403d805a0024000803d0c2a1c1c9a987fa807b00240e28035005a0004009870f0c6e093408892cf003201ec20786d30f56005c19992fb0cba3a948e08155237a497407f40358792143c0778133005a0024000801f0c2a1c1c34489fb049d00b6004802d07920af4337402d80121c4c000802d0c3600f406386d3266a0004016803d0026010c95480090e221c4c3388053006a1e2c13b80a8806b000400f802d007a031c369817f00121c4c38880d70c361cfc0ca80410a3900b6000801f00820024000801f0026095c0068017038a3a9401e80a50086036c04887ab01de03b419a8023005a005400c813d0222103c0508035007e337c001821d032500fe11a8211110900f6000849d001100e600a814102b900b600482bd00ce1c4c34a852f1a7e1c44000801f0a3e004c03c854509ce16d409181110ace147431f89e50cfe004400a899302fa17f445c8c4280232bac18580b28013000412b81c5003e197c0068455002601e4008815100121eac11540118002007c1c8865f04ae16d43d380ef005a01a49ff8501010e002c0fc8010805b000400383910cbe004c0528043066a207c0118377005a4f3430d87330152007475081448013147c3a28d010bfa0d8c082400181de00e400f853d08360214004871300020af493f821d0115000600f841b00121c4c38886e1000214f40428019000e49fc01e808b02d2190c0d14009803e070c22a80390a7e14f428f801300f21c0402d40018386020c01f80390e02002421983c90016007c29f853d0a3e004c03c805b008a015c64a80790026007c28f853d0a7e00e438081c500b600cc02b805901da087400092a9279a28fc011837f002a32a405c831a80b32d4464481871921015e03c8013003e147c29e853f00721c0402d83a10746015c2fe80750d3633f202bc033038a015615c8047800e0a545664045807e0114152800908660f2400f853d0836021428f801300661c44023863f01ae23ec1d9816927921df4695815d002a041c1d785bc808f007c20d8711010a01140e18083007e07140048433079214fc02388f10c8606a410f816900ca49fc27c404780660a9404281c3038a007c29f853d0a3e004c1878313072a04d403281bd1086046414780e6808b10cc1e48039003e105c29e841b038601143e181610e02067410890db1f560e7486b403f80721c04219801f007b0f2429f851f00f20cd40978c371a020454065401583860632004c039003e14fc20d80550e2600c440f81c500260e7c219803d002a00fc222800923c24aa4055403f807e0b3405f90b2807f087489b4015802a112c05582cd017e42fa01ec03d007e401410e800900064aa4804403f88ba08747e482cd017e3e9a01ecff300123fd4954821d1f7d00e600f841b01de011c01c81330e26338c334842f0f7100e604180ef001600f400f853d08360214076833506660a9402c843300721de4003802306ee49fc30d8733007e4de417f82f3056a1c4409081fe8073016400f803d066a0ccc15281c50386011c04180ef0016105c29f853d0836021428f807900ae00cc388815d0072087c68d803f03aa0bf417d84cb017a1f4421f88c923ed00fe0458477193e081421f8fd88073057421983c9066a0acc19980ed038a0214009807924fe0174033808b040a00e417f941108fa3f648228469007d00e605e87d100720904566836b042d016601e801f066607140e18047010603bc005853f0a7a106c042851f00f2016400c85cb0ace15b4216810d00ae00cc3888695057a07a400e808b2626068c1ca82750131015e00984550036015c3614059807a007c19983350386011c29f853d0836) (ReplayFast.packedGroup 6 0x8600a80050002003463a853d0c12006200dc015000a006c27a8b89003f11fc00183c50852002c44885b10b6e001c65481db0012007c414880b102221c44368475129e0df200fc001079207140898bd3011e0ed200dc005190900560028ca30002003400d80810da615cc3d38ca9002a006400083c906e2399c40a88f5102221b400581890f5e19d475a8c870e9e16c425988bc8037000463a8c81193213d43d782ed170900563d78c90800b00143de800d002a14f4273800b00020f2400d86090f561d943c68e6b101648dc6d68cf8803b000400c4015802a006e00287b702a2001c14c8bc0802b00140058001079207142db800f03b600dc3b6400f8b6e00040e1800d0f4e001c304853f0d22003c0b08015103e0d9c33281fa802b002400083c9038a04b4197870517d5003e00480070b6e00040e289990042073c0f0817500390016005838500020f246718585001e001461b941d1a15003e00580010792003c3d581b118b9003e00680810f4e0542002c013001e00041b1800b079200146878141102622b4681400580020f240e185b703b6007c30483770a3e1fbc002400f8f2e002c00083c9001a05443d3800701020b1406a82428017002c0b181c3001a01dc29e80748017002c0e188408017002c0e18b5900c6058a005c0010386005459986e1001e002c42040158dc2070c2d7800705322c62007c1c503862b12005c0070249000600a81c3167a003c0148015000232a4016802f0016006c3cb87af04721eec645400b8002002c006853f0012008c05d843702ca1cd4013401b805e00b40078029002a000465483710386004c018801b005a003c0008029002a07140518c9480630054646402f802a00340198cab001a00cc016800f005200540008ca906e2161c0058671038a070c1c98c950b860adc64688190a6200ba016c015151d0006006808d002a325400a81c3167a00b40008015191a002c34c8455028218240038781005200540568525171a0db40099432805b002c34c845500021e040148015038600b46468c95167a02b4655402d80161a6422a868d0d3e00540e1802d0d9e0584037800d04aa10543828002805307145758015805200340e2800b0d3200cc00a82b8805f02ec0064029802a00a42cb401580520054005869900020034046845503862d646808e6b101648dca018d0a805b002c34c845500021a7c0e1800d0b6e182428f853d096a001200ac02d0a1e00b4297800d0102004c1b1801502ba00e4a01881310322034072853f03d900b6297800d010200a42db80330b9e115429f801e805314bc0e281c3001a1b840648029005a00bc0188841010200de05180fc806300b437081c5057500be01681c5005e00b4014800d01921b8429781c31cd6202c91b87bd0f6e049c040825a805f1ef42d4402d8a5e001c016800d01020a645db402d800e00a400680c900260a6429281c503862b344998b18805300a4003800105322eba000c00b001a14fc0e9877f000210da014c6e10a5e0034014853f006d00a6370876c804f0eec8654023801a14fc29781c50012020401d810126c9002e006800b001200a200fc36303862d646808e67101648dca018172803732640a18812802f071c41e400b838a0034005853f02664b3c413809d02ca037439a871901f604041639364801700345ee800b1bf200c440b400b801a04cc077809b0222134401986e1001610cc0e28067001e17cc3878713075218dc0e08e27002600540ae80390636204c00b8b21103220344bd8d04802f0034001845710f6498423480171eda3ca40988f56802f003403e83bd043644ba007c08d0019002e2f9800d08aa00cc05b8030800b040c0c1801a800700f4006803f000600140048f1d0026002c7a6800d0a7e14f428f81c3038a003c00b8f0f113a0b441988023263a0be438f8038802f070c0e2801719fa044c583401782820882007c12d1e1e17141da814107462d4408a85fd1581002e0068f4d0016115401980b7065d002e78e800d0a7a070c0ce4005801a000c002800100263d32002c00d0a7a000c002801708361fd47ac80e30662002c0788ef9038601ac0b0934d004e0cd42e682f709aa075401684d10a2a17ba005c043266d00160068191031e04346aa400380f2094c0e1800f00160014001801f008200bc199807905f6083c19a8e4d0662010e6b48d708083000c002800f0fea381c03c833506660be49f6833b1ad206aa00fc07901e20ccc00f87f51c12381c19a804505924fb200fc00d0a7a0ccc03c80f1003e194c32a8335054a055c19882cf005e4d34013806b05f60abc11784d4803f0ccc00f802f841e436a00fc0790b1e003429e934d004e17340a880071a3207a4198400f80f2073a005c005001a115401980b7066900160018079039e094c002801321c90016006853d0386009c03c89c9044a01c473782d501c1000e006813500f2000c00280af0a7e2fac0b681c51f0a39bc0e7800b0bd62722005c07901c10016020800d08aa00cc1e480050d32143a002c00d08aa00cc03c80b7005d000e09a8079001a086c1078003000a010c007804b009e012400581cf06660cd41648045003e115401980b6808b09cc9c24043801a010429f821b0006083c114813500f2010c0b381c50666227403c8519003e42f416a8a9909aa01b400e82f91ad1)) (q (ReplayFast.packedGroup 5 0x2eda008c00d000a000c019800b00020f2491b940302b6001c00a400f8da6002600281c50012003c0238b0a801f00141b1800900160e140068003006600041e481c3001e16cc0098d051cd602b4405815b006a48dc47b85b50a7a030c6908289257e0d6c0088395026a145c3a482950f422efc35992788027002c002800d00020f2400384a90026202c91b9403002b0a545db4013800a00041e48e6b175e2a5466d400f800a0d8c0048013001a000c019800b00020f246948d07095207f468940098012002c0028385001a000c0198001079207143c0836506161ecc0a58e6b01720574405853d010248dc0888dad114a12ac2d88c6305de04d401a83950236226c061875f04d619540b24005801a000c019800b00020f240e281c30eee004c002853d016a1b4c0408ca90032156c2ae81110852003c00b8829002a202c5ed923711ee04d4452889b0e9232ac08f80e707261d6491e8d75171211b42284017800a1b4c3bb8001050a0f2200ac00f0002000c00680050a7a02d400c81110852002c2d8877719520dc43ba80810ae615742ad86d30012004c0c481c51052202c40a8871108a23d400b81a10f122e24338892d0e1e1c4c00a841f0d66194c32a92b51f0a0f14476889b08e649ac21e86eb113a46a200bc0050da612c46464015800a003429e8009002600041e48017001a000c002853d016a1c3c35987130eee32a4414880b10e2000400c81110852002c2d8800902f60ccc1e283d9147611e406180f10bfe35c45c4867d211e086c789400f801a001429e80b50da6004c00083c9038a04b435880e9133a0cd48544005800a32a464a8007001a000c0198001079207140e1802a800b00240098777001a000c019800b031200041e487810b0e0dc400c815d007216b4409800507262394a0f89c1191a206441081070212043c29f880d11de0d6c088897b09be10a445e809b013e1c9424f80f10f12030c33d8673088a047446c4005801a000c0198caa8007000c0e28aeb000607140028533000a000c0e28015001e0aea00ac003038a003429e8609057500162cb8003800a328c000800518f2001400a801b190a00041e4800b0282139c0e28891085211fc00183c507c62364061801d03e22f6411882810cc21acc1bf81b2803b11fc00183c500160e4c35a81b28037005427380050b6e006c0078ca9003a007c0ed8c7e803f0dc400083c9001605040098812803b001400a84e70036003c6548587001616b400083c90492007427a801f1706149404a401b800a328a00ac005001600041e4800d002a008400d8c83192616c429e86091952008c64589310f56311a011c2490029) (q (ReplayFast.packedGroup 2 0x3c00680090a7e0014001803300020f240e2835b0022202c0038019004a154c54a810701ee026c26f800b177e1ecc5e0400b80121cd40068005000600cc14782ef0236230c42940078022202c00484af001600141c280010792001c00980150b0a2a54a0e8202802b000413140138022202c0008ce1152a) (ReplayFast.packedGroup 0 0xd000a000c01981c500aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35563 : (runProg 6 (evenMask 217) (s35563,get4 s35563 0) p35563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h24 h60 h64 h72 h76 h80 h84 h88 h96 h98 h103 h104 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,(R Z7009 u104 104),(R u1 Z4 1)⟩,⟨(R Z986 u84 84),(R Z4627 u103 103),Z7776,(R Z986 u84 84)⟩,⟨Z1830,Z5571,Z1830,Z1830⟩,⟨Z2522,(R Z6256 u98 98),Z2522,Z2522⟩⟩,⟨⟨(R Z163 u8 8),Z3694,Z7183,(R Z163 u8 8)⟩,⟨(R Z1197 u88 88),(R (R (R Z4988 u60 60) u76 76) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2035,(R (R Z5726 u96 96) u103 103),Z2035,Z2035⟩,⟨Z2756,Z6520,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z446 65),Z3958,(R Z7370 u104 104),(R u65 Z446 65)⟩,⟨Z1395,Z5174,Z1395,Z1395⟩,⟨Z2217,(R (R Z5847 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6737,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4358 u60 60) u124 124),(R Z7594 u98 98),(R Z590 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5456 u96 96) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z6058,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3158,Z6863,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,Z7057,(R u65 Z28 65)⟩,⟨(R u20 Z1004 20),Z4668,Z7825,(R u20 Z1004 20)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5608,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2575,Z6352,Z2575,Z2575⟩⟩,⟨⟨Z265,Z3737,Z7241,Z265⟩,⟨(R u29 Z1255 29),(R Z5023 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z5746 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,(R Z6562 u98 98),Z2778,Z2778⟩⟩,⟨⟨Z502,(R (R Z4091 u76 76) u103 103),Z7498,Z502⟩,⟨Z1419,Z5225,Z1419,Z1419⟩,⟨Z2243,Z5868,Z2243,Z2243⟩,⟨(R u113 Z2934 113),Z6774,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,(R Z4426 u96 96),(R Z7690 u98 98),Z696⟩,⟨(R u64 (R u24 Z1615 24) 64),Z5479,(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R u45 Z2383 45),Z6092,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,(R Z6907 u98 98),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R Z7097 u98 98),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),(R (R Z4723 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1938,(R (R Z5655 u96 96) u103 103),Z1938,Z1938⟩,⟨(R u113 Z2613 113),Z6406,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3795,(R Z7270 u104 104),Z298⟩,⟨Z1336,Z5060,Z1336,Z1336⟩,⟨Z2157,(R (R Z5771 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2809,(R Z6606 u104 104),Z2809,Z2809⟩⟩,⟨⟨Z519,(R Z4148 u96 96),Z7532,Z519⟩,⟨(R u93 Z1486 93),(R Z5267 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2290 u76 76),Z5974,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2994 u124 124),Z6812,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R (R Z4541 u60 60) u96 96) u124 124),(R Z7709 u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1736,(R (R Z5507 u60 60) u124 124),Z1736,Z1736⟩,⟨(R Z2433 u103 103),(R Z6140 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 Z3284 64),Z6950,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7135 u98 98),(R u1 Z104 1)⟩,⟨Z1148,(R Z4960 u76 76),Z1148,Z1148⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5705 u60 60) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6440,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z334 72),Z3854,(R Z7343 u98 98),(R u72 Z334 72)⟩,⟨Z1358,(R Z5139 u96 96),Z1358,Z1358⟩,⟨(R Z2186 u98 98),(R (R Z5804 u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2840,Z6658,Z2840,Z2840⟩⟩,⟨⟨(R Z561 u76 76),(R Z4209 u96 96),Z7554,(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6010,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3042,(R Z6844 u98 98),Z3042,Z3042⟩⟩,⟨⟨Z927,Z4575,(R (R Z7745 u98 98) u104 104),Z927⟩,⟨(R Z1813 u103 103),Z5545,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2503 49),Z6200,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3352,Z6983,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3436,(R Z7013 u104 104),(R u1 Z10 1)⟩,⟨(R u20 Z992 20),(R (R (R Z4640 u60 60) u103 103) u124 124),Z7789,(R u20 Z992 20)⟩,⟨Z1834,(R (R Z5578 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2527 49),(R Z6264 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,Z7206,(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z5005 u76 76) u96 96),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2042,(R Z5732 u96 96),Z2042,Z2042⟩,⟨Z2763,(R (R Z6538 u98 98) u104 104),Z2763,Z2763⟩⟩,⟨⟨Z460,(R Z4063 u76 76),(R Z7375 u104 104),Z460⟩,⟨Z1402,(R (R Z5187 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2223,(R (R Z5854 u60 60) u124 124),Z2223,Z2223⟩,⟨(R (R Z2887 u104 104) u128 128),Z6753,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4367,Z7599,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6066,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3183,Z6870,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7082,(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R Z4682 u60 60) u124 124),Z7846,(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u45 Z1873 45),Z5623,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),Z6365,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3756,Z7245,(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z5032 u76 76) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2782,(R Z6572 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z506 u76 76),(R Z4099 u76 76),Z7516,(R Z506 u76 76)⟩,⟨(R u20 Z1427 20),(R Z5247 u96 96),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2251,(R (R Z5872 u60 60) u124 124),Z2251,Z2251⟩,⟨Z2965,Z6797,Z2965,Z2965⟩⟩,⟨⟨Z714,(R (R Z4459 u60 60) u124 124),(R Z7694 u98 98),Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2393 45),Z6108,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3260 u128 128),Z6918,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7118 u98 98),(R u65 Z67 65)⟩,⟨Z1127,(R (R Z4728 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1942,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1942,Z1942⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z318,Z3811,Z7307,Z318⟩,⟨Z1344,Z5072,Z1344,Z1344⟩,⟨Z2161,Z5781,Z2161,Z2161⟩,⟨Z2815,(R Z6614 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z533,Z4163,Z7536,Z533⟩,⟨(R u93 Z1490 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5986,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2999,(R Z6829 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4547 u96 96),Z7719,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R Z5524 u103 103),Z1782,Z1782⟩,⟨(R Z2457 u16 16),Z6150,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,Z6954,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R Z7145 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z1155 24),(R (R Z4968 u76 76) u96 96),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1984,(R Z5712 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2714 113),(R Z6496 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3861,Z7348,(R u72 Z380 72)⟩,⟨Z1370,(R Z5144 u96 96),Z1370,Z1370⟩,⟨Z2197,(R (R Z5815 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u64 Z2845 64),Z6676,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z568,Z4239,Z7579,Z568⟩,⟨(R u29 Z1506 29),(R Z5423 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6018,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3046 u124 124),Z6849,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4587,(R Z7750 u98 98),(R Z932 u84 84)⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z6207,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,Z6990,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,Z7023,(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R Z4648 u103 103),(R Z7800 u104 104),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1838,(R (R Z5585 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z6272,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z7213,(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R Z5010 u76 76) u96 96),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R Z2054 u8 8),(R Z5737 u96 96),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2770,(R Z6544 u98 98),Z2770,Z2770⟩⟩,⟨⟨Z471,(R Z4074 u76 76),Z7490,Z471⟩,⟨Z1409,Z5208,Z1409,Z1409⟩,⟨Z2235,(R (R Z5860 u60 60) u124 124),Z2235,Z2235⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6757,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4395,(R Z7607 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5465 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z6074,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3207 u128 128),Z6892,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7087 u104 104),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4691,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R (R Z5635 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6370 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3761,(R Z7251 u98 98),(R u72 Z277 72)⟩,⟨Z1304,(R (R (R Z5039 u60 60) u76 76) u124 124),Z1304,Z1304⟩,⟨Z2139,Z5754,Z2139,Z2139⟩,⟨Z2786,Z6582,Z2786,Z2786⟩⟩,⟨⟨Z510,(R (R (R Z4111 u60 60) u76 76) u124 124),(R (R Z7523 u98 98) u104 104),Z510⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5255 u60 60) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2260,Z5939,Z2260,Z2260⟩,⟨Z2978,Z6801,Z2978,Z2978⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4503 u60 60) u124 124),Z7699,(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5492,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2397 45),Z6120,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3267 64),Z6923,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,Z7123,(R u1 Z90 1)⟩,⟨Z1139,(R (R Z4910 u76 76) u96 96),Z1139,Z1139⟩,⟨Z1948,(R (R Z5677 u60 60) u124 124),Z1948,Z1948⟩,⟨(R Z2649 u60 60),Z6422,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z322 u8 8),Z3818,Z7313,(R Z322 u8 8)⟩,⟨Z1349,(R Z5104 u96 96),Z1349,Z1349⟩,⟨Z2172,(R (R Z5787 u60 60) u124 124),Z2172,Z2172⟩,⟨Z2822,(R Z6622 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z551,(R (R Z4178 u60 60) u124 124),(R Z7541 u104 104),Z551⟩,⟨(R u93 Z1494 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z5994,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3021 u60 60),Z6833,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4553,(R Z7735 u98 98),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1788,(R (R Z5534 u96 96) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2490 49),Z6160,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z6960,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R Z7150 u104 104),(R u65 Z128 65)⟩,⟨Z1167,(R Z4973 u76 76),Z1167,Z1167⟩,⟨Z1996,(R (R Z5717 u96 96) u103 103),Z1996,Z1996⟩,⟨Z2734,(R Z6504 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3875,(R (R Z7354 u98 98) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1384,Z5148,Z1384,Z1384⟩,⟨Z2205,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2205,Z2205⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6684,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨Z575,Z4247,Z7583,Z575⟩,⟨(R u29 Z1510 29),(R Z5432 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z6030,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3050 u124 124),Z6853,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u20 Z941 20),Z4599,(R Z7757 u98 98),(R u20 Z941 20)⟩,⟨Z1822,(R Z5559 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,(R Z6995 u98 98),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R Z7043 u98 98),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4662 u60 60) u124 124),(R Z7805 u104 104),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1854,(R Z5601 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6280,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3730,Z7221,Z244⟩,⟨(R u24 Z1216 24),(R Z5017 u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u45 Z2084 45),(R Z5742 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2774,(R Z6552 u98 98),Z2774,Z2774⟩⟩,⟨⟨Z483,(R (R Z4080 u76 76) u96 96),Z7494,Z483⟩,⟨Z1413,(R (R Z5219 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2239,Z5864,Z2239,Z2239⟩,⟨(R u113 Z2921 113),(R Z6769 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4412 u60 60) u124 124),Z7613,(R Z692 u16 16)⟩,⟨(R u93 Z1592 93),Z5475,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z6082,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3216 64),Z6897,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,Z7091,(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R Z4710 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,(R (R Z5650 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3773,Z7259,(R u72 Z287 72)⟩,⟨Z1328,(R (R (R Z5051 u60 60) u76 76) u124 124),Z1328,Z1328⟩,⟨Z2151,(R Z5762 u103 103),Z2151,Z2151⟩,⟨Z2797,Z6590,Z2797,Z2797⟩⟩,⟨⟨Z515,(R Z4120 u76 76),(R Z7527 u98 98),Z515⟩,⟨(R u29 Z1473 29),(R Z5262 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,Z5960,Z2269,Z2269⟩,⟨Z2990,(R Z6808 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z750,(R Z4528 u96 96),(R Z7705 u104 104),Z750⟩,⟨Z1730,Z5497,Z1730,Z1730⟩,⟨(R u109 Z2412 109),(R Z6132 u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3274 64),Z6927,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R Z7130 u98 98),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4934 u60 60) u76 76) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5695 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6430,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z328 72),Z3830,Z7323,(R u72 Z328 72)⟩,⟨Z1354,(R Z5116 u96 96),Z1354,Z1354⟩,⟨Z2181,Z5798,Z2181,Z2181⟩,⟨(R Z2836 u103 103),Z6639,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z557,Z4187,Z7546,Z557⟩,⟨(R u93 Z1498 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6002,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3025,(R (R Z6840 u98 98) u104 104),Z3025,Z3025⟩⟩,⟨⟨Z883,(R Z4560 u103 103),(R (R Z7741 u98 98) u104 104),Z883⟩,⟨Z1800,(R Z5541 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2495 49),Z6184,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3335,Z6965,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7177,Z141⟩,⟨Z1193,(R Z4978 u76 76),Z1193,Z1193⟩,⟨Z2003,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2003,Z2003⟩,⟨Z2750,Z6514,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R Z7362 u104 104),(R u1 Z415 1)⟩,⟨Z1391,(R (R Z5162 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2212,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2212,Z2212⟩,⟨(R u24 Z2853 24),(R Z6723 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z585,Z4334,(R Z7590 u98 98),Z585⟩,⟨(R u93 Z1534 93),Z5442,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6038,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6858 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z981,Z4615,(R Z7771 u104 104),Z981⟩,⟨Z1826,(R Z5564 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2516 113),Z6242,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3413,Z7002,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R Z7010 u104 104),(R u1 Z5 1)⟩,⟨Z988,(R Z4628 u103 103),Z7777,Z988⟩,⟨Z1831,Z5573,Z1831,Z1831⟩,⟨(R u49 Z2523 49),Z6258,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3696,Z7202,(R u72 Z174 72)⟩,⟨(R Z1198 u88 88),(R Z4989 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2036,(R (R Z5728 u96 96) u103 103),Z2036,Z2036⟩,⟨Z2757,Z6526,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z447 65),(R Z4050 u76 76),(R Z7371 u104 104),(R u65 Z447 65)⟩,⟨Z1396,(R (R Z5175 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2218,Z5849,Z2218,Z2218⟩,⟨(R u24 Z2859 24),Z6742,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4359 u60 60) u124 124),(R Z7595 u98 98),(R Z591 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5457 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z6060,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3169 64),Z6864,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R Z7058 u98 98),(R u65 Z30 65)⟩,⟨(R u20 Z1005 20),Z4671,Z7835,(R u20 Z1005 20)⟩,⟨(R Z1869 u104 104),Z5618,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2576 49),Z6358,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z3738,Z7242,Z267⟩,⟨Z1278,(R Z5025 u76 76),Z1278,Z1278⟩,⟨(R u109 Z2115 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2779,(R Z6564 u98 98),Z2779,Z2779⟩⟩,⟨⟨Z503,(R (R Z4092 u76 76) u103 103),(R Z7512 u98 98),Z503⟩,⟨(R u20 Z1421 20),(R Z5227 u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2244,(R (R Z5869 u60 60) u124 124),Z2244,Z2244⟩,⟨Z2942,Z6793,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z708 80),(R Z4439 u103 103),(R Z7691 u98 98),(R u80 Z708 80)⟩,⟨(R u64 (R u24 Z1621 24) 64),Z5480,(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u45 Z2384 45),Z6096,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3255,(R Z6909 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R Z7099 u104 104),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),(R (R Z4724 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1939,(R Z5656 u96 96),Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z6408,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3797,Z7273,Z300⟩,⟨Z1341,(R Z5062 u96 96),Z1341,Z1341⟩,⟨Z2158,(R (R Z5776 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2810,(R Z6608 u104 104),Z2810,Z2810⟩⟩,⟨⟨Z522,Z4151,Z7533,Z522⟩,⟨(R u93 Z1487 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5976,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),Z6813,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z7710 u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1737,(R (R Z5518 u60 60) u124 124),Z1737,Z1737⟩,⟨Z2435,Z6144,Z2435,Z2435⟩,⟨(R u64 (R Z3289 u60 60) 64),(R Z6951 u104 104),(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R Z7137 u104 104),(R u65 Z115 65)⟩,⟨(R u24 Z1149 24),(R Z4962 u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1978,(R (R Z5706 u60 60) u124 124),Z1978,Z1978⟩,⟨(R u49 Z2682 49),Z6442,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z3855,Z7344,Z340⟩,⟨Z1359,(R (R Z5140 u96 96) u103 103),Z1359,Z1359⟩,⟨(R Z2187 u98 98),(R (R Z5811 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2841,Z6660,Z2841,Z2841⟩⟩,⟨⟨(R Z562 u76 76),Z4215,Z7555,(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),Z5312,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6012,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,(R Z6845 u98 98),Z3043,Z3043⟩⟩,⟨⟨Z929,(R (R Z4579 u60 60) u124 124),(R (R Z7746 u98 98) u104 104),Z929⟩,⟨(R Z1814 u103 103),(R (R Z5548 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2505 49),(R Z6202 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,(R Z6984 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z7014 u104 104),(R u1 Z12 1)⟩,⟨(R u20 Z993 20),(R Z4643 u103 103),(R Z7797 u104 104),(R u20 Z993 20)⟩,⟨Z1835,(R (R Z5581 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2528 49),Z6265,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3715,(R Z7207 u104 104),(R u1 Z200 1)⟩,⟨(R u24 Z1203 24),(R (R Z5006 u76 76) u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2044,(R Z5734 u96 96),Z2044,Z2044⟩,⟨Z2764,(R (R Z6540 u98 98) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z463,(R Z4067 u76 76),Z7378,Z463⟩,⟨Z1406,(R (R Z5190 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2224,(R (R Z5857 u60 60) u124 124),Z2224,Z2224⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6754 u98 98),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4383,Z7600,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5462 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z6068,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3202,Z6876,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7084,Z35⟩,⟨(R u20 Z1009 20),(R (R Z4683 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1905 109),(R Z5626 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z6366,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3758,(R Z7248 u98 98),(R Z273 u8 8)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2783,Z6576,Z2783,Z2783⟩⟩,⟨⟨(R Z507 u76 76),(R Z4107 u76 76),Z7517,(R Z507 u76 76)⟩,⟨(R u20 Z1430 20),Z5249,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2253,Z5875,Z2253,Z2253⟩,⟨(R Z2967 u60 60),(R Z6798 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z722,Z4463,(R Z7695 u98 98),Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5487 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),Z6114,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3261 u128 128),Z6919,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7119,(R u65 Z69 65)⟩,⟨Z1128,Z4731,Z1128,Z1128⟩,⟨Z1943,(R (R Z5669 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2626,Z6416,Z2626,Z2626⟩⟩,⟨⟨Z319,Z3813,(R Z7310 u98 98),Z319⟩,⟨Z1345,Z5093,Z1345,Z1345⟩,⟨Z2162,Z5782,Z2162,Z2162⟩,⟨Z2817,(R Z6616 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z536,Z4167,Z7537,Z536⟩,⟨(R u93 Z1491 93),(R Z5288 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,Z6830,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4548 u96 96),Z7725,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1783,Z5526,Z1783,Z1783⟩,⟨(R u80 Z2468 80),Z6152,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3320,Z6955,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R Z7146 u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),(R Z4969 u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1986,(R Z5713 u96 96),Z1986,Z1986⟩,⟨(R u113 Z2719 113),Z6498,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3866,Z7349,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1380,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1380,Z1380⟩,⟨Z2198,(R Z5819 u103 103),Z2198,Z2198⟩,⟨Z2846,Z6678,Z2846,Z2846⟩⟩,⟨⟨Z569,(R (R Z4242 u60 60) u124 124),(R Z7580 u104 104),Z569⟩,⟨(R u29 Z1507 29),Z5427,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6020,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u124 124),Z6850,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4590 u103 103),(R Z7751 u98 98),(R Z933 u84 84)⟩,⟨Z1819,Z5553,Z1819,Z1819⟩,⟨(R u113 Z2509 113),Z6210,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R Z6992 u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7025,(R u65 Z21 65)⟩,⟨(R u20 Z997 20),Z4651,(R Z7801 u104 104),(R u20 Z997 20)⟩,⟨Z1842,(R (R Z5595 u60 60) u124 124),Z1842,Z1842⟩,⟨(R u49 Z2532 49),Z6274,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,Z7216,(R u65 Z227 65)⟩,⟨(R u24 Z1210 24),(R Z5012 u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2055 u8 8),(R Z5739 u96 96),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2771,(R Z6546 u98 98),Z2771,Z2771⟩⟩,⟨⟨Z472,(R Z4075 u76 76),(R Z7491 u98 98),Z472⟩,⟨Z1410,(R Z5211 u96 96),Z1410,Z1410⟩,⟨Z2236,(R (R Z5861 u60 60) u124 124),Z2236,Z2236⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6759,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z671,Z4396,(R Z7608 u104 104),Z671⟩,⟨(R u29 Z1569 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),Z6076,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3208 u128 128),(R Z6893 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,Z7088,(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z4698 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5636,Z1924,Z1924⟩,⟨(R u49 Z2590 49),(R Z6372 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3763,(R Z7252 u98 98),(R u72 Z284 72)⟩,⟨Z1307,(R (R (R Z5044 u60 60) u76 76) u124 124),Z1307,Z1307⟩,⟨Z2144,Z5757,Z2144,Z2144⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4112 u60 60) u76 76) u124 124),(R Z7524 u98 98),(R Z511 u76 76)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R Z5259 u96 96),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R Z2263 u60 60),Z5954,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2979,Z6802,Z2979,Z2979⟩⟩,⟨⟨(R Z746 u16 16),Z4507,Z7700,(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5493,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2398 45),Z6126,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3268 64),(R Z6924 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z7124,(R u1 Z91 1)⟩,⟨Z1140,(R Z4912 u76 76),Z1140,Z1140⟩,⟨Z1949,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1949,Z1949⟩,⟨Z2660,Z6424,Z2660,Z2660⟩⟩,⟨⟨(R Z323 u8 8),Z3821,Z7314,(R Z323 u8 8)⟩,⟨Z1351,(R Z5107 u103 103),Z1351,Z1351⟩,⟨Z2174,(R Z5792 u103 103),Z2174,Z2174⟩,⟨Z2828,(R Z6624 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z554,(R (R Z4179 u60 60) u124 124),(R Z7542 u104 104),Z554⟩,⟨(R u93 Z1495 93),Z5297,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z5996,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3022 u60 60),Z6834,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R Z7736 u98 98),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R Z5535 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2491 49),Z6164,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3327,(R Z6961 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,Z7152,(R u65 Z129 65)⟩,⟨Z1186,(R Z4975 u76 76),Z1186,Z1186⟩,⟨Z1998,(R Z5718 u96 96),Z1998,Z1998⟩,⟨Z2742,Z6506,Z2742,Z2742⟩⟩,⟨⟨Z406,Z3878,(R Z7355 u98 98),Z406⟩,⟨Z1385,(R Z5149 u103 103),Z1385,Z1385⟩,⟨Z2209,(R Z5827 u103 103),Z2209,Z2209⟩,⟨(R u24 Z2850 24),Z6690,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z579,Z4251,Z7584,Z579⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6032,Z2329,Z2329⟩,⟨Z3105,Z6854,Z3105,Z3105⟩⟩,⟨⟨Z962,Z4605,(R Z7761 u98 98),Z962⟩,⟨Z1823,(R Z5560 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2513 113),Z6218,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3384,(R Z6996 u98 98),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R Z7045 u104 104),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4663 u60 60) u124 124),(R Z7806 u104 104),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1864,(R Z5602 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6282,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3732,(R Z7238 u98 98),Z247⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R (R Z5018 u60 60) u76 76) u124 124),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u45 Z2089 45),(R Z5743 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2775,(R Z6554 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z491,(R Z4081 u76 76),Z7495,Z491⟩,⟨Z1414,Z5220,Z1414,Z1414⟩,⟨Z2240,Z5865,Z2240,Z2240⟩,⟨(R u113 Z2927 113),Z6770,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4415,Z7625,(R Z693 u16 16)⟩,⟨(R u93 Z1593 93),Z5476,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),Z6084,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3218 64),Z6903,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7092,(R u1 Z43 1)⟩,⟨Z1091,(R (R Z4711 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1931,(R (R Z5651 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3774,(R Z7265 u104 104),(R u72 Z288 72)⟩,⟨Z1330,(R Z5052 u76 76),Z1330,Z1330⟩,⟨Z2152,(R Z5764 u103 103),Z2152,Z2152⟩,⟨Z2801,Z6592,Z2801,Z2801⟩⟩,⟨⟨Z516,Z4123,(R Z7528 u98 98),Z516⟩,⟨(R u29 Z1483 29),(R Z5264 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2270,Z5962,Z2270,Z2270⟩,⟨Z2991,Z6809,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z755 80),(R Z4531 u96 96),(R Z7706 u104 104),(R u80 Z755 80)⟩,⟨Z1733,(R (R Z5500 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u109 Z2420 109),Z6134,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3278 64),Z6946,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R Z7131 u98 98),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R (R Z4955 u76 76) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5699 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2677 u84 84),Z6432,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u72 Z329 72),Z3843,(R Z7324 u104 104),(R u72 Z329 72)⟩,⟨Z1355,Z5118,Z1355,Z1355⟩,⟨(R Z2183 u98 98),(R (R Z5799 u60 60) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2837 u103 103),Z6640,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z558,Z4188,Z7547,Z558⟩,⟨(R u93 Z1499 93),Z5308,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6004,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,(R Z6841 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R u20 Z894 20),Z4563,(R (R Z7742 u98 98) u104 104),(R u20 Z894 20)⟩,⟨Z1801,Z5542,Z1801,Z1801⟩,⟨(R u49 Z2496 49),Z6190,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,Z6966,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3690,(R Z7178 u98 98),(R u20 Z149 20)⟩,⟨Z1194,(R (R Z4980 u76 76) u96 96),Z1194,Z1194⟩,⟨Z2031,(R Z5723 u96 96),Z2031,Z2031⟩,⟨Z2751,Z6515,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z434 65),Z3884,Z7363,(R u65 Z434 65)⟩,⟨Z1392,(R Z5168 u103 103),Z1392,Z1392⟩,⟨Z2213,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2213,Z2213⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6726,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4336,(R Z7591 u98 98),(R Z586 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5443 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6046,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6859 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z983 u84 84),Z4619,(R Z7772 u104 104),(R Z983 u84 84)⟩,⟨Z1827,(R Z5565 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2519 113),Z6250,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3422,Z7003,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R Z7011 u104 104),(R u1 Z6 1)⟩,⟨(R u24 (R u20 Z990 20) 24),(R Z4636 u103 103),Z7778,(R u24 (R u20 Z990 20) 24)⟩,⟨Z1832,(R (R Z5574 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2524 49),Z6260,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3707,Z7204,(R u72 Z180 72)⟩,⟨(R Z1199 u88 88),(R Z4996 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2038,(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),Z2038,Z2038⟩,⟨Z2760,(R Z6534 u98 98),Z2760,Z2760⟩⟩,⟨⟨Z455,(R Z4051 u76 76),(R Z7372 u104 104),Z455⟩,⟨Z1400,Z5176,Z1400,Z1400⟩,⟨Z2219,(R (R Z5850 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6743,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨Z618,(R (R Z4360 u60 60) u124 124),(R Z7597 u104 104),Z618⟩,⟨(R u29 Z1556 29),(R Z5458 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),(R Z6062 u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3171 64),Z6866,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z7060 u104 104),(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4672,Z7838,(R u24 (R u20 Z1006 20) 24)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5621,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u49 Z2577 49),(R Z6362 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3739,Z7243,(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),(R (R (R Z5026 u60 60) u76 76) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R Z5748 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2780,(R Z6570 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z504,(R Z4094 u76 76),Z7513,Z504⟩,⟨(R u20 Z1424 20),(R (R Z5232 u60 60) u124 124),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2246,(R (R Z5870 u60 60) u124 124),Z2246,Z2246⟩,⟨Z2946,Z6795,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z709 80),Z4442,(R Z7692 u98 98),(R u80 Z709 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z5482 u103 103),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u45 Z2385 45),Z6102,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3258 u128 128),Z6910,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7101,(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),(R (R Z4726 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,(R Z5657 u96 96),Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R Z6410 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z315,Z3799,Z7284,Z315⟩,⟨Z1342,(R (R Z5070 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2159,Z5779,Z2159,Z2159⟩,⟨Z2811,(R Z6610 u104 104),Z2811,Z2811⟩⟩,⟨⟨Z524,(R Z4160 u103 103),Z7534,Z524⟩,⟨(R u93 Z1488 93),Z5279,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5978,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6814,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R (R Z4543 u60 60) u96 96) u124 124),Z7713,(R u80 (R u72 Z818 72) 80)⟩,⟨Z1765,(R Z5521 u96 96),Z1765,Z1765⟩,⟨(R u64 Z2443 64),Z6146,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3317,Z6952,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,Z7138,(R u65 Z116 65)⟩,⟨(R u24 Z1151 24),(R (R (R Z4963 u60 60) u76 76) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1981,(R (R Z5709 u96 96) u103 103),Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z6444,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,Z3856,(R Z7345 u104 104),Z343⟩,⟨Z1360,(R Z5141 u96 96),Z1360,Z1360⟩,⟨(R Z2188 u98 98),Z5812,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2843,Z6664,Z2843,Z2843⟩⟩,⟨⟨(R Z563 u76 76),(R Z4223 u103 103),Z7559,(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5420 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z6014,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,(R Z6846 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4580 u60 60) u124 124),(R Z7748 u98 98),(R Z930 u84 84)⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R Z6204 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z6986,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7017,(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z994 20) 24),(R Z4644 u103 103),(R Z7798 u104 104),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1836,Z5582,Z1836,Z1836⟩,⟨(R u49 Z2529 49),Z6267,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,Z7209,(R u1 Z201 1)⟩,⟨(R u24 Z1205 24),(R (R Z5008 u76 76) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2052 u8 8),(R (R (R Z5735 u60 60) u96 96) u124 124),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2768,(R Z6542 u98 98),Z2768,Z2768⟩⟩,⟨⟨Z466,(R Z4068 u76 76),Z7388,Z466⟩,⟨Z1407,(R (R Z5191 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2225,Z5858,Z2225,Z2225⟩,⟨(R (R Z2889 u88 88) u104 104),Z6755,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4388,(R Z7605 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5463 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),(R Z6070 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),Z6887,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7085 u98 98),(R u1 Z36 1)⟩,⟨(R u20 Z1013 20),(R (R Z4684 u60 60) u124 124),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u109 Z1906 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6367,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3759,(R (R Z7249 u98 98) u104 104),(R u72 Z275 72)⟩,⟨(R u93 Z1293 93),(R Z5036 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R Z5752 u96 96),Z2133,Z2133⟩,⟨Z2784,Z6578,Z2784,Z2784⟩⟩,⟨⟨(R Z508 u76 76),(R Z4108 u76 76),Z7518,(R Z508 u76 76)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5250 u103 103),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨Z2255,Z5919,Z2255,Z2255⟩,⟨(R Z2968 u60 60),Z6799,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z724,Z4467,(R Z7697 u104 104),Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),Z6116,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,Z6921,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z7120 u104 104),Z88⟩,⟨Z1131,Z4732,Z1131,Z1131⟩,⟨Z1945,Z5673,Z1945,Z1945⟩,⟨Z2628,(R Z6418 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z320,Z3816,Z7311,Z320⟩,⟨Z1347,(R (R Z5099 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2165,(R (R Z5783 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2818,(R Z6618 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z538,Z4175,(R Z7539 u104 104),Z538⟩,⟨(R u93 Z1492 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),(R Z5990 u98 98),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3017,(R Z6831 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4551 u96 96),(R (R Z7733 u98 98) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1786,(R (R Z5529 u60 60) u124 124),Z1786,Z1786⟩,⟨(R u80 Z2474 80),Z6154,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3321,Z6956,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R Z7148 u104 104),(R u65 Z126 65)⟩,⟨Z1160,(R Z4970 u76 76),Z1160,Z1160⟩,⟨Z1987,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1987,Z1987⟩,⟨(R u113 Z2720 113),Z6500,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3868,Z7351,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1381,(R Z5146 u96 96),Z1381,Z1381⟩,⟨Z2199,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2199,Z2199⟩,⟨(R u24 Z2847 24),Z6680,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z573,(R (R Z4243 u60 60) u124 124),Z7581,Z573⟩,⟨(R u29 Z1508 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6022,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3048 u124 124),Z6851,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z934,(R Z4592 u103 103),(R Z7754 u98 98),Z934⟩,⟨Z1820,Z5555,Z1820,Z1820⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,(R (R Z6993 u98 98) u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,Z7029,(R u65 Z22 65)⟩,⟨(R u20 Z998 20),Z4659,(R Z7803 u104 104),(R u20 Z998 20)⟩,⟨Z1852,(R Z5598 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6276,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,(R Z7217 u98 98),(R u65 Z232 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5013 u76 76) u103 103),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R Z2056 u8 8),(R (R (R Z5740 u60 60) u96 96) u124 124),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2772,(R Z6548 u98 98),Z2772,Z2772⟩⟩,⟨⟨Z475,(R (R Z4078 u76 76) u96 96),Z7492,Z475⟩,⟨Z1411,Z5213,Z1411,Z1411⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨Z2893,Z6766,Z2893,Z2893⟩⟩,⟨⟨Z688,(R (R Z4410 u60 60) u124 124),(R Z7610 u104 104),Z688⟩,⟨(R u93 Z1590 93),(R Z5473 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),Z6078,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3209,Z6895,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z7089,(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R (R Z4699 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,(R (R Z5640 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u49 Z2591 49),Z6374,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3765,(R Z7257 u104 104),(R u72 Z285 72)⟩,⟨Z1323,(R Z5047 u76 76),Z1323,Z1323⟩,⟨Z2145,(R (R Z5758 u60 60) u124 124),Z2145,Z2145⟩,⟨Z2795,Z6586,Z2795,Z2795⟩⟩,⟨⟨Z512,(R Z4115 u76 76),(R Z7525 u98 98),Z512⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R Z5260 u96 96) u103 103),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R Z2266 u60 60),Z5956,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2982,Z6803,Z2982,Z2982⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4524 u96 96) u103 103),Z7701,(R Z747 u16 16)⟩,⟨Z1723,Z5495,Z1723,Z1723⟩,⟨(R u109 Z2409 109),Z6128,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3272 64),Z6925,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R Z7128 u98 98),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),(R Z4915 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,(R (R Z5690 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2666,Z6426,Z2666,Z2666⟩⟩,⟨⟨(R Z324 u8 8),Z3823,Z7315,(R Z324 u8 8)⟩,⟨Z1352,(R (R Z5112 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2175,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2175,Z2175⟩,⟨Z2831,Z6632,Z2831,Z2831⟩⟩,⟨⟨Z555,(R (R Z4180 u60 60) u124 124),(R Z7543 u104 104),Z555⟩,⟨(R u93 Z1496 93),Z5299,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R Z5998 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3023 u60 60),Z6835,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4557 u103 103),(R Z7738 u98 98),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1791,(R Z5538 u96 96),Z1791,Z1791⟩,⟨(R u49 Z2492 49),Z6170,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,(R Z6963 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7154,(R u65 Z130 65)⟩,⟨Z1187,(R (R (R Z4976 u60 60) u76 76) u124 124),Z1187,Z1187⟩,⟨Z1999,(R Z5719 u96 96),Z1999,Z1999⟩,⟨Z2748,Z6510,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R Z7356 u98 98),(R u1 Z408 1)⟩,⟨Z1388,(R (R Z5154 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2210,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2210,Z2210⟩,⟨(R u64 Z2851 64),Z6692,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z580,(R Z4327 u96 96),(R Z7588 u98 98),Z580⟩,⟨(R u93 Z1532 93),Z5436,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6034,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6856 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z979,(R (R Z4611 u60 60) u124 124),(R Z7769 u104 104),Z979⟩,⟨Z1824,(R Z5562 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2514 113),Z6220,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3385,(R Z6998 u98 98),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,Z7047,(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4664 u60 60) u124 124),(R Z7810 u104 104),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5604 u96 96),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2555 113),Z6286,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,Z3733,Z7239,Z255⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R Z5021 u76 76) u103 103),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u45 Z2090 45),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2776,(R Z6556 u98 98),Z2776,Z2776⟩⟩,⟨⟨Z492,(R Z4083 u76 76),Z7496,Z492⟩,⟨Z1416,Z5223,Z1416,Z1416⟩,⟨Z2241,(R (R Z5866 u60 60) u124 124),Z2241,Z2241⟩,⟨(R u113 Z2928 113),(R Z6771 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4419,(R Z7688 u98 98),(R Z694 u16 16)⟩,⟨(R u93 Z1594 93),Z5477,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2381,Z6086,Z2381,Z2381⟩,⟨Z3228,Z6904,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7093,(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4712 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1936,(R Z5653 u96 96),Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z6386,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3793,(R Z7266 u104 104),(R u72 Z289 72)⟩,⟨Z1333,(R (R (R Z5054 u60 60) u76 76) u124 124),Z1333,Z1333⟩,⟨Z2154,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2154,Z2154⟩,⟨Z2804,Z6596,Z2804,Z2804⟩⟩,⟨⟨Z517,Z4138,(R Z7529 u98 98),Z517⟩,⟨(R u93 Z1484 93),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z5966,Z2273,Z2273⟩,⟨Z2992,(R Z6810 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z757 80),(R Z4534 u96 96),(R Z7707 u104 104),(R u80 Z757 80)⟩,⟨Z1734,(R (R Z5503 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u109 Z2421 109),Z6136,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3279 64),Z6948,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R Z7132 u98 98),(R u1 Z102 1)⟩,⟨Z1146,(R Z4956 u76 76),Z1146,Z1146⟩,⟨(R Z1974 u104 104),(R (R Z5702 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6434,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z331 72),Z3848,Z7326,(R u72 Z331 72)⟩,⟨Z1356,Z5121,Z1356,Z1356⟩,⟨(R Z2184 u98 98),Z5800,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2838 u103 103),Z6654,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4195,Z7550,(R Z559 u76 76)⟩,⟨Z1500,Z5309,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6006,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,(R Z6842 u98 98),Z3038,Z3038⟩⟩,⟨⟨Z908,Z4565,(R (R Z7743 u98 98) u104 104),Z908⟩,⟨Z1811,(R Z5543 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2498 49),(R Z6194 u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3341,Z6969,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3691,(R Z7180 u104 104),(R u20 Z155 20)⟩,⟨(R Z1195 u88 88),(R Z4982 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2032,(R Z5724 u96 96),Z2032,Z2032⟩,⟨Z2754,Z6516,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7364,(R u65 Z440 65)⟩,⟨Z1393,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1393,Z1393⟩,⟨Z2214,(R (R Z5840 u60 60) u124 124),Z2214,Z2214⟩,⟨(R u24 Z2856 24),Z6734,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z587 u16 16),Z4343,(R Z7592 u98 98),(R Z587 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5454 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),Z6050,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6860 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4623 u103 103),(R Z7773 u104 104),(R Z984 u84 84)⟩,⟨Z1828,Z5568,Z1828,Z1828⟩,⟨(R u113 Z2520 113),Z6251,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3425,Z7004,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R Z7012 u104 104),(R u1 Z8 1)⟩,⟨(R u20 Z991 20),(R (R (R Z4639 u60 60) u103 103) u124 124),Z7779,(R u20 Z991 20)⟩,⟨Z1833,Z5576,Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R Z6262 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3708,(R Z7205 u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z1200,(R (R (R Z4999 u60 60) u76 76) u124 124),Z1200,Z1200⟩,⟨Z2041,(R (R Z5731 u96 96) u103 103),Z2041,Z2041⟩,⟨Z2762,(R Z6536 u98 98),Z2762,Z2762⟩⟩,⟨⟨Z459,(R Z4055 u76 76),(R Z7373 u104 104),Z459⟩,⟨Z1401,(R (R Z5180 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2220,(R (R Z5851 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2867,Z6748,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4363,Z7598,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),(R Z5460 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),(R Z6064 u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3176,Z6869,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7063,(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4679,Z7844,(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1871,(R (R Z5622 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R Z6364 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3741,Z7244,(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z5030 u76 76) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R Z5749 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2781,(R Z6571 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z505,(R Z4095 u76 76),(R Z7514 u104 104),Z505⟩,⟨Z1425,(R (R Z5244 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2249,Z5871,Z2249,Z2249⟩,⟨Z2952,(R Z6796 u98 98),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4458 u60 60) u124 124),(R Z7693 u98 98),(R u80 Z710 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),Z6106,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3259 u128 128),Z6912,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,Z7103,(R u65 Z66 65)⟩,⟨Z1114,(R (R Z4727 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1941,(R Z5659 u96 96),Z1941,Z1941⟩,⟨(R u113 Z2616 113),(R Z6412 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z316,Z3810,Z7285,Z316⟩,⟨Z1343,Z5071,Z1343,Z1343⟩,⟨Z2160,(R (R Z5780 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2812,(R Z6612 u104 104),Z2812,Z2812⟩⟩,⟨⟨Z531,Z4162,Z7535,Z531⟩,⟨(R u93 Z1489 93),Z5281,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5980,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),Z6815,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R (R Z4544 u60 60) u96 96) u124 124),Z7716,(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1770,Z5522,Z1770,Z1770⟩,⟨(R u64 Z2452 64),Z6148,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3318,Z6953,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,Z7139,(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),(R Z4967 u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1983,(R Z5711 u96 96),Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R Z6494 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3857,Z7346,(R Z352 u103 103)⟩,⟨Z1368,(R Z5142 u96 96),Z1368,Z1368⟩,⟨Z2189,(R (R Z5814 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u24 Z2844 24),Z6666,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z567,Z4227,(R Z7578 u98 98),Z567⟩,⟨(R u29 Z1505 29),Z5422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6016,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,(R Z6848 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z931 u84 84),Z4583,(R Z7749 u98 98),(R Z931 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5551 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2507 113),Z6206,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z6987,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z7022,(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z4647 u103 103),(R Z7799 u104 104),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1837,(R (R Z5584 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z6270,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,Z7210,(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R (R (R Z5009 u60 60) u76 76) u96 96) u124 124),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R Z2053 u8 8),(R Z5736 u96 96),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2769,(R Z6543 u98 98),Z2769,Z2769⟩⟩,⟨⟨Z470,(R Z4070 u76 76),Z7390,Z470⟩,⟨Z1408,Z5192,Z1408,Z1408⟩,⟨Z2233,Z5859,Z2233,Z2233⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6756 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4392 u103 103),(R Z7606 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5464,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R Z6072 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3206 u128 128),(R Z6891 u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z7086,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4687,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z5632,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),Z6368,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3760,(R Z7250 u98 98),(R u72 Z276 72)⟩,⟨(R u93 Z1299 93),(R Z5038 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,(R Z5753 u103 103),Z2136,Z2136⟩,⟨Z2785,Z6580,Z2785,Z2785⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4110 u60 60) u76 76) u124 124),(R Z7522 u98 98),(R Z509 u76 76)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5254,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨Z2257,(R Z5922 u104 104),Z2257,Z2257⟩,⟨(R Z2970 u60 60),Z6800,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z741,(R Z4470 u96 96),Z7698,Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5491 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2396 45),Z6118,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3266 64),(R Z6922 u98 98),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z7122,(R u1 Z89 1)⟩,⟨Z1138,(R Z4907 u76 76),Z1138,Z1138⟩,⟨Z1946,Z5674,Z1946,Z1946⟩,⟨(R u20 Z2647 20),(R Z6420 u104 104),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z321 u8 8),Z3817,(R Z7312 u104 104),(R Z321 u8 8)⟩,⟨Z1348,Z5100,Z1348,Z1348⟩,⟨Z2166,(R (R Z5786 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2820,(R Z6620 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z550,Z4176,(R Z7540 u104 104),Z550⟩,⟨(R u93 Z1493 93),Z5294,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),(R Z5992 u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,Z6832,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4552 u96 96),(R Z7734 u98 98),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1787,Z5531,Z1787,Z1787⟩,⟨(R (R Z2482 u104 104) u128 128),Z6156,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3325,Z6957,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R Z7149 u104 104),(R u65 Z127 65)⟩,⟨Z1165,(R (R Z4971 u76 76) u103 103),Z1165,Z1165⟩,⟨Z1990,(R Z5716 u96 96),Z1990,Z1990⟩,⟨Z2731,(R Z6502 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3874,(R Z7353 u98 98),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1383,(R Z5147 u96 96),Z1383,Z1383⟩,⟨Z2204,(R Z5824 u103 103),Z2204,Z2204⟩,⟨(R u64 Z2848 64),Z6682,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z574,(R (R Z4244 u60 60) u124 124),Z7582,Z574⟩,⟨(R u29 Z1509 29),Z5429,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6024,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3049 u124 124),Z6852,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z936,Z4593,(R Z7755 u98 98),Z936⟩,⟨Z1821,(R (R Z5556 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3380,(R Z6994 u98 98),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7039,(R u65 Z23 65)⟩,⟨(R u20 Z999 20),Z4660,(R Z7804 u104 104),(R u20 Z999 20)⟩,⟨Z1853,(R (R Z5600 u96 96) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6278,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,(R Z7219 u104 104),(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z5015 u76 76),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2083,(R Z5741 u96 96),Z2083,Z2083⟩,⟨Z2773,(R Z6550 u98 98),Z2773,Z2773⟩⟩,⟨⟨Z478,(R (R Z4079 u76 76) u96 96),(R Z7493 u104 104),Z478⟩,⟨Z1412,Z5218,Z1412,Z1412⟩,⟨Z2238,(R (R Z5863 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u49 Z2895 49),Z6768,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z689,(R (R Z4411 u60 60) u124 124),Z7612,Z689⟩,⟨(R u93 Z1591 93),Z5474,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),Z6080,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,Z7090,(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R (R Z4700 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1928,(R (R Z5647 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3767,Z7258,(R u72 Z286 72)⟩,⟨Z1327,(R (R (R Z5048 u60 60) u76 76) u124 124),Z1327,Z1327⟩,⟨Z2150,Z5760,Z2150,Z2150⟩,⟨Z2796,Z6588,Z2796,Z2796⟩⟩,⟨⟨Z513,(R Z4119 u76 76),(R Z7526 u98 98),Z513⟩,⟨(R u29 Z1472 29),(R Z5261 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2268 u60 60),Z5958,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2989,Z6807,Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),(R Z4527 u96 96),Z7703,(R Z748 u16 16)⟩,⟨Z1729,(R (R Z5496 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u109 Z2411 109),(R Z6130 u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3273 64),Z6926,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R (R Z7129 u98 98) u104 104),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4918 u60 60) u76 76) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5694,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2675 u124 124),Z6428,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z325 u8 8),Z3824,(R Z7322 u98 98),(R Z325 u8 8)⟩,⟨Z1353,Z5114,Z1353,Z1353⟩,⟨Z2178,Z5796,Z2178,Z2178⟩,⟨(R Z2834 u103 103),Z6636,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z556,Z4183,(R Z7544 u104 104),Z556⟩,⟨(R u93 Z1497 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),(R Z6000 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3024 u60 60),(R Z6839 u98 98),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4559 u103 103),(R Z7739 u98 98),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2494 49),Z6182,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3333,Z6964,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z7165,Z139⟩,⟨Z1192,(R Z4977 u76 76),Z1192,Z1192⟩,⟨Z2001,(R Z5721 u96 96),Z2001,Z2001⟩,⟨Z2749,Z6512,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R Z7357 u98 98),(R u1 Z414 1)⟩,⟨Z1389,Z5158,Z1389,Z1389⟩,⟨Z2211,(R Z5833 u103 103),Z2211,Z2211⟩,⟨Z2852,(R Z6721 u98 98),Z2852,Z2852⟩⟩,⟨⟨Z581,Z4333,(R (R Z7589 u98 98) u104 104),Z581⟩,⟨(R u93 Z1533 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6036,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6857 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z980,(R (R Z4612 u60 60) u124 124),(R Z7770 u104 104),Z980⟩,⟨Z1825,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2515 113),Z6238,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3390,(R Z7001 u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,Z7054,(R u65 Z27 65)⟩,⟨(R u20 Z1003 20),Z4667,(R Z7813 u104 104),(R u20 Z1003 20)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R Z5605 u60 60) u96 96) u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z256,Z3735,(R Z7240 u104 104),Z256⟩,⟨Z1254,(R Z5022 u76 76),Z1254,Z1254⟩,⟨(R u45 Z2095 45),(R Z5745 u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2777,(R Z6560 u98 98),Z2777,Z2777⟩⟩,⟨⟨Z495,(R Z4087 u76 76),Z7497,Z495⟩,⟨(R u20 Z1418 20),(R Z5224 u96 96),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2242,(R (R Z5867 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u113 Z2933 113),Z6772,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4422,(R (R Z7689 u98 98) u104 104),(R Z695 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,Z6088,Z2382,Z2382⟩,⟨Z3229,Z6906,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,Z7096,(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),(R (R Z4722 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1937,(R Z5654 u96 96),Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z6394,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z3794,(R Z7267 u104 104),Z290⟩,⟨Z1335,(R (R (R Z5055 u60 60) u76 76) u124 124),Z1335,Z1335⟩,⟨Z2156,(R Z5767 u103 103),Z2156,Z2156⟩,⟨Z2807,(R Z6604 u104 104),Z2807,Z2807⟩⟩,⟨⟨Z518,(R Z4147 u96 96),(R Z7531 u104 104),Z518⟩,⟨(R u93 Z1485 93),(R Z5266 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z5968,Z2279,Z2279⟩,⟨(R Z2993 u124 124),Z6811,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z776,(R Z4540 u96 96),(R Z7708 u104 104),Z776⟩,⟨Z1735,(R (R Z5506 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u109 Z2424 109),(R Z6138 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3280 64),(R Z6949 u98 98),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R Z7133 u98 98),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R Z4957 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1975 u98 98),Z5703,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6436,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z332 72),Z3850,Z7327,(R u72 Z332 72)⟩,⟨Z1357,Z5125,Z1357,Z1357⟩,⟨Z2185,Z5801,Z2185,Z2185⟩,⟨(R Z2839 u103 103),Z6656,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4199,Z7553,(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6008,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,(R Z6843 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z926,Z4567,(R (R Z7744 u98 98) u104 104),Z926⟩,⟨(R Z1812 u103 103),Z5544,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2499 49),Z6198,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3351,(R Z6982 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3692,Z7181,(R u20 Z161 20)⟩,⟨(R Z1196 u88 88),(R Z4984 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2033,(R (R Z5725 u96 96) u103 103),Z2033,Z2033⟩,⟨Z2755,Z6518,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z441 65),Z3890,Z7365,(R u65 Z441 65)⟩,⟨Z1394,Z5172,Z1394,Z1394⟩,⟨Z2215,(R (R Z5844 u60 60) u124 124),Z2215,Z2215⟩,⟨(R u64 Z2857 64),Z6735,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4347,(R Z7593 u98 98),(R Z588 u16 16)⟩,⟨Z1553,(R Z5455 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z6052,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6861 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4624 u103 103),(R Z7774 u104 104),(R Z985 u84 84)⟩,⟨Z1829,(R (R Z5569 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2521 113),(R Z6254 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,Z7005,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35563 ok35563)
