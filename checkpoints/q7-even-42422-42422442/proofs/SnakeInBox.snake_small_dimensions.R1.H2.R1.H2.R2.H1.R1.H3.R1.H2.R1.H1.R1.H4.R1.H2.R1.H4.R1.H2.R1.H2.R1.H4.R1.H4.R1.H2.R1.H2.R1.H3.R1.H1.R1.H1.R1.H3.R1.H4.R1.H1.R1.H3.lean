import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s9991 : Store4 := (node (node (node (node (node (lf 1335429) (lf 9150666052579048063176) (lf 127554489745446) (lf 1335429)) (node (lf 57728185999397) (lf 3359035) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 1144031966183538774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 48934106603593) (lf 117661166649416) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13356032135) (lf 112434528969722038816768052) (lf 16510484598) (lf 13356032135)) (node (lf 15973343398) (lf 3408225) (lf 15973343398) (lf 15973343398)) (node (lf 57730333745223) (lf 11274649640) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007709) (lf 131955757547606) (lf 1007709) (lf 1007709))) (node (node (lf 46732801187861) (lf 16712016089) (lf 1071975472529522776) (lf 46732801187861)) (node (lf 135252279746726) (lf 3359103) (lf 135252279746726) (lf 135252279746726)) (node (lf 114362968260804) (lf 11677368366) (lf 114362968260804) (lf 114362968260804)) (node (lf 1040479) (lf 101164197019656) (lf 1040479) (lf 1040479))) (node (node (lf 1351843) (lf 3391773) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 14362632278) (lf 4362592311) (lf 4362592311)) (node (lf 64327672045637) (lf 16643981364) (lf 64327672045637) (lf 64327672045637)) (node (lf 1925283) (lf 101164465455116) (lf 1925283) (lf 1925283)))) (node (node (node (lf 1597587) (lf 1957999) (lf 108863999754296) (lf 1597587)) (node (lf 128104447385737) (lf 3408193) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 11677319196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66526426882121) (lf 139651399532616) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1155085) (lf 66528440148023) (lf 7305793459875714990136) (lf 1155085)) (node (lf 29140480991253) (lf 3539297) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933166948361) (lf 11275075624) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728715) (lf 16643981408) (lf 1728715) (lf 1728715))) (node (node (lf 14429642899) (lf 14093884496544365527102) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 1335324) (lf 35737953558581) (lf 35737953558581)) (node (lf 114362968211596) (lf 117659421818926) (lf 114362968211596) (lf 114362968211596)) (node (lf 1585320401457348696) (lf 7305793433487435923464) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92370051022980) (lf 3522845) (lf 92370051022980) (lf 92370051022980)) (node (lf 8523341871) (lf 16107724912) (lf 8523341871) (lf 8523341871)) (node (lf 972894631594852500) (lf 12214599734) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 15369543845) (lf 135249997512726) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 9463472261) (lf 8523735087) (lf 12348981304) (lf 9463472261)) (node (lf 3154485291) (lf 3547567) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 13422362652) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 119311441764553) (lf 136353133035596) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1171471) (lf 140204310421719) (lf 8560181070686570725444) (lf 1171471)) (node (lf 11363716797751741530132) (lf 3277173) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 128106595131529) (lf 426028) (lf 128106595131529) (lf 128106595131529)) (node (lf 6510321693) (lf 1144031961552699444) (lf 6510321693) (lf 6510321693))) (node (node (lf 237595) (lf 2089209) (lf 237595) (lf 237595)) (node (lf 66524816023605) (lf 1335348) (lf 66524816023605) (lf 66524816023605)) (node (lf 132505178579145) (lf 139649654702126) (lf 132505178579145) (lf 132505178579145)) (node (lf 193520556802136) (lf 936857583271591944) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 100617059377319) (lf 3326247) (lf 100617059377319) (lf 100617059377319)) (node (lf 21475369022) (lf 17047249022) (lf 21475369022) (lf 21475369022)) (node (lf 1761367) (lf 13422362688) (lf 1761367) (lf 1761367)) (node (lf 16577847527) (lf 13959987236) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 2617319431) (lf 16175194321) (lf 13960265798) (lf 2617319431)) (node (lf 1351139264859291684) (lf 3359055) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1646665) (lf 786460) (lf 1646665) (lf 1646665)) (node (lf 136354006221012) (lf 131955623329876) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 1712265) (lf 2039929) (lf 972891881875374148) (lf 1712265)) (node (lf 65424633159703) (lf 3539321) (lf 65424633159703) (lf 65424633159703)) (node (lf 15772262603) (lf 786476) (lf 15772262603) (lf 15772262603)) (node (lf 6510338135) (lf 1071957874639224888) (lf 6510338135) (lf 6510338135))) (node (node (lf 1826959) (lf 3482023) (lf 1826959) (lf 1826959)) (node (lf 16644513974) (lf 13423108168) (lf 16644513974) (lf 16644513974)) (node (lf 5839167571) (lf 13690830900) (lf 5839167571) (lf 5839167571)) (node (lf 1892547) (lf 972891877848842248) (lf 1892547) (lf 1892547))) (node (node (lf 57727112241189) (lf 3457327) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 1080980471888609364) (lf 1614019) (lf 1614019)) (node (lf 9076798002144061571222) (lf 786496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1908841) (lf 101166210285606) (lf 1908841) (lf 1908841))))) (node (node (node (node (lf 1597573) (lf 9150666052579048063144) (lf 135251071254566) (lf 1597573)) (node (lf 57727112224777) (lf 3391803) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 131954482479200) (lf 117111747322053) (lf 117111747322053)) (node (lf 66526426882133) (lf 13422559304) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 13490266249) (lf 2023543) (lf 127557845188696) (lf 13490266249)) (node (lf 15973343374) (lf 3473761) (lf 15973343374) (lf 15973343374)) (node (lf 48933166964745) (lf 11274715176) (lf 48933166964745) (lf 48933166964745)) (node (lf 778323) (lf 136353804124246) (lf 778323) (lf 778323))) (node (node (lf 10000416900) (lf 16712016057) (lf 10000416900) (lf 10000416900)) (node (lf 1107986675685179542) (lf 3383707) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 936861435992506508) (lf 100067235512366) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114587351) (lf 107761266884616) (lf 17114587351) (lf 17114587351))) (node (node (lf 1368227) (lf 3440925) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 1335392) (lf 4362592303) (lf 4362592303)) (node (lf 102762974726248130400632852) (lf 17046683700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8929278100447367282850) (lf 972891878251495438) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 7158066364012550996100) (lf 8523751535) (lf 13960151096) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 3440961) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 426012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332287332425) (lf 117661435084876) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 42334217805837) (lf 69826975031351) (lf 7969885253729721565240) (lf 42334217805837)) (node (lf 64324987412517) (lf 3285391) (lf 64324987412517) (lf 64324987412517)) (node (lf 57729259970569) (lf 136350717116456) (lf 57729259970569) (lf 57729259970569)) (node (lf 14899888330) (lf 17046683744) (lf 14899888330) (lf 14899888330))) (node (node (lf 12282159239) (lf 115457101795695841518534718) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 11275624488) (lf 66524279136309) (lf 66524279136309)) (node (lf 7449698375) (lf 11677728814) (lf 7449698375) (lf 7449698375)) (node (lf 1585320401457348696) (lf 936856483759947784) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 125355399856260) (lf 3178789) (lf 125355399856260) (lf 125355399856260)) (node (lf 175926223028280) (lf 16644333688) (lf 175926223028280) (lf 175926223028280)) (node (lf 118761551708308) (lf 131953610063926) (lf 118761551708308) (lf 118761551708308)) (node (lf 7986798663) (lf 91270471270436) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 13221568645) (lf 1144046262788374758) (lf 135252279214136) (lf 13221568645)) (node (lf 24741897609229) (lf 3195205) (lf 24741897609229) (lf 24741897609229)) (node (lf 963880284776317062) (lf 13690830876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136903762043093) (lf 139651667968076) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 11745222795) (lf 140204310323415) (lf 8781541999571487998020) (lf 11745222795)) (node (lf 31339772698647) (lf 3342711) (lf 31339772698647) (lf 31339772698647)) (node (lf 128107132035209) (lf 12214255660) (lf 128107132035209) (lf 128107132035209)) (node (lf 6241820701) (lf 972852292208517128) (lf 6241820701) (lf 6241820701))) (node (node (lf 1279038238836817932) (lf 2089201) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524279119913) (lf 12215148598) (lf 66524279119913) (lf 66524279119913)) (node (lf 14027432137) (lf 12214255668) (lf 14027432137) (lf 14027432137)) (node (lf 1876163) (lf 7969885227341442498568) (lf 1876163) (lf 1876163))) (node (node (lf 1384489) (lf 3391789) (lf 1384489) (lf 1384489)) (node (lf 21475369016) (lf 116561319460892) (lf 21475369016) (lf 21475369016)) (node (lf 65426915254343) (lf 13690830912) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040911047) (lf 118758262374436) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 4765048839) (lf 16175145169) (lf 118760544075846) (lf 4765048839)) (node (lf 1351139264859291660) (lf 3539285) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 48933166964805) (lf 16107044892) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354006221000) (lf 136353669906516) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 114358739894408) (lf 66528440393785) (lf 8560262135479863541828) (lf 114358739894408)) (node (lf 93696104730989123407855654) (lf 3187075) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 13758980235) (lf 16107044908) (lf 13758980235) (lf 13758980235)) (node (lf 794719) (lf 1107986671658254392) (lf 794719) (lf 794719))) (node (node (lf 14899396750) (lf 3514795) (lf 14899396750) (lf 14899396750)) (node (lf 16644513960) (lf 13423370312) (lf 16644513960) (lf 16644513960)) (node (lf 14430150867) (lf 14362001460) (lf 14430150867) (lf 14430150867)) (node (lf 1892515) (lf 8560262102494514708488) (lf 1892515) (lf 1892515))) (node (node (lf 31338833174537) (lf 3391797) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 1144030866671910996) (lf 1630403) (lf 1630403)) (node (lf 9076798001593970114710) (lf 16107044928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528037642313) (lf 108862791794726) (lf 66528037642313) (lf 66528037642313))))) (node (node (node (node (lf 1335431) (lf 8855486620552901755048) (lf 7305793449980110340134) (lf 1335431)) (node (lf 128104447402149) (lf 3350935) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377247941) (lf 139651063988320) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332287348809) (lf 131954818023496) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 900812293645844612) (lf 69827109511255) (lf 14496464984) (lf 900812293645844612)) (node (lf 130853629116558) (lf 3490145) (lf 130853629116558) (lf 130853629116558)) (node (lf 57729259986953) (lf 11274813480) (lf 57729259986953) (lf 57729259986953)) (node (lf 104576584825608356753915930) (lf 139652339056726) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1237015) (lf 1040507) (lf 1237015) (lf 1237015)) (node (lf 135252212498582) (lf 3473791) (lf 135252212498582) (lf 135252212498582)) (node (lf 114362968260748) (lf 11677466670) (lf 114362968260748) (lf 114362968260748)) (node (lf 1827031) (lf 127552476479496) (lf 1827031) (lf 1827031))) (node (node (lf 29140078370853) (lf 3473693) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 1597536) (lf 8523358271) (lf 8523358271)) (node (lf 119311307530437) (lf 12214337590) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852564517) (lf 91269531746326) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 2483101701) (lf 69826572574767) (lf 118759604551736) (lf 2483101701)) (node (lf 828755251310133384) (lf 3506497) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839069255) (lf 12214255644) (lf 5839069255) (lf 5839069255)) (node (lf 66526963769429) (lf 13690994764) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 13758472331) (lf 113038991888536552793096246) (lf 936857587298123844) (lf 13758472331)) (node (lf 64325255864357) (lf 3457393) (lf 64325255864357) (lf 64325255864357)) (node (lf 57730333745161) (lf 139649252048936) (lf 57730333745161) (lf 57730333745161)) (node (lf 6510321749) (lf 139654620758136) (lf 6510321749) (lf 6510321749))) (node (node (lf 14429642887) (lf 17114783983) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 1335340) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449665551) (lf 131953073193006) (lf 7449665551) (lf 7449665551)) (node (lf 193520556818524) (lf 7969876220142187741192) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1368103) (lf 3260709) (lf 1368103) (lf 1368103)) (node (lf 175926223028280) (lf 16644595832) (lf 175926223028280) (lf 175926223028280)) (node (lf 117112082825364) (lf 136351656640566) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986798631) (lf 101166076067876) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 11074117765) (lf 202317723713644) (lf 13960249412) (lf 11074117765)) (node (lf 59926403915789) (lf 3211591) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 14227767324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136903762026697) (lf 117661971955796) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 1171591) (lf 140204310192311) (lf 891820486144081988) (lf 1171591)) (node (lf 65424767508519) (lf 3449251) (lf 65424767508519) (lf 65424767508519)) (node (lf 8560262142083443769540) (lf 524332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6241755165) (lf 972852294557827080) (lf 6241755165) (lf 6241755165))) (node (node (lf 1279072873654468628) (lf 2040049) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 66524816023593) (lf 1335360) (lf 66524816023593) (lf 66524816023593)) (node (lf 16174948557) (lf 524340) (lf 16174948557) (lf 16174948557)) (node (lf 1876131) (lf 8560181037701221892104) (lf 1876131) (lf 1876131))) (node (node (lf 31338833174565) (lf 3457325) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 963886881576763476) (lf 565315) (lf 565315)) (node (lf 135804116066455) (lf 14227767360) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781959) (lf 127554355527716) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 13355835527) (lf 7986913395) (lf 14497218648) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 3391835) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729259987013) (lf 16643981340) (lf 57729259987013) (lf 57729259987013)) (node (lf 136354006204616) (lf 139652204838996) (lf 136354006204616) (lf 136354006204616))) (node (node (lf 14161191059) (lf 13872496543862660726840) (lf 972891882009591878) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 3219847) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12249124504285601153036) (lf 16643981356) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523620447) (lf 90169080578056) (lf 8523620447) (lf 8523620447))) (node (node (lf 303139) (lf 3547567) (lf 303139) (lf 303139)) (node (lf 516139) (lf 13691805772) (lf 516139) (lf 516139)) (node (lf 64327135158341) (lf 786484) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990891) (lf 8781623031379431981064) (lf 1990891) (lf 1990891))) (node (node (lf 57728185999399) (lf 3424565) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 117660831187030) (lf 1663171) (lf 1663171)) (node (lf 1777753) (lf 16643981376) (lf 1777753) (lf 1777753)) (node (lf 62129453998121) (lf 13960003622) (lf 62129453998121) (lf 62129453998121))))) (node (node (node (node (lf 1597575) (lf 62129722466349) (lf 107764488110136) (lf 1597575)) (node (lf 128104447402121) (lf 3375425) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 11274616860) (lf 117111747289221) (lf 117111747289221)) (node (lf 66526963769431) (lf 136352864600136) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 111060205011083) (lf 69827109511223) (lf 135254426697816) (lf 111060205011083)) (node (lf 3691421747) (lf 3514795) (lf 3691421747) (lf 3691421747)) (node (lf 57730333745221) (lf 112161460944936) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827019) (lf 16107044960) (lf 1827019) (lf 1827019))) (node (node (lf 12282159251) (lf 14093884496544902398014) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 3506559) (lf 1515577) (lf 1515577)) (node (lf 112713499443340) (lf 112161863598126) (lf 112713499443340) (lf 112713499443340)) (node (lf 2089183) (lf 7305739390291907379208) (lf 2089183) (lf 2089183))) (node (node (lf 88255274414891845003001860) (lf 3490077) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 16107462768) (lf 8523341879) (lf 8523341879)) (node (lf 118761551708356) (lf 112162400469046) (lf 118761551708356) (lf 118761551708356)) (node (lf 6778560549) (lf 101165136543766) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 4630814725) (lf 7584210991) (lf 127555697705016) (lf 4630814725)) (node (lf 1044936279962468516) (lf 3522881) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217821732469624815622) (lf 524316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66526963769417) (lf 131955086458956) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 13758472325) (lf 140204444672215) (lf 7969885260326791331908) (lf 13758472325)) (node (lf 11363446580124630417428) (lf 3482023) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 128106595147913) (lf 11677319212) (lf 128106595147913) (lf 128106595147913)) (node (lf 6510321741) (lf 9371765740242601426990) (lf 6510321741) (lf 6510321741))) (node (node (lf 14429905047) (lf 140204243271902) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542185) (lf 11678277678) (lf 35737953542185) (lf 35737953542185)) (node (lf 1504262754990112782) (lf 136351119769646) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 193520556818520) (lf 8560172030501967134728) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 88859811120682653817520134) (lf 3162407) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028280) (lf 17046986878) (lf 175926223028280) (lf 175926223028280)) (node (lf 118761551593620) (lf 139650191573046) (lf 118761551593620) (lf 118761551593620)) (node (lf 6912794663) (lf 108862657576996) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 13221798021) (lf 202317723713640) (lf 118760409858116) (lf 13221798021)) (node (lf 1351104630041640972) (lf 3457357) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1035945575395639430) (lf 14362001436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 119311374647496) (lf 14227865684) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 1433743) (lf 9372063017957968363734) (lf 9076689904751377694788) (lf 1433743)) (node (lf 65424767508503) (lf 3506553) (lf 65424767508503) (lf 65424767508503)) (node (lf 630859) (lf 14362001452) (lf 630859) (lf 630859)) (node (lf 1826911) (lf 12349038648) (lf 1826911) (lf 1826911))) (node (node (lf 1279072873654468620) (lf 17047683312) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 136901614297257) (lf 1597504) (lf 136901614297257) (lf 136901614297257)) (node (lf 16174948553) (lf 13422362676) (lf 16174948553) (lf 16174948553)) (node (lf 1990887) (lf 891787500795248648) (lf 1990887) (lf 1990887))) (node (node (lf 22542605918217) (lf 3359023) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 116561319559252) (lf 581699) (lf 581699)) (node (lf 9076798002144061571270) (lf 14362001472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 15503777959) (lf 7305793448880598712356) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13355901063) (lf 66528305913909) (lf 15570960488) (lf 13355901063)) (node (lf 11745411214) (lf 3375457) (lf 11745411214) (lf 11745411214)) (node (lf 40136939708425) (lf 17046683676) (lf 40136939708425) (lf 40136939708425)) (node (lf 778333) (lf 14362083414) (lf 778333) (lf 778333))) (node (node (lf 1220629) (lf 16712130793) (lf 8560262136579375169606) (lf 1220629)) (node (lf 101167352037526) (lf 3416479) (lf 101167352037526) (lf 101167352037526)) (node (lf 114912724082885) (lf 17046683692) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523604055) (lf 91268592222216) (lf 8523604055) (lf 8523604055))) (node (node (lf 319523) (lf 3375389) (lf 319523) (lf 319523)) (node (lf 11585104751532353863706) (lf 14228676692) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 64327403610181) (lf 16107044916) (lf 64327403610181) (lf 64327403610181)) (node (lf 1925315) (lf 972852294088065032) (lf 1925315) (lf 1925315))) (node (node (lf 57727112241161) (lf 3424567) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 1080981571400237142) (lf 1728707) (lf 1728707)) (node (lf 53332287348821) (lf 17046683712) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905372803273) (lf 118758396592166) (lf 136905372803273) (lf 136905372803273))))))
set_option maxRecDepth 524288 in
private def p9991 : Prog := (q (q (ReplayFast.packedGroup 6 0x5c40a5815d85be06020a5c0fb07a60434087c0f901f604640ec81d302be0f141ed8201021e094418082ff03be07641098438821f0b7c0ec815f01f60f7c1e983b3076a0bd40ef80ff03fe05dc0db81c304260f74161810f05f2082c17d410f82ba05840a5810f089507fe0af80f901f60f141ed811903a607640ff42df81f203fc0b3415f81f60bd408d83d701f203fc0b382f502be0b7a17ac0f90785060617a82fd03020bda117c1c3045d049e1e4812707a910e610583dc87b30f6407d80f90872047c21e428f851e0932215c0fb08310f2e21580fb01f20f2a21dc0fb08350f4607c841687970f2c08d83d0885704a4215422f81f603fc117442d81ca03ba176c2df031a0bb2215c0fb01f2048c2164429807210720ffc23f040104d60ff8134848f091c0b64285819a0a121e3c42b085204a41e344118822057c20342b18562073a0d4c1a902cd085610a825905450a06068828084ff09fc14643f5833e113415c428187ea0a02217c1b9030e072a210c0e902e90a560de829503950ebe07280e301c20eba17ac18503160bd21e6c3ad031e0e22095c3cd02560f6a14ac295053d10060de80e508a10fd622680f287d703940f54125824a10ec08f843e878b04941e6812b823a0f4a092c125025610ba1dfc37502fe0dda0bac1bd02e90236030808c877b00bc005408d80c602321cac26103490c560c68314870f0e1c0c3818d07290e1e1d1817f07350e061ba818d06f901f603e83a3030a0e1a13fc1ed033d078615881a4815300ac10380a882f310841fe80b5081502f607080bc827b07140bc40df827a0d72055c09101bd02660ee80df0156026205dc0a701c20a1413f80ba817b032405e40a183b6078410980a0811f0184031808e84db03a413642b981ca034407742af850e0b04141413d855e0de2036c06d013d02a609e81e90349025e0548096855f03441d44147820a051a0a8c151055d0a2e15c81a908a502f614580bc860b06cc0208054850b0384077426381ce0a1208ac263022a02ba181c0e505090b1e025823a828f051c0d4816c85870c1410583028027004c0a442b385660de215fc19102b60ae608181688143018c05042378096011c00541c1838208da0c9c19302d50ade0e2805a85270714027805a84b7096c163408181021002041c1c7057501fe03f83f505260f1203fc2b700fe020c1f541f183e20de215bc3bd00f20efa13ec1fb042d09b6160827c844309b4110424f846a093a0f8c1f1075109f60e0827c856b04340c4841a84cb06a40a341e983d20992159c3a9019a0da2158c2c501e10abe081814883e30354194413581f203ec09a4195838e093a0b7c195020605ba0f5c24503d506fe07481f080fb063c03e406b81ce06fa00bc01700d506d60d781cc834b06d40d2422b836a03bc16281a4837f06fc115422d837206c40e54175839605d411640f5801e079c07a42ab846a0312117c22f02ed06960158056826f06bc0158057034a04da145c0ef04ff09fc14542a78092013400542a582b606440818166826f06bc09b4279837a09d40ba81ca84eb039c13a427384e6073211bc21104f208da14ec1ad031a072213ac1bd04e904f6048809a826f04dc09e4283837e0a0a14dc0e504590a160e08284852f07240f682b681db033c07641f1841a07c214ac2c103e10a4e03b840083df07bc14d429184ba0ae2142c20b03e10a0e112822c829f04dc0a74281830e067a13ec21103e108ae115822c84eb089c1164271806e028a0d2c1a504c901c6038809e84d3007c089403d807a010a080c01d0201093605681e500b901ee126807a821f043c150424b84ce07c2124c1f30579019e03383ec848f06a40a1423b838e016a0ebc13b004d01f60c3838080f7075c03d406787ea01f41f54019816a006202ac05100a9017602e806680af014402b405380a2014a05ec0c9017908de122824a845b091412341f1848a09220f7c29104d107b615382a4834b0abc14b4115856a09f2087c2bf021d037e15f80de821f0a740d240df8506037a037c01b00dd01ae030806a821303e4084410183e6045203dc1f100f503d607a810080f7093411b401980f600640f6823b021d07ae0de844882e70b0c14080de821f017c10e822d02e609c2085c0f90215017e02f810e82e70a14159410f83da0aaa037c05f03de01ba07bc0f703d605cc08741f785260a520d3c1a70281008601081f682f3056c0bc411181f60442034c0cf04e90056030801500d109d61b080d506a907a61578274813b024404e406b83d201aa13fc2b504fd0aae05a806e84db09b415582b088af038c0764455889e072a229c103028511460e6844f81e2113615282a70519112e0d6818b0391045e00f811688930734124817585820a7a08bc0fb02ea07d408b444782b606aa089c0fb0225045607d811483ef03ec0fb8114857b03ec08b42ad82b605b214cc2c305310a4e15e829284e7098415041dd857e09ca0ebc1d703ba084a12cc25905591116122820b088902f607080bc858b0a24130c2bf04c109ee15f827a857703f407f81aa817b029c05e428f84d609be15d826e84bb09741474279813a0b14157827884ef0b0c13b416b82b605aa160c2c30581111607281c10492110e078826785820b0c143425b84b6099a0e8c1bb0399073e02881b100a9067e0e8819f039d) (q (ReplayFast.packedGroup 6 0x8203ac30f06ea01041aa402183e60084052406380ea030403a837300c600dc149836701c20202060c1b1062502b605682848147095419e40758146018c01b829300ea06ec0da82a10552098412e80c104a2030c06380c5050a0cca063c30f021e0cd203ac1af00ea06ec0da82a104c2030403f831f021e0cfa051c063006e0a4c12980a304aa06ec0da82a10552098412e80c5834a0312051c1af06660cfc0738209014501d603a830e818b030c18782850619030e19e81a50639030619d81a5063502fe07280f08177063c0e440b984160d32056c26704e9021e07180f080c7018c05a80ad068e0c4c1c981b1010d02b603180b5035e02b40dd81cd0542098419781a5061102b60d78087067e02dc18f406380c606ec05a8347015a0c4a031c1af0376073414f829900c60aa412e8251016a02241a18285069d018e0e2824f0526082403140b5861e0dcc03ac1bb035e07341508261034a0cd2031c03100c5013e027823500e9006610680188167068c14e40ad83620222031c1bb029d0186031806106c9018e030836d01a20d4a030c06300c102ae1b780c906c5026e07980ad0519025e0548336812307740718091012e02aa046c1fb047900ae0f082070056069406e81e90135022e0728443037d02260718450810f08441f5407f84160faa03bc08b036900760fa801c8003000403b401d857a045c00e823a80eb06540ad81c700ea08ea005c1c50016016a03cc10302a606a40a140778386056c005819500b601d609e817b03220402039c0e1011901a610f808880cf00fc014828a808701a40214063819a032c1aa406186c203241be405981d2009610881ea80030004043401b800203f2007c00100b1000e00080028017000406a400580160006000800f00e6001412180da800b003c030806300fe00e403c40018172018c06080b500c6003c03080670166090405c80730002001403b840d07da0fe42098025026204bc2088119080e01d407a801b03ee03da05cc063001e0184033823f0167003c05980d305a102ce007807300c6018403381db03aa080c10d840a80f3003c0318061083e0fc403c83fc80eb003c031806107de0fec03a8408801f003c16540ad83da074203bc06300c201da050c109021604fc0b281aa813f03440464007837a001a047c0c90175023605681ca810306ec228406f80a20a1c144817304c2024c02b400f85c601bc00780d905aa023400780c700c6020404f808f016602840278293018a00c411182cd059e0bbc04880e30381023e04f808f014202ce0d882c8814310bc170409f8552097407780e3059d023e031804f05550236175806f80de0b52040c063013d01be007825101ae031c12a82e301420ebc077828705820b3c173808105dd0176072824b0571003e16a80b301720234047807305d60b64098812f0266102c03080cd01a202fc20a83f103ce003c02e826b04de01bc20c40bf80c60ff2059c08d011e02e40fc82d505d603fc171818f018602cc11180bf05a603341428291047902fe03180be8187013c0c782d304fe0a12059c063018602cc16940ff85d60b840c48119033610a205cc08f047e02340318039017205e416940b9811e08fc03180c0816b03fc16940b3824602cc05a83e6816702e405983f88247104c05983e8813f00dc04f407787da0f0403b83f881a7034c1754121819203ca07fc2d101920b5205bc0e303c1021e1198231010d017e02f842c811306cc0208088816702dc0598402816b0fa405a83e481fb01640a340fb803a044a07cc149002e0fc2001c003046d035600182a6810f000c0f1400b8006002a041c0ab05110166001802d0779010e192832b01a20c8a006c0cf01e5002606a80f2800f089414d400380060024003815705b6021c12a8008800f002415d8059038a0b94003800d01f6010c12a8199087a0534220404387c609540cc4007800e0bb2004c08305ca03f417881bd0241000e004800301f203fc021816c8243073414f82c105ae0ba418182f0823f06c40e64081837a06fa033c067023e01d4040411f87f201e4207400d801a0b92003c17d000e04d416d411b806e0a4a006c2d702360034104811f05b9046e08d825305e1047e0d783ea81cf039c0f5400d82360864006411d842a067a08dc1df03b2020c109410f840e04da07ec1b1035a0bca043c119010d02b622680ee81170e54150406580ca0fb2044c30503de058a043c19d000d021607282af0571017e1628054803303a414a400d81fa03e40a04007800e021407c8414800f001c08d80850855001e20e8007001a00640458087011210ec039811903b2074c07c821b040208fc20b840d07e60ffc2128427001e006c147805e803303e400c843a810b00e40064007801a0464003800300490066211811d082d0036006810f0032047c1e8401981f6106c006c0f901f6043c090811903b2074c0918129024a0804102823902560f1c11f8437086a00340ae81df03b203ec07c822f0586084c219400d843a01cc094812301f603e40c2818b0032101404283f7001a079412680ad044104ae07c80fb021e048408c81d303b204941218200824b03e407d810f0296086c090c125024604b40948430821f052c087821b024204aa093c1c30355048607d80f9024e046c09083ce82970f2c1ec412b81f603e4095410f821e) (ReplayFast.packedGroup 6 0x600b801b000e001400c828d03da067c0be801d038e111c09d80010351007618b81bb023d006e00b8007038e00141878377037606c422381cd02760a84000826100aa00fc1564017802e0344079828d03da067c02d8314802f0dd4026830e801f0e6c02783a28013045402a4003801a0c2c0068355001a01b400381b100260d7c01b817103a201fc15082a906c6098412e823b04a2015402b801d06c200fc0148009050a0c8c1a9802300060d5c0cb82b4801b0034002c251000e05c4002817d030e0e1c03e831d02a606c40e882a104c2073c0338056800b001c0098171000a0c3c1bd837d036208b402682a105460dd4130825900ae0154014803f001e0d14001836500620dc40a98103048d000e01b823b004e000a007c01306f6083c014837d00260dec003800f023a09f404a837102a603e2002c171000e005c0d8822d05420aa4130825d00ae01541828121005200fc00d8019006e08ec013839b06da000e01a8003008e041c002809902a6066a00dc051069e034402d401981a203ca00bc2810639003600f800700320dfc18f800d02fa061403d8017071100360dc822d05520974090836f003600341a88045065900660038171003205f40c2817f00560efc00b837080570394009802d036201fc0038399070a014c0b74019800e004c015830f06f606c41168019053e0a8415183450582098412c808100aa0c14022803f06ea082c192816f007100ae0728013005600b40d88295041209c2016c445063500ae07281b9004206c41168295053e09b405c40218636022c184401f8026095a00bc079020605bc017803d02cd004e009801704a60d8a00bc01306aa039418581b100960192009c25304aa05c40038013006e009c0aa801f06fa0c3c1bf808d009a06c413c837506ca005c010819b011e0dc200fc037000e009c0aa8171005602741d6801f009a03841ce836f002e00840cd808f0711005e0aa8151020600bc0d3801680570c7c042831c8027094c12a8171014a004c1be830f06fe023411281b10841004e0718013003f0c7c05083ac8027021418e81b100b1003e19a809f0679001e003802d001e0d54185835f06b200ac198400f816a018c00f83170742003c009401f8112007c14082510721007e02481b9006e06d403b82a10552098412e81210666094419e800900e2007a044c049006e02241c98445071d02260dc81b5053e0a8415482c104c209740d2833f0126039403880ed06410126024828108020c74128831e805b001c0168373066a0d141bd80a9061d00b6031802d01120d241d08097002502260168049037202241a38077065d00b60248063062e0c240dc8088800f018c016835506160d641ad8331034a097c12982c106c6001c032402d84a602d405781bb009207341508261005a028c0d2809d0725028e19f8085014502be0248401063d02961a4834506a202141a7409f81c6027a050c1b1013d023e0c2808e8027018c1c540118022004a018c18f03720a5c018409f8372061c04f409d8362100204cc26502d100c60658229006101a6139805480b706c404d404d860a0984150818d016601a2019c08d06ed00b6031838b00b60c5a013c033027600b40134049836206bc189400f80560cda005c037056e0134024800b001e075a049c33300d60cfa040c08106fd007e1838327034a0c82000c15b024e04e4000401d803e0072048c315063901b60368354811f043421e401d803a09240ca403986e207f410b40138072004a046c18706f9012e0c3804a810706ec05d408180d60d9203dc17f073901b61a080510615000608381050001019612a8360806b00d4163405b834a0cda00dc0e3003501460d8805080a700fc158405183760222025c22502e9006e0d88454802f000c02d401586720d741bc801500360c6400b82550751005e1b4805104a60eac12282270106023c01b806c802b0de419c805306ba012c06d81f100360204194815500ca005400b405384aa006a025c04500360954025835d0696030c1d4404b8182006a00bc0170291008e01181530075006e1bc83a700360ce2022c03700e100c60c4808c803702940188081063200dc11d8045038e014412883a906ba037c079828904c20c141cb804b06d2038405380bd012608a401f839f057e05ac024804d02b6003c0b680050036041c050404b806e08ec12883a90526012c023839f001e00140a98383033609a415a403180620c641a580e304a203c4144826100a20d7406f8305072e013c04180d9076d00c618c805101020e7c1a5835d0062020c1b480c904a20ea406c820f04520ee403d83ba80630d2c071835d073e014412880df075203ac05b828705120e5c13b80530052083c04e803104a20ea41cf823b009602440a983830336044c15a4091808e012c002c149028a041c09d8004802b033c014801480a7098402b805303420242041c3690696020c1ae409384f6098402a8053015e02c40d080950126026200ac065002a0f8205bc159030601a2010c0210221020e07180c9014e020c22b4081816e095404040b7871a02041bc8339016e094c01b83ab01ca0314159822b063103161d4829306320e7c0d2825b050502de05b833881870de415c826d050d02de1a58379016e0c62060c2530755029622283aa81030de41d38339071a00ac18c402181f6))) (q (q (ReplayFast.packedGroup 4 0xdea013c007070200cc152837d031e0dc2012c193007e01a200fc01f003602740024023836201fa010c4450741007e007800302360dda00dc005001a000c00d801d803a001c18b831d031e0a94188401d8122006e12a831b088a0c3a002c00d000e006c0018005036200041bf836f074a0484144826100aa0c1401f839d057e064c1e6400d803a06c400f81bd03960a841308055007e0c14154825d053e0b04006802104f201ac090837d06ea064c1bb4021837a06c40e582a904ba02fc1b2401d803e0074187401f801a00140d8800106de06ec1bf80ab00e5003600d81bd003e06c40e582a904ba003c006811b017e0dda00fc00f0006046c18b401d888a0c6c12a83f50639006e001800f0002046c1d2401980fe0d7a00bc00104ad003e007800106a20d1404e8308801f01b400b800f037a006c0d880190399006e01082550422017418e400f81d2003c187401981d2113a00bc06d0002001c18f81b1002e0dfc0718087051a0ac400681ed007e0e9415f81930712020c1d6401780020c7c036839d00820dfc07182b0801f06c40124005863e0006002800f04a200041858037036206ec0e682a904ba03cc03080710085003e0008354800b01b4000c25100020df418e81b1002e026c0308005001d005e000831d03620c1413082a103a1) (ReplayFast.packedGroup 2 0x7c012800d04aa000c00d81b1004200240c9803f00be0324011836a801306c4072824500460cec1b58399014e0484064804100de0022006c005004a007c0de800d00c210b414681ed002e004c08f801c804b007c00281bd001a0c3c0d8802704aa000c014802506ed00a60d8807500aa097c160836504c6)) (q (ReplayFast.packedGroup 1 0x4c004835506b6095408d8361015a0d4a004c03702aa0ec4005802f002200ea002c003001200140d8801906a90026001830a800b00041b14003800a) (ReplayFast.packedGroup 0 0x150002003c0018007000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9991 : (runProg 5 (evenMask 217) (s9991,get4 s9991 0) p9991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h24 h39 h40 h64 h76 h80 h88 h94 h103 h112 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u128 (R u126 (R u94 Z3197 94) 126) 128)
  have u118 := (R u128 (R u126 (R u94 Z3199 94) 126) 128)
  have u110 := (R u128 (R u126 (R u94 Z3200 94) 126) 128)
  have u79 := (R (R (R u80 (R (R Z826 u76 76) u78 78) 80) u96 96) u112 112)
  have u72 := (R (R (R u80 (R (R Z829 u76 76) u78 78) 80) u96 96) u112 112)
  have good : Claims4 f s9991 := ⟨⟨⟨⟨⟨(R u65 Z22 65),Z2675,(R (R Z7572 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1004,Z3589,Z1004,Z1004⟩,⟨Z1736,Z4692,Z1736,Z1736⟩,⟨Z2244,(R (R Z5015 u12 12) u76 76),Z2244,Z2244⟩⟩,⟨⟨(R u65 Z130 65),Z2970,(R (R (R Z7665 u24 24) u40 40) u88 88),(R u65 Z130 65)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),Z3759,(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨Z1826,(R (R (R Z4937 u12 12) u76 76) u86 86),Z1826,Z1826⟩,⟨(R u45 Z2300 45),(R (R Z5043 u12 12) u76 76),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z478,(R u128 Z3095 128),(R Z7799 u40 40),Z478⟩,⟨(R (R Z1408 u89 89) u95 95),Z3880,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z4966 u12 12) u76 76) u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6818 u24 24) u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3452,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z4098 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2153,(R (R (R Z4988 u12 12) u76 76) u90 90),Z2153,Z2153⟩,⟨(R u113 Z2517 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2787,(R (R Z7634 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1031,Z3615,Z1031,Z1031⟩,⟨Z1761,(R (R (R Z4907 u12 12) u76 76) u78 78),Z1761,Z1761⟩,⟨Z2250,(R (R Z5020 u12 12) u76 76),Z2250,Z2250⟩⟩,⟨⟨Z247,Z3009,Z7688,Z247⟩,⟨Z1315,Z3764,Z1315,Z1315⟩,⟨Z1833,(R (R (R Z4947 u12 12) u76 76) u112 112),Z1833,Z1833⟩,⟨(R u109 Z2322 109),(R (R (R Z5048 u12 12) u76 76) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3235 u64 64),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R (R (R Z4050 u12 12) u76 76) u78 78),Z1414,Z1414⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z4973 u12 12) u76 76),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6839,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z3458,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u29 Z1568 29),(R (R Z4108 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2184 u110 110),(R (R (R Z4997 u12 12) u76 76) u112 112),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2558 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u39 Z2807 39),(R (R (R Z7640 u24 24) u88 88) u122 122),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z3620,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),(R (R (R Z4911 u12 12) u76 76) u78 78),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2270,(R (R Z5026 u12 12) u76 76),Z2270,Z2270⟩⟩,⟨⟨Z300,Z3037,Z7735,Z300⟩,⟨(R Z1330 u30 30),Z3847,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z1860,(R (R (R (R Z4953 u12 12) u76 76) u86 86) u90 90),Z1860,Z1860⟩,⟨(R u45 Z2333 45),(R Z5642 u90 90),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R u128 (R u126 Z3291 126) 128),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1426,(R (R (R Z4070 u12 12) u76 76) u90 90),Z1426,Z1426⟩,⟨Z2068,(R (R Z4978 u12 12) u76 76),Z2068,Z2068⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6848 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z967,Z3506,Z967,Z967⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R Z4120 u12 12) u76 76),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2189,(R (R (R Z5002 u12 12) u76 76) u96 96),Z2189,Z2189⟩,⟨(R u113 Z2612 113),(R (R (R Z7504 u24 24) u40 40) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z2874 128),(R (R (R Z7652 u24 24) u40 40) u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1117 u24 24) u30 30),Z3680,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1818,(R (R (R (R Z4916 u12 12) u76 76) u78 78) u112 112),Z1818,Z1818⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z5038 u12 12) u76 76),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3052,(R Z7741 u40 40),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1380,Z3864,Z1380,Z1380⟩,⟨(R u109 Z1905 109),(R (R (R (R Z4961 u12 12) u76 76) u86 86) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u45 Z2383 45),Z6519,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3335,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R Z4082 u12 12) u76 76),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2084 45),(R (R (R Z4982 u12 12) u76 76) u90 90),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2513 113),(R Z6856 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z993,Z3540,Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2238,(R (R (R (R Z5007 u12 12) u76 76) u96 96) u112 112),Z2238,Z2238⟩,⟨Z2628,(R (R Z7567 u24 24) u88 88),Z2628,Z2628⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2676,(R (R Z7576 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1005,Z3591,Z1005,Z1005⟩,⟨Z1749,(R Z4696 u112 112),Z1749,Z1749⟩,⟨Z2245,(R (R (R Z5016 u12 12) u76 76) u112 112),Z2245,Z2245⟩⟩,⟨⟨(R u72 Z186 72),Z2999,(R (R Z7667 u24 24) u88 88),(R u72 Z186 72)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z3761,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨Z1827,(R (R (R Z4939 u12 12) u76 76) u90 90),Z1827,Z1827⟩,⟨(R u45 Z2302 45),(R (R Z5044 u12 12) u76 76),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R u128 Z3096 128),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1410 u89 89),Z3881,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z1972 u110 110),(R (R Z4967 u12 12) u76 76),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u109 Z2420 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3454,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R (R (R Z4102 u12 12) u76 76) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2159,(R (R (R Z4990 u12 12) u76 76) u90 90),Z2159,Z2159⟩,⟨(R u113 Z2521 113),(R Z7145 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u39 Z2795 39),(R (R (R Z7635 u24 24) u40 40) u88 88),(R u65 Z34 65)⟩,⟨Z1035,Z3616,Z1035,Z1035⟩,⟨Z1762,(R (R (R (R Z4908 u12 12) u76 76) u78 78) u90 90),Z1762,Z1762⟩,⟨Z2253,(R (R Z5023 u12 12) u76 76),Z2253,Z2253⟩⟩,⟨⟨Z267,Z3018,Z7698,Z267⟩,⟨Z1316,Z3823,Z1316,Z1316⟩,⟨Z1834,(R (R Z4949 u12 12) u76 76),Z1834,Z1834⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R Z5050 u12 12) u76 76) u112 112),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u79 Z555 79),Z3237,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1417,(R (R Z4058 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u39 Z1989 39),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6840 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z3488,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R Z4110 u12 12) u76 76),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z4998 u12 12) u76 76),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u49 Z2589 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2834 u103 103),(R (R Z7641 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1101,Z3633,Z1101,Z1101⟩,⟨(R Z1813 u103 103),(R (R (R Z4912 u12 12) u76 76) u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2271,(R (R Z5028 u12 12) u76 76),Z2271,Z2271⟩⟩,⟨⟨(R u72 Z329 72),Z3042,Z7737,(R u72 Z329 72)⟩,⟨Z1368,Z3857,Z1368,Z1368⟩,⟨Z1863,(R (R (R Z4954 u12 12) u76 76) u86 86),Z1863,Z1863⟩,⟨(R u45 Z2336 45),Z6001,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R u128 (R u126 Z3292 126) 128),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1428,(R (R Z4074 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u72 Z2069 72),(R (R (R Z4979 u12 12) u76 76) u90 90),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2509 113),Z6849,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z989,Z3528,Z989,Z989⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R Z4164 u78 78),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2197,(R (R (R Z5003 u12 12) u76 76) u96 96),Z2197,Z2197⟩,⟨(R u113 Z2613 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 Z2883 128),(R (R Z7653 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1119 u24 24) u30 30),Z3715,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1820,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1820,Z1820⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5039 u12 12) u76 76),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3056,Z7748,(R (R u72 Z402 72) u88 88)⟩,⟨Z1382,Z3866,Z1382,Z1382⟩,⟨(R u109 Z1906 109),(R (R (R Z4962 u12 12) u76 76) u86 86),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6527,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z3337,(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R Z4084 u12 12) u76 76),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u109 Z2110 109),(R (R (R Z4985 u12 12) u76 76) u90 90),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2514 113),Z6863,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z997,Z3564,Z997,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4672,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2241,(R (R (R Z5008 u12 12) u76 76) u96 96),Z2241,Z2241⟩,⟨Z2645,(R (R Z7569 u24 24) u88 88),Z2645,Z2645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2677,Z7588,(R u65 Z26 65)⟩,⟨Z1019,Z3613,Z1019,Z1019⟩,⟨Z1755,(R Z4708 u112 112),Z1755,Z1755⟩,⟨Z2247,(R (R Z5017 u12 12) u76 76),Z2247,Z2247⟩⟩,⟨⟨(R Z191 u76 76),Z3005,(R (R (R Z7670 u24 24) u88 88) u122 122),(R Z191 u76 76)⟩,⟨(R (R Z1199 u88 88) u95 95),Z3762,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z1828,(R (R (R Z4941 u12 12) u76 76) u96 96),Z1828,Z1828⟩,⟨(R u45 Z2312 45),(R (R Z5046 u12 12) u76 76),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z512,(R u45 (R u29 Z3121 29) 45),Z512,Z512⟩,⟨(R (R Z1412 u89 89) u95 95),Z3884,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z4968 u12 12) u76 76) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6823 u24 24) u88 88),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z894,Z3455,Z894,Z894⟩,⟨(R u29 Z1557 29),(R (R (R Z4104 u12 12) u76 76) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2164,(R (R (R Z4991 u12 12) u76 76) u96 96),Z2164,Z2164⟩,⟨(R u49 Z2531 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2796,(R (R Z7636 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),Z3618,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u39 Z1770 39),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2254,(R (R (R Z5024 u12 12) u76 76) u112 112),Z2254,Z2254⟩⟩,⟨⟨(R u72 Z277 72),Z3023,(R Z7733 u40 40),(R u72 Z277 72)⟩,⟨Z1322,Z3829,Z1322,Z1322⟩,⟨Z1838,(R (R Z4951 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u45 Z2330 45),(R (R Z5055 u12 12) u76 76),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u79 Z556 79),(R u128 Z3242 128),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1420,(R (R (R Z4062 u12 12) u76 76) u86 86),Z1420,Z1420⟩,⟨(R u39 Z1996 39),(R (R Z4975 u12 12) u76 76),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6841,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z936,Z3493,Z936,Z936⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R Z4112 u12 12) u76 76),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z4999 u12 12) u76 76),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u49 Z2590 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z7644 u24 24) u40 40) u88 88),(R u65 Z67 65)⟩,⟨Z1114,Z3644,Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R (R (R Z4914 u12 12) u76 76) u78 78),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2282,(R (R Z5036 u12 12) u76 76),Z2282,Z2282⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3044,(R Z7738 u122 122),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1369,Z3861,Z1369,Z1369⟩,⟨Z1865,(R (R (R (R Z4955 u12 12) u76 76) u86 86) u96 96),Z1865,Z1865⟩,⟨(R u45 Z2338 45),Z6003,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R u128 (R u126 Z3301 126) 128),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1431,(R (R (R Z4078 u12 12) u76 76) u96 96),Z1431,Z1431⟩,⟨(R u72 Z2072 72),(R (R (R (R Z4980 u12 12) u76 76) u90 90) u96 96),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u113 Z2510 113),Z6850,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z991,Z3531,Z991,Z991⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4652,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2235,(R (R (R Z5005 u12 12) u76 76) u96 96),Z2235,Z2235⟩,⟨(R u113 Z2615 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2895 49),(R (R (R Z7660 u24 24) u40 40) u88 88),(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),Z3735,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1821,(R (R (R Z4918 u12 12) u76 76) u78 78),Z1821,Z1821⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z5041 u12 12) u76 76),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3077 u64 64),(R Z7769 u40 40),(R u65 Z441 65)⟩,⟨Z1383,Z3868,Z1383,Z1383⟩,⟨(R Z1948 u40 40),(R (R (R Z4963 u12 12) u76 76) u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u45 Z2385 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3339,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1474 29),(R (R Z4088 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2144,(R (R (R (R Z4986 u12 12) u76 76) u90 90) u112 112),Z2144,Z2144⟩,⟨(R u113 Z2515 113),Z6865,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z998,Z3566,Z998,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4676 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2242,(R (R (R Z5009 u12 12) u76 76) u96 96),Z2242,Z2242⟩,⟨Z2647,(R (R (R Z7570 u24 24) u40 40) u88 88),Z2647,Z2647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2750,(R (R Z7633 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1025,Z3614,Z1025,Z1025⟩,⟨Z1756,(R (R (R Z4905 u12 12) u76 76) u78 78),Z1756,Z1756⟩,⟨Z2248,(R (R Z5018 u12 12) u76 76),Z2248,Z2248⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3006,(R (R Z7671 u24 24) u88 88),(R (R Z244 u77 77) u85 85)⟩,⟨(R u29 Z1255 29),Z3763,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1832,(R (R Z4943 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u109 Z2319 109),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3234 u64 64),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,Z3885,Z1413,Z1413⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z4970 u12 12) u76 76),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6830,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z907,Z3456,Z907,Z907⟩,⟨(R u29 Z1566 29),(R (R Z4106 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z4993 u12 12) u76 76),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u49 Z2532 49),(R (R Z7332 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u39 Z2797 39),(R (R Z7637 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),Z3619,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1789,(R (R (R (R Z4910 u12 12) u76 76) u78 78) u96 96),Z1789,Z1789⟩,⟨Z2259,(R (R Z5025 u12 12) u76 76),Z2259,Z2259⟩⟩,⟨⟨(R u72 Z286 72),Z3031,Z7734,(R u72 Z286 72)⟩,⟨(R Z1328 u30 30),Z3830,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z1854,(R (R (R Z4952 u12 12) u76 76) u86 86),Z1854,Z1854⟩,⟨(R u45 Z2331 45),Z5531,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3263 u95 95) u125 125),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1424,(R (R Z4066 u12 12) u76 76),Z1424,Z1424⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z4976 u12 12) u76 76),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6842,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z960,Z3498,Z960,Z960⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z4118 u12 12) u76 76),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5001 u12 12) u76 76),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u49 Z2591 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7645 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z3675,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R Z1817 u103 103),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R (R Z5037 u12 12) u76 76) u112 112),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3046,Z7739,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1370,Z3863,Z1370,Z1370⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z4960 u12 12) u76 76) u86 86),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2382,(R (R Z6451 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1448,(R (R (R Z4080 u12 12) u76 76) u96 96),Z1448,Z1448⟩,⟨(R u72 Z2075 72),(R (R (R Z4981 u12 12) u76 76) u90 90),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u113 Z2512 113),(R Z6853 u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z992,Z3536,Z992,Z992⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4656 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2236,(R (R (R Z5006 u12 12) u76 76) u96 96),Z2236,Z2236⟩,⟨(R u113 Z2617 113),Z7522,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2962,(R (R (R Z7661 u24 24) u40 40) u88 88),(R u65 Z129 65)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z3758,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨Z1822,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1822,Z1822⟩,⟨(R u45 Z2297 45),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z459,(R u128 Z3083 128),Z7776,Z459⟩,⟨(R (R Z1407 u89 89) u95 95),Z3875,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨Z1951,(R (R (R Z4965 u12 12) u76 76) u86 86),Z1951,Z1951⟩,⟨(R u45 Z2394 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3451,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u29 Z1483 29) u30 30),(R (R Z4096 u12 12) u76 76),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨Z2150,(R (R (R Z4987 u12 12) u76 76) u90 90),Z2150,Z2150⟩,⟨(R u113 Z2516 113),(R Z6866 u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z999,Z3575,Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4680,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2243,(R (R (R Z5011 u12 12) u76 76) u96 96),Z2243,Z2243⟩,⟨Z2671,(R (R Z7571 u24 24) u88 88),Z2671,Z2671⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9991 ok9991)
