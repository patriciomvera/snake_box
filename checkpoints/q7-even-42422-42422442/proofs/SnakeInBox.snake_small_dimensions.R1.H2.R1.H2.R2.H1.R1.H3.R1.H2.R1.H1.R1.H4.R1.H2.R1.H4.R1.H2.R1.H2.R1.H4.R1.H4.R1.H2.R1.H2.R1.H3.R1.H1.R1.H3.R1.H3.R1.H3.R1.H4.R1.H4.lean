import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s20750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100060793167926) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 918833285130879028) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 1098979474215436310) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566579)) (node (node (lf 109962438189190) (lf 1008923970718318659) (lf 109962438189190) (lf 109962438189190)) (node (lf 12416622741) (lf 1135030259721961536) (lf 12416622741) (lf 12416622741)) (node (lf 123159866671304) (lf 7969885249331675054128) (lf 123159866671304) (lf 123159866671304)) (lf 3490073)) (node (node (lf 117108525670533) (lf 9297969747952281223198) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681079912863791333380) (lf 7305649318299359805448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876163) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 7527091331768779194412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 6051198666989325418510) (lf 5302231115) (lf 5302231115)) (lf 1080992019110232232) (lf 774708756708950046))) (node (node (node (lf 7158066364012550996100) (lf 123158389325888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 954862082686828596) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002017000365523092) (lf 8560081973902582349860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986667575)) (node (node (lf 112710479093899) (lf 8855193845887406506012) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 963882476215320652) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 1108004267937939544) (lf 6510321749) (lf 6510321749)) (lf 3326245)) (node (node (lf 118209782145171) (lf 1134993975838097438) (lf 118209782145171) (lf 118209782145171)) (node (lf 47834057990151) (lf 7969876220142187741192) (lf 47834057990151) (lf 47834057990151)) (lf 7315693637) (lf 3309929)) (node (node (lf 100616656707719) (lf 9298059827641410191404) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306960629901) (lf 9076536752677232869390) (lf 130306960629901) (lf 130306960629901)) (lf 68726792233005) (lf 1080950779504255006))) (node (node (node (lf 11074183301) (lf 112161125417036) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 900819986267308086) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 8707745998485074772004) (lf 135804250415303) (lf 135804250415303)) (lf 206716105719896)) (node (node (lf 43433863667727) (lf 954848888547180572) (lf 43433863667727) (lf 43433863667727)) (node (lf 417835) (lf 1080987063388209230) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 8707908156658962727000) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 153937533648916) (lf 810740296198815784) (lf 153937533648916) (lf 153937533648916)) (node (lf 5973286983) (lf 6124985642184786214924) (lf 5973286983) (lf 5973286983)) (lf 7047274567) (lf 3219847)) (node (node (lf 57727649128457) (lf 9298239971626505338924) (lf 57727649128457) (lf 57727649128457)) (node (lf 647245) (lf 828752501322055700) (lf 647245) (lf 647245)) (lf 13503521126143666995246) (lf 954857684640227372))) (node (node (node (lf 13355786375) (lf 117653516173379) (lf 13355786375) (lf 13355786375)) (node (lf 132503030849705) (lf 1080973869248479296) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973401673) (lf 828759099599880230) (lf 5973401673) (lf 5973401673)) (lf 3162371)) (node (node (lf 1543675923) (lf 8855392004271011168284) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028272) (lf 6493884492663606050824) (lf 175926223028272) (lf 175926223028272)) (lf 6510338137) (lf 3211591)) (node (node (lf 10551960982613777399830) (lf 8265105207707556298792) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119310502125765) (lf 9076536751577721241612) (lf 119310502125765) (lf 119310502125765)) (lf 15503777959) (lf 89620667170844)) (node (node (lf 6789194545579406164104) (lf 918829986730311726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839151123) (lf 9002983966861419020308) (lf 5839151123) (lf 5839151123)) (lf 7584161841) (lf 98966985769012)))) (node (node (node (node (lf 1204357) (lf 109962102112320) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786243596) (lf 1080962874132135988) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 828753601907441700) (lf 119311307530389) (lf 119311307530389)) (lf 68727329169461)) (node (node (lf 13624254603) (lf 1080987063388209219) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296204436) (lf 954873077803106376) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1007709) (lf 9003074054247129382960) (lf 1007709) (lf 1007709)) (lf 3440925)) (node (node (lf 954848892909928580) (lf 86866653610014) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840344261) (lf 7231916385199915925512) (lf 125907840344261) (lf 125907840344261)) (lf 1892547) (lf 3375457)) (node (node (lf 8412526040113757855906) (lf 900814488306450476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1053954476615417994) (lf 828744804337893390) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15906726091) (lf 89620801388574))) (node (node (node (lf 1409392645) (lf 138546787147840) (lf 1409392645) (lf 1409392645)) (node (lf 91276186993368266130636814) (lf 1135006070466002996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48934106488855) (lf 9076590807967389319204) (lf 48934106488855) (lf 48934106488855)) (lf 135805995245751)) (node (node (lf 112711552835717) (lf 8264925057125391384604) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107986675685179542) (lf 8265096220299510841420) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820749) (lf 1108013064030961768) (lf 6241820749) (lf 6241820749)) (lf 3391789)) (node (node (lf 118209782145159) (lf 8855401012569777553438) (lf 118209782145159) (lf 118209782145159)) (node (lf 127008023060679) (lf 7969885227341442498568) (lf 127008023060679) (lf 127008023060679)) (lf 15906709733) (lf 3285391)) (node (node (lf 8486322021408760414342) (lf 9298077842039919706156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970472097464460) (lf 9002803819577788989454) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507057823949) (lf 92369916002344))) (node (node (node (lf 1105927) (lf 963882481382768716) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 918834384776822838) (lf 4362477615) (lf 4362477615)) (node (lf 135804116066455) (lf 8560181053094384680996) (lf 135804116066455) (lf 135804116066455)) (lf 1711436586065756268)) (node (node (lf 86871016292486) (lf 7822320292945868685340) (lf 86871016292486) (lf 86871016292486)) (node (lf 2072757) (lf 9298167936022699835476) (lf 2072757) (lf 2072757)) (lf 6510338127) (lf 3375425)) (node (node (lf 253979) (lf 8264961092519480180776) (lf 253979) (lf 253979)) (node (lf 48933166964745) (lf 828744804203675660) (lf 48933166964745) (lf 48933166964745)) (lf 7986798663) (lf 3441021)) (node (node (lf 101716168335497) (lf 8855247898978539700270) (lf 101716168335497) (lf 101716168335497)) (node (lf 794703) (lf 8560027921910960783380) (lf 794703) (lf 794703)) (lf 16175194343) (lf 1008900880973979692))) (node (node (node (lf 11208417415) (lf 123158389325902) (lf 11208417415) (lf 11208417415)) (node (lf 131953275027624) (lf 1080976068271767616) (lf 131953275027624) (lf 131953275027624)) (node (lf 5973385289) (lf 972878685722574886) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 14161207443) (lf 9298239962830412316700) (lf 14161207443) (lf 14161207443)) (node (lf 21475369008) (lf 6493893499862860808200) (lf 21475369008) (lf 21475369008)) (lf 1843423) (lf 3293515)) (node (node (lf 122056462221454) (lf 783720897457799212) (lf 122056462221454) (lf 122056462221454)) (node (lf 128106595147913) (lf 8707655913298387664908) (lf 128106595147913) (lf 128106595147913)) (lf 7584161865) (lf 89620667285532)) (node (node (lf 8560118009301034123400) (lf 1008901980485697582) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16309215443) (lf 6493992586751244533782) (lf 16309215443) (lf 16309215443)) (lf 132507192074417) (lf 98966985883700)))) (node (node (node (node (lf 1204359) (lf 5235040320) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 7822320306140008218676) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704738771141) (lf 8560036937906308562980) (lf 134704738771141) (lf 134704738771141)) (lf 1135041812513980628)) (node (node (lf 1946263563) (lf 1135030264486920288) (lf 1946263563) (lf 1946263563)) (node (lf 65424633159703) (lf 1135017065582280776) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 1062957276547874884) (lf 1827037) (lf 1827037)) (lf 3408159)) (node (node (lf 1237015) (lf 8855337962174994251806) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 882806691161735176) (lf 125908377247941) (lf 125908377247941)) (lf 1990851) (lf 3514795)) (node (node (lf 1368103) (lf 1008900880973955116) (lf 1368103) (lf 1368103)) (node (lf 7315628109) (lf 828752500919402510) (lf 7315628109) (lf 7315628109)) (lf 68727060930667) (lf 89620801503262))) (node (node (node (lf 4630814725) (lf 109964249645128) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221927) (lf 8855401024664405458996) (lf 131403519221927) (lf 131403519221927)) (node (lf 103366625961301253300994070) (lf 1044936279626416164) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 135805189939383)) (node (node (lf 918828891447050372) (lf 8855247889082935050268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416630964) (lf 9298239989218691383372) (lf 12416630964) (lf 12416630964)) (node (lf 6241755165) (lf 7969885260326791331908) (lf 6241755165) (lf 6241755165)) (lf 3391797)) (node (node (lf 963870385950048390) (lf 774711499179786280) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035937878814244998) (lf 8560262102494514708488) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443613413) (lf 3277175)) (node (node (lf 22542605918217) (lf 1080958476085739564) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 1044936278150021134) (lf 7449731143) (lf 7449731143)) (lf 139104127393965) (lf 783720904101576748))) (node (node (node (lf 2617368583) (lf 1008918473160097859) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446957) (lf 1135007169977630774) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 9076689887159191650340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980549869)) (node (node (lf 1006739465) (lf 8265060165114212745244) (lf 1006739465) (lf 1006739465)) (node (lf 138550546104476) (lf 9298239994716249522262) (lf 138550546104476) (lf 138550546104476)) (lf 6375989279) (lf 3506497)) (node (node (lf 1279072873654468628) (lf 1008898681950699560) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4899512329) (lf 828752500785184780) (lf 4899512329) (lf 4899512329)) (lf 16577798375) (lf 3383707)) (node (node (lf 97318121808009) (lf 95662746632238) (lf 97318121808009) (lf 97318121808009)) (node (lf 794701) (lf 9002758786880050085908) (lf 794701) (lf 794701)) (lf 16040911023) (lf 810743601377476654))) (node (node (node (lf 73735) (lf 138546787237955) (lf 73735) (lf 73735)) (node (lf 7717953587) (lf 123151745400896) (lf 7717953587) (lf 7717953587)) (node (lf 729161) (lf 891813893100847152) (lf 729161) (lf 729161)) (lf 3482023)) (node (node (lf 3556941843) (lf 783713200876404766) (lf 3556941843) (lf 3556941843)) (node (lf 680003) (lf 828743704423596040) (lf 680003) (lf 680003)) (lf 876645) (lf 3211601)) (node (node (lf 1835164) (lf 8855220876281263800364) (lf 1835164) (lf 1835164)) (node (lf 128107668906121) (lf 891813890684928012) (lf 128107668906121) (lf 128107668906121)) (lf 132506789404873) (lf 963859940924637212)) (node (node (lf 3154468875) (lf 8265105211006091182126) (lf 3154468875) (lf 3154468875)) (node (lf 46734814781461) (lf 8560027923010472411158) (lf 46734814781461) (lf 46734814781461)) (lf 16175177905) (lf 963869282075697204)))) (node (node (node (node (lf 1335435) (lf 117658683621440) (lf 1335435) (lf 1335435)) (node (lf 15906218125) (lf 918833285265195060) (lf 15906218125) (lf 15906218125)) (node (lf 9003002018649834406084) (lf 828759099465662500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041811574325428)) (node (node (lf 5167620109) (lf 7895918118056491204636) (lf 5167620109) (lf 5167620109)) (node (lf 11437512784544503480342) (lf 8855401035659521736776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 1044953873154637912) (lf 1827019) (lf 1827019)) (lf 3178789)) (node (node (lf 5838921751) (lf 9298077834343338311710) (lf 5838921751) (lf 5838921751)) (node (lf 8412670172895966150788) (lf 1062950676256882696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315726437) (lf 3342691)) (node (node (lf 88859811120682653817520134) (lf 900814488709169196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 8560027918612425900046) (lf 130305886871693) (lf 130305886871693)) (lf 68727060930637) (lf 1008895937332641822))) (node (node (node (lf 13221568645) (lf 1008916280780783688) (lf 13221568645) (lf 13221568645)) (node (lf 130853696299174) (lf 900819985864589366) (lf 130853696299174) (lf 130853696299174)) (node (lf 119311441748167) (lf 1107986674409717796) (lf 119311441748167) (lf 119311441748167)) (lf 7986815065)) (node (node (lf 3154239499) (lf 8855256896282189807644) (lf 3154239499) (lf 3154239499)) (node (lf 516147) (lf 1135023662652096590) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 8707836088069808390212) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 5972877321) (lf 783718698434543656) (lf 5972877321) (lf 5972877321)) (node (lf 4899528773) (lf 6051171644292049518604) (lf 4899528773) (lf 4899528773)) (lf 16443547813) (lf 3473785)) (node (node (lf 57727112241161) (lf 8265105209906579554348) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 6051207677487115059220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9298226494919463764140) (lf 900814494413422636))) (node (node (node (lf 4765048839) (lf 1135019269370642508) (lf 4765048839) (lf 4765048839)) (node (lf 7583703081) (lf 9298239977124063477814) (lf 7583703081) (lf 7583703081)) (node (lf 5973401685) (lf 8707908128071660404772) (lf 5973401685) (lf 5973401685)) (lf 2072801)) (node (node (lf 106505) (lf 963856087936253980) (lf 106505) (lf 106505)) (node (lf 4228309039) (lf 738668412469018638) (lf 4228309039) (lf 4228309039)) (lf 1827031) (lf 3195205)) (node (node (lf 1286285) (lf 8265060171711282511912) (lf 1286285) (lf 1286285)) (node (lf 7047159881) (lf 8560027917512914272268) (lf 7047159881) (lf 7047159881)) (lf 16040911047) (lf 774708756574732316)) (node (node (lf 101716705222793) (lf 900815588220796974) (lf 101716705222793) (lf 101716705222793)) (node (lf 925793) (lf 972878684514615316) (lf 925793) (lf 925793)) (lf 7584211049) (lf 1008901980485435427))) (node (node (node (lf 110512261111941) (lf 1008922877850550356) (lf 110512261111941) (lf 110512261111941)) (node (lf 1387137825643986964) (lf 1080980466318344256) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622493385) (lf 1098979475960266800) (lf 123709622493385) (lf 123709622493385)) (lf 3391763)) (node (node (lf 5704687637) (lf 7379508364282998194206) (lf 5704687637) (lf 5704687637)) (node (lf 1728707) (lf 828744803935240200) (lf 1728707) (lf 1728707)) (lf 106994141370981130044981282) (lf 3539285)) (node (node (lf 1368227) (lf 8264952087519248678956) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 1071957875780075532) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789159081) (lf 1080953531236483100)) (node (node (lf 59926403964965) (lf 819754093462863924) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995510293) (lf 828759098526138390) (lf 51132995510293) (lf 51132995510293)) (lf 16443662547) (lf 1080962877555081268))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008906378532118582) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068262641749675245580) (lf 98961281515572) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974708232082422267924) (lf 8781623039076013375510) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8389566549)) (node (node (lf 109962438189188) (lf 1008923977362178134) (lf 109962438189188) (lf 109962438189188)) (node (lf 16443187381) (lf 1135039055815114816) (lf 16443187381) (lf 16443187381)) (node (lf 778333) (lf 8707836077074692112432) (lf 778333) (lf 778333)) (lf 3522841)) (node (node (lf 117110136348821) (lf 819741998834958366) (lf 117110136348821) (lf 117110136348821)) (node (lf 97926681115941660810297348) (lf 6494001586253917896712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876131) (lf 3391835)) (node (node (lf 95119098552453) (lf 8264961094718503436332) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291179273090748661770) (lf 828743704826249230) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1080992018976014504) (lf 783715955963707422))) (node (node (node (lf 1089541) (lf 131952334995520) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 963869282075787316) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834291348) (lf 8707655926492527198244) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 13798700558169410289718)) (node (node (lf 112711552835723) (lf 774704903049543708) (lf 112711552835723) (lf 112711552835723)) (node (lf 101167352037526) (lf 1008918473160114252) (lf 101167352037526) (lf 101167352037526)) (node (lf 6510321741) (lf 1062977067757174888) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 100615985488007) (lf 8265096195010743402526) (lf 100615985488007) (lf 100615985488007)) (node (lf 98531217821735768226848834) (lf 8560172030501967134728) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7315693605) (lf 3244397)) (node (node (lf 100617059360903) (lf 918828887218683948) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097464516) (lf 828753600431046670) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 110016382146554406048989228) (lf 1134993975837745182))) (node (node (node (lf 13221666949) (lf 112155421147203) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 8265042165009354391606) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441649815) (lf 9002893903664964468772) (lf 119311441649815) (lf 119311441649815)) (lf 206715971502168)) (node (node (lf 96217938911371) (lf 1080949679992602652) (lf 96217938911371) (lf 96217938911371)) (node (lf 11585104751532353863706) (lf 1135030259721961550) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16980353181) (lf 9003074076237361938520) (lf 16980353181) (lf 16980353181)) (lf 3391803)) (node (node (lf 153937533648904) (lf 7822230227550390878248) (lf 153937533648904) (lf 153937533648904)) (node (lf 7047028807) (lf 6493920523659648335884) (lf 7047028807) (lf 7047028807)) (lf 7047274535) (lf 3375485)) (node (node (lf 101716705222823) (lf 7379508373079091216430) (lf 101716705222823) (lf 101716705222823)) (node (lf 6510207049) (lf 7231862348601457147924) (lf 6510207049) (lf 6510207049)) (lf 110620845065368920025317422) (lf 963864889196724268))) (node (node (node (lf 10134610055) (lf 117660831105102) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833321) (lf 1135017065582231616) (lf 132503030833321) (lf 132503030833321)) (node (lf 729175) (lf 7969786164642314584102) (lf 729175) (lf 729175)) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 8265105201110486532124) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 21475369022) (lf 828739306377019400) (lf 21475369022) (lf 21475369022)) (lf 1585320401457348696) (lf 3227975)) (node (node (lf 10551960982613777399822) (lf 9298167911833444024360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 110514274869385) (lf 828753600296828940) (lf 110514274869385) (lf 110514274869385)) (lf 1908841) (lf 85766403784732)) (node (node (lf 8560118009301034123428) (lf 8265060175009817395246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430150867) (lf 9003074038853966594068) (lf 14430150867) (lf 14430150867)) (lf 132507192107241) (lf 98960543318068)))) (node (node (node (node (lf 1335429) (lf 112161125400640) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 1135006070465888308) (lf 11879686309) (lf 11879686309)) (node (lf 134704470319301) (lf 7231871364596804927524) (lf 134704470319301) (lf 134704470319301)) (lf 134706483601589)) (node (node (lf 13624270987) (lf 1080987068958376032) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 963880277192065096) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 9003083061446384140336) (lf 761883) (lf 761883)) (lf 3490077)) (node (node (lf 954862087519248530) (lf 1080950779504230430) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 112713432342661) (lf 7305703361494888349704) (lf 112713432342661) (lf 112713432342661)) (lf 1892515) (lf 3408225)) (node (node (lf 8412490009117514285188) (lf 918828887084367916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 7969669057857863204878) (lf 1679437) (lf 1679437)) (lf 16040943819) (lf 86865915412510))) (node (node (node (lf 4630618117) (lf 918844288233209928) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 8265096207105371308084) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65427317907479) (lf 882806693040783396) (lf 65427317907479) (lf 65427317907479)) (lf 16577781975)) (node (node (lf 112711552966797) (lf 7379508363183486566428) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252212498582) (lf 8265105227498765598796) (lf 135252212498582) (lf 135252212498582)) (node (lf 8389369941) (lf 1071986466035187820) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 819742003734659206) (lf 9298167906335885885470) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 118210990497927) (lf 8560181037701221892104) (lf 118210990497927) (lf 118210990497927)) (lf 16443580645) (lf 3342703)) (node (node (lf 8486322024707295297670) (lf 954857684640317484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 882806691564388366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091597) (lf 92369916117032))) (node (node (node (lf 2617319431) (lf 963882476215304259) (lf 2617319431) (lf 2617319431)) (node (lf 7583703087) (lf 8265060179407863906358) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571270) (lf 8707755005684329529380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711436586065756252)) (node (node (lf 95667109314694) (lf 8265042150715703230492) (lf 95667109314694) (lf 95667109314694)) (node (lf 1417373) (lf 9298239993616737894484) (lf 1417373) (lf 1417373)) (lf 6510338079) (lf 3408193)) (node (node (lf 221203) (lf 918826688061112360) (lf 221203) (lf 221203)) (node (lf 57729259986953) (lf 7969669056758351577100) (lf 57729259986953) (lf 57729259986953)) (lf 7986798631) (lf 3473789)) (node (node (lf 128105521160359) (lf 9297969756748374245422) (lf 128105521160359) (lf 128105521160359)) (node (lf 925775) (lf 8781388850795878055956) (lf 925775) (lf 925775)) (lf 132507192058031) (lf 1008913530458210348))) (node (node (node (lf 13355901063) (lf 131948912164931) (lf 13355901063) (lf 13355901063)) (node (lf 131953275011240) (lf 1135019264605519936) (lf 131953275011240) (lf 131953275011240)) (node (lf 729173) (lf 1044936279760633894) (lf 729173) (lf 729173)) (lf 3350935)) (node (node (lf 115458788458643) (lf 7379472335485979164702) (lf 115458788458643) (lf 115458788458643)) (node (lf 565315) (lf 828740405888663560) (lf 565315) (lf 565315)) (lf 15101305049) (lf 3359055)) (node (node (lf 15100797085) (lf 7379481350381815316524) (lf 15100797085) (lf 15100797085)) (node (lf 128107668906181) (lf 9002803818478277361676) (lf 128107668906181) (lf 128107668906181)) (lf 7584161833) (lf 85767142006812)) (node (node (lf 8560118009301034107016) (lf 1080959575597367342) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14430134419) (lf 828752501456273430) (lf 14430134419) (lf 14430134419)) (lf 16175194289) (lf 954862087988478004)))) (node (node (node (node (lf 1335431) (lf 13086867520) (lf 1335431) (lf 1335431)) (node (lf 11611185293) (lf 8265042163909842763828) (lf 11611185293) (lf 11611185293)) (node (lf 119311307415701) (lf 8781397866791225835556) (lf 119311307415701) (lf 119311307415701)) (lf 1135041812513980596)) (node (node (lf 3020005387) (lf 1135039058432458864) (lf 3020005387) (lf 3020005387)) (node (lf 11437512784544503578662) (lf 8265096218100487585864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810643) (lf 972886383511928902) (lf 1810643) (lf 1810643)) (lf 3440927)) (node (node (lf 5838659603) (lf 9298059819944828796958) (lf 5838659603) (lf 5838659603)) (node (lf 117111747289221) (lf 891813890416492552) (lf 117111747289221) (lf 117111747289221)) (lf 1990819) (lf 3539297)) (node (node (lf 88858040197222780681601030) (lf 1080958476085624876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315496973) (lf 7231862345302922264590) (lf 7315496973) (lf 7315496973)) (lf 62129722712109) (lf 86866653634590))) (node (node (node (lf 9463472261) (lf 954873085252239432) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221903) (lf 8855446060660679245876) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151126) (lf 1062950678135930916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1112522164304265398)) (node (node (lf 918828892453707914) (lf 9297969746852769595420) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717040857256) (lf 963886874261880910) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369885) (lf 8560181070686570725444) (lf 8389369885) (lf 8389369885)) (lf 3424565)) (node (node (lf 963870386419851398) (lf 7527046293573482151976) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8486466154191170060422) (lf 8707836055084459556872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676933) (lf 3408249)) (node (node (lf 57727112241189) (lf 1135001672419491884) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302181903) (lf 1098979473678565390) (lf 5302181903) (lf 5302181903)) (lf 9298240007368016167116) (lf 810742501865848876))) (node (node (node (lf 4764852231) (lf 1008918479804039244) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 8265096208204882935862) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061472918) (lf 8560262117887677497380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023663)) (node (node (lf 122893) (lf 8855355975473992138780) (lf 122893) (lf 122893)) (node (lf 4362592311) (lf 9298240000213807661152) (lf 4362592311) (lf 4362592311)) (lf 15101321431) (lf 3522881)) (node (node (lf 1279072873654468620) (lf 1080956277062369320) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57730333745221) (lf 7231862344203410636812) (lf 57730333745221) (lf 57730333745221)) (lf 15638257863) (lf 734173611149213724)) (node (node (lf 101716168319113) (lf 954858784151830574) (lf 101716168319113) (lf 101716168319113)) (node (lf 925773) (lf 828759098391920660) (lf 925773) (lf 925773)) (lf 1080995317913796782) (lf 95668450885678))) (node (node (node (lf 335881) (lf 138551552344142) (lf 335881) (lf 335881)) (node (lf 1482805) (lf 131948912164928) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 972878686393663536) (lf 123709622509781) (lf 123709622509781)) (lf 3514795)) (node (node (lf 3557007381) (lf 7379481342685233922078) (lf 3557007381) (lf 3557007381)) (node (lf 1614019) (lf 7231790284410349322248) (lf 1614019) (lf 1614019)) (lf 827459) (lf 3244369)) (node (node (lf 303139) (lf 6715425585324827770924) (lf 303139) (lf 303139)) (node (lf 1044953874296258756) (lf 972878683977744396) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132506789404841) (lf 1008895937198424092)) (node (node (lf 7181033515) (lf 9298167915131978907694) (lf 7181033515) (lf 7181033515)) (node (lf 64327403610181) (lf 8707601875600417259542) (lf 64327403610181) (lf 64327403610181)) (lf 16175145137) (lf 1008905283517022260)))) (node (node (node (node (lf 1597579) (lf 117653516083264) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 8265060178308352278580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8117540287063797563540) (lf 7231916400593078714404) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)) (node (node (lf 5167751181) (lf 8855148809891132719132) (lf 5167751181) (lf 5167751181)) (node (lf 101717107859607) (lf 9298167929425630068808) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1062968271664152664) (lf 1728715) (lf 1728715)) (lf 3195173)) (node (node (lf 47832447049751) (lf 954849988058923038) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 1098979473275912200) (lf 1630279) (lf 1630279)) (lf 7852597349) (lf 3178857)) (node (node (lf 88859811120685952352403462) (lf 7822320301741961707564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306960629957) (lf 8707601871202370748430) (lf 130306960629957) (lf 130306960629957)) (lf 68727060930605) (lf 1008893184392585246))) (node (node (node (lf 10000375941) (lf 1080973869248479299) (lf 10000375941) (lf 10000375941)) (node (lf 130853696299150) (lf 100060793143350) (lf 130853696299150) (lf 130853696299150)) (node (lf 119311441748119) (lf 7305793448880598712356) (lf 119311441748119) (lf 119311441748119)) (lf 7852597337)) (node (node (lf 3154370575) (lf 900805692213428252) (lf 3154370575) (lf 3154370575)) (node (lf 516139) (lf 1008923970718318670) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 8560262136579375169606) (lf 14832804045) (lf 14832804045)) (lf 3408183)) (node (node (lf 5972860937) (lf 7822203205952626606120) (lf 5972860937) (lf 5972860937)) (node (lf 48933166964805) (lf 6493893502061884063756) (lf 48933166964805) (lf 48933166964805)) (lf 15369543845) (lf 3506553)) (node (node (lf 26940786647049) (lf 8855401020266358947884) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231113) (lf 828744804740546580) (lf 5302231113) (lf 5302231113)) (lf 9298240007367613317292) (lf 918828892922937388))) (node (node (node (lf 9597689991) (lf 116559171977294) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 918844280247222336) (lf 7583834161) (lf 7583834161)) (node (lf 5973401685) (lf 8781695104366632828964) (lf 5973401685) (lf 5973401685)) (lf 1974497)) (node (node (lf 401421) (lf 1080949679992717340) (lf 401421) (lf 401421)) (node (lf 4228309023) (lf 1098975073886666779) (lf 4228309023) (lf 4228309023)) (lf 14967038111) (lf 3293509)) (node (node (lf 1302559) (lf 1008898681950814248) (lf 1302559) (lf 1302559)) (node (lf 5973286921) (lf 8707601870102859120652) (lf 5973286921) (lf 5973286921)) (lf 16040911015) (lf 783715955829489692)) (node (node (lf 128105521225897) (lf 8265042160611307880494) (lf 128105521225897) (lf 128105521225897)) (node (lf 12396716473472877428808) (lf 1098979474081218580) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 62129856913457) (lf 1008901984982138926))) (node (node (node (lf 92368171745412) (lf 1080980469741125716) (lf 92368171745412) (lf 92368171745412)) (node (lf 1387172460461703204) (lf 1135023662652096576) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123159866687700) (lf 1107986675215024176) (lf 123159866687700) (lf 123159866687700)) (lf 3375385)) (node (node (lf 46732801187861) (lf 7822230222052832739358) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (lf 1892581) (lf 3359063)) (node (node (lf 1351717) (lf 8855247897879028072492) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258696) (lf 1098979473544347660) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080992019110461640) (lf 1080949679992627228)) (node (node (lf 26941055082509) (lf 8264961099116549947444) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 7969786155846221561878) (lf 64327135043605) (lf 64327135043605)) (lf 16577880275) (lf 1135006073083625524))))) (node (node (node (node (node (lf 1106053) (lf 1080963977066709046) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 954862082686713908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400518164) (lf 9076770944255903072278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8389566517)) (node (node (lf 1006739467) (lf 1080981569252753494) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 918844280381472840) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 9002983982254581809200) (lf 761939) (lf 761939)) (lf 3375389)) (node (node (lf 117110136283269) (lf 8855256897381701435422) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681115943859833552900) (lf 828753600028393480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925351) (lf 3440987)) (node (node (lf 125905692598437) (lf 8855256905078282829868) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772262603) (lf 7969660050658608447502) (lf 15772262603) (lf 15772262603)) (lf 7449976939) (lf 810737553727979550))) (node (node (node (lf 2483101701) (lf 131948912074816) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585063) (lf 1008905279020580916) (lf 61027123585063) (lf 61027123585063)) (node (lf 1761367) (lf 8781442902787499622436) (lf 1761367) (lf 1761367)) (lf 16577880279)) (node (node (lf 95118293049477) (lf 8264916049926136627228) (lf 95118293049477) (lf 95118293049477)) (node (lf 135252279746726) (lf 1080976068271784012) (lf 135252279746726) (lf 135252279746726)) (node (lf 8389402717) (lf 1071984267011932264) (lf 8389402717) (lf 8389402717)) (lf 3309863)) (node (node (lf 118208171532423) (lf 8855392005370522796062) (lf 118208171532423) (lf 118208171532423)) (node (lf 98531217785703672605851654) (lf 8707745983091911983112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852564549) (lf 3162479)) (node (node (lf 127005875364007) (lf 8265060173910305767468) (lf 127005875364007) (lf 127005875364007)) (node (lf 990904631520952460) (lf 828759097989267470) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507057873101) (lf 1134996726899245086))) (node (node (node (lf 13221798021) (lf 112163272900684) (lf 13221798021) (lf 13221798021)) (node (lf 3288719405) (lf 8855337975369133785142) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415255) (lf 9076680879959936892964) (lf 135804250415255) (lf 135804250415255)) (lf 1024123)) (node (node (lf 96217938911367) (lf 1134992876326354972) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482925) (lf 1135039055815114830) (lf 1482925) (lf 1482925)) (node (lf 1826911) (lf 9003083083436616695896) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 153937533632520) (lf 8264952085320225423400) (lf 153937533632520) (lf 153937533632520)) (node (lf 4899528713) (lf 828743704692031500) (lf 4899528713) (lf 4899528713)) (lf 7449927751) (lf 3391869)) (node (node (lf 97318121824393) (lf 810743595673223214) (lf 97318121824393) (lf 97318121824393)) (node (lf 647241) (lf 7305649324896429572116) (lf 647241) (lf 647241)) (lf 13503521126143398363182) (lf 1008900880973791267))) (node (node (node (lf 11208351879) (lf 123156241842254) (lf 11208351879) (lf 11208351879)) (node (lf 97318457409704) (lf 112155421147200) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510288981) (lf 8560081975002093977638) (lf 6510288981) (lf 6510288981)) (lf 3195139)) (node (node (lf 10134659219) (lf 8855401011470265925660) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028272) (lf 7231754255613330292744) (lf 175926223028272) (lf 175926223028272)) (lf 15101321433) (lf 3293511)) (node (node (lf 10671546511) (lf 9298239969427482083368) (lf 10671546511) (lf 10671546511)) (node (lf 128107668906183) (lf 828759097855049740) (lf 128107668906183) (lf 128107668906183)) (lf 7584161895) (lf 900809546141335580)) (node (node (lf 8560081976655523119240) (lf 954858784151945262) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16309199059) (lf 9076897043945958047764) (lf 16309199059) (lf 16309199059)) (lf 16175194349) (lf 900818886352863267)))) (node (node (node (node (lf 1597573) (lf 112155286855744) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 7527172400960118521908) (lf 130304007577765) (lf 130304007577765)) (node (lf 134704470319253) (lf 7305658340891777351716) (lf 134704470319253) (lf 134704470319253)) (lf 139104664330421)) (node (node (lf 111060205011083) (lf 1135030262339436640) (lf 111060205011083) (lf 111060205011083)) (node (lf 30239992635415) (lf 1008916274136858696) (lf 30239992635415) (lf 30239992635415)) (node (lf 778323) (lf 891820490707484740) (lf 778323) (lf 778323)) (lf 3522845)) (node (node (lf 954862087049461892) (lf 900806792127774750) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377215173) (lf 7969786148149640167432) (lf 125908377215173) (lf 125908377215173)) (lf 1990891) (lf 3440993)) (node (node (lf 8412526037914533249156) (lf 94563235004460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315497029) (lf 6125057700878335901710) (lf 7315497029) (lf 7315497029)) (lf 130857723322570) (lf 918821190502998046))) (node (node (node (lf 2483200005) (lf 109962102161480) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 8855392017465150701620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426780905495) (lf 891813892295540772) (lf 65426780905495) (lf 65426780905495)) (lf 16577781943)) (node (node (lf 774704907278172292) (lf 7527082315773431414812) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107974313) (lf 8855446073854818779212) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820701) (lf 1099008063799459948) (lf 6241820701) (lf 6241820701)) (lf 3359023)) (node (node (lf 963857191810515078) (lf 9298239963929923944478) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1035945575462789314) (lf 8707754990291166740488) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638241477) (lf 3482023)) (node (node (lf 1384489) (lf 963864884029276204) (lf 1384489) (lf 1384489)) (node (lf 1062970472097415308) (lf 891813890819145742) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507057627309) (lf 1008898686447255592))) (node (node (node (lf 4764803079) (lf 963882483530252364) (lf 4764803079) (lf 4764803079)) (node (lf 3288703017) (lf 1008906378532208694) (lf 3288703017) (lf 3288703017)) (node (lf 8191327264458147414166) (lf 8781541981979301953572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711436586065690716)) (node (node (lf 95668115988618) (lf 8855337961075482624028) (lf 95668115988618) (lf 95668115988618)) (node (lf 2072749) (lf 8855446079352376918102) (lf 2072749) (lf 2072749)) (lf 6376054863) (lf 3440961)) (node (node (lf 1286173) (lf 92364211748904) (lf 1286173) (lf 1286173)) (node (lf 5973286981) (lf 6125057699778824273932) (lf 5973286981) (lf 5973286981)) (lf 6912794663) (lf 3506557)) (node (node (lf 128104447402121) (lf 819750794927980590) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510190665) (lf 9002749779680795328532) (lf 6510190665) (lf 6510190665)) (lf 16175194287) (lf 1080958479508570156))) (node (node (node (lf 13356032135) (lf 131954482479182) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 116553870327872) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 8707836071577133973542) (lf 6510288969) (lf 6510288969)) (lf 3416479)) (node (node (lf 1220629) (lf 7895981169550786134046) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 7969633025762309292040) (lf 581699) (lf 581699)) (lf 1843421) (lf 3457359)) (node (node (lf 1294492) (lf 7822203208151649861676) (lf 1294492) (lf 1294492)) (node (lf 119310502109321) (lf 9076590794773249785868) (lf 119310502109321) (lf 119310502109321)) (lf 7047028777) (lf 954852741669879836)) (node (node (lf 3154485291) (lf 1135002771931119662) (lf 3154485291) (lf 3154485291)) (node (lf 16309182611) (lf 7231862349700968775702) (lf 16309182611) (lf 16309182611)) (lf 16175177961) (lf 954862082686738484)))) (node (node (node (node (lf 1597575) (lf 116559171977280) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 8855337974269622157364) (lf 15906218149) (lf 15906218149)) (node (lf 134705007206597) (lf 9002758795676143108132) (lf 134705007206597) (lf 134705007206597)) (lf 1135041812513849524)) (node (node (lf 1946263557) (lf 1135039055815114819) (lf 1946263557) (lf 1946263557)) (node (lf 11437512784544503578646) (lf 8855392028460266979400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810635) (lf 1044943977549987910) (lf 1810635) (lf 1810635)) (lf 3473695)) (node (node (lf 3691241495) (lf 918821190637289502) (lf 3691241495) (lf 3691241495)) (node (lf 8412634141899923931268) (lf 972878683709308936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8929278100447367282850) (lf 3162467)) (node (node (lf 88859811120685952419553314) (lf 1135001672419377196) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 130305886871749) (lf 7305649321597894688782) (lf 130305886871749) (lf 130305886871749)) (lf 68726792478765) (lf 107212987547678))) (node (node (node (lf 10000343173) (lf 963880284506996808) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 9298167918430513791028) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511405016791359471638) (lf 1071957877390688292) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986913385)) (node (node (lf 918828892453707908) (lf 7379517370382741323804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416630952) (lf 1008922871206674510) (lf 12416630952) (lf 12416630952)) (node (lf 15101305045) (lf 8707755023276515573828) (lf 15101305045) (lf 15101305045)) (lf 3506485)) (node (node (lf 1543675913) (lf 8264916056523206393896) (lf 1543675913) (lf 1543675913)) (node (lf 1035945575395639430) (lf 9002983960264349253640) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906676901) (lf 3424633)) (node (node (lf 26940786663433) (lf 8265096202707324796972) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731087) (lf 8560262105793049591822) (lf 7449731087) (lf 7449731087)) (lf 9298240007368016167084) (lf 819749701120606252))) (node (node (node (lf 2617434119) (lf 1080976068271767619) (lf 2617434119) (lf 2617434119)) (node (lf 4362477609) (lf 8855446061760190873654) (lf 4362477609) (lf 4362477609)) (node (lf 9076798001593970114710) (lf 8707836070477622345764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16510730462)) (node (node (lf 122889) (lf 9298077833243826683932) (lf 122889) (lf 122889)) (node (lf 4362592303) (lf 666609718919331852) (lf 4362592303) (lf 4362592303)) (lf 1843423) (lf 3547567)) (node (node (lf 10537312397) (lf 1134999473396121640) (lf 10537312397) (lf 10537312397)) (node (lf 48933166948361) (lf 7305649320498383061004) (lf 48933166948361) (lf 48933166948361)) (lf 15638257831) (lf 711654507528044572)) (node (node (lf 128105521160357) (lf 1008901980485582894) (lf 128105521160357) (lf 128105521160357)) (node (lf 794697) (lf 8707655917696434176020) (lf 794697) (lf 794697)) (lf 1974385) (lf 95668451000366))) (node (node (node (lf 598025) (lf 963886874261880899) (lf 598025) (lf 598025)) (node (lf 29140480991253) (lf 138546787237952) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441764553) (lf 1044936280431722544) (lf 119311441764553) (lf 119311441764553)) (lf 3547567)) (node (node (lf 5704491029) (lf 783713201815928862) (lf 5704491029) (lf 5704491029)) (node (lf 1630403) (lf 7305577260705321746440) (lf 1630403) (lf 1630403)) (lf 843843) (lf 3391829)) (node (node (lf 319523) (lf 7527082324569524437036) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 1044936278015803404) (lf 972888033719779464) (lf 972888033719779464)) (lf 132506789388457) (lf 1008892084880957468)) (node (node (lf 1417261) (lf 9298239972726016966702) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 8781388851895389683734) (lf 48933972254741) (lf 48933972254741)) (lf 1085498367919587504) (lf 1008905279020490804)))) (node (node (node (node (lf 1335443) (lf 123156241842240) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8855355988668131672116) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 7305703376888051138596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986896983)) (node (node (lf 42334217805837) (lf 9297870667660967264284) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 9298239987019668127816) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060556353738) (lf 1071975470918910040) (lf 122060556353738) (lf 122060556353738)) (lf 3227941)) (node (node (lf 100615985488019) (lf 963857187447881758) (lf 100615985488019) (lf 100615985488019)) (node (lf 47834058006599) (lf 1107986672530669576) (lf 47834058006599) (lf 47834058006599)) (lf 7047258181) (lf 3211625)) (node (node (lf 100617059377319) (lf 8265042159511796252716) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793800333) (lf 8781388847497343172622) (lf 121509793800333) (lf 121509793800333)) (lf 62129722466349) (lf 1008913529518686238))) (node (node (node (lf 11074117765) (lf 1135017068199903304) (lf 11074117765) (lf 11074117765)) (node (lf 1071953480082833550) (lf 1008906378532094006) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122610110881991) (lf 7969876235535350530084) (lf 122610110881991) (lf 122610110881991)) (lf 206716105818216)) (node (node (lf 5301854223) (lf 918820090991345692) (lf 5301854223) (lf 5301854223)) (node (lf 516123) (lf 1080981565829988430) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 8707836089169320017990) (lf 16980353237) (lf 16980353237)) (lf 3424567)) (node (node (lf 153933104447496) (lf 8264925063722461151272) (lf 153933104447496) (lf 153933104447496)) (node (lf 57729259987013) (lf 828740406157099020) (lf 57729259987013) (lf 57729259987013)) (lf 7449944167) (lf 3539321)) (node (node (lf 57727649128485) (lf 8855446056262632734764) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510207053) (lf 6125057704176870785044) (lf 6510207053) (lf 6510207053)) (lf 1957999) (lf 94568939372588))) (node (node (node (lf 10134560903) (lf 116553870327875) (lf 10134560903) (lf 10134560903)) (node (lf 97318524526761) (lf 109956397858880) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510288983) (lf 9003083054849314373668) (lf 6510288983) (lf 6510288983)) (lf 16980517089)) (node (node (lf 401417) (lf 1134992876326469660) (lf 401417) (lf 401417)) (node (lf 4228243487) (lf 134152767569947) (lf 4228243487) (lf 4228243487)) (lf 1826975) (lf 3342661)) (node (node (lf 10551816850382935736334) (lf 1080956277062484008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7047028745) (lf 8781388846397831544844) (lf 7047028745) (lf 7047028745)) (lf 16577781959) (lf 810737553593761820)) (node (node (lf 128104984289417) (lf 8855337970971087274030) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728595) (lf 7305793440084505690132) (lf 1728595) (lf 1728595)) (lf 7584210993) (lf 1008901980485607470))) (node (node (node (lf 109960357789828) (lf 1080980466318344259) (lf 109960357789828) (lf 109960357789828)) (node (lf 1387172460461703188) (lf 1008923970718318656) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 119311374647496) (lf 7305793455477668479024) (lf 119311374647496) (lf 119311374647496)) (lf 3408153)) (node (node (lf 117108525670547) (lf 7896017198347805163550) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681115943860034904130) (lf 828752500516749320) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1925349) (lf 3424599)) (node (node (lf 29140078370853) (lf 9297969755648862617644) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874296242312) (lf 9002983962463372509196) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1080992019110461608) (lf 1134996726765027356)) (node (node (lf 59926672416805) (lf 8855256909476329340980) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632900) (lf 891813891356016662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135256306770130) (lf 100066497396790))))) (node (node (node (node (node (lf 1138821) (lf 1135007172595253302) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 1008905279020466228) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311307530437) (lf 6494001601647080685604) (lf 119311307530437) (lf 119311307530437)) (lf 7852433461)) (node (node (lf 9597722763) (lf 1135024764781297750) (lf 9597722763) (lf 9597722763)) (node (lf 16443154581) (lf 8265060189303468556360) (lf 16443154581) (lf 16443154581)) (node (lf 761931) (lf 9076770958549554233392) (lf 761931) (lf 761931)) (lf 3391773)) (node (node (lf 810733704834072708) (lf 918821190502973470) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 117111747322053) (lf 828759097586614280) (lf 117111747322053) (lf 117111747322053)) (lf 1990887) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 9297978762848117375020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 6051207674188580175886) (lf 13758980235) (lf 13758980235)) (lf 16040960235) (lf 819744752982736926))) (node (node (node (lf 4630585349) (lf 138549404860480) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 1080962874132250676) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 9002803831672416895012) (lf 65426915254343) (lf 65426915254343)) (lf 16577880247)) (node (node (lf 112710479093893) (lf 8855211860285916020764) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252279746710) (lf 1135019264605536332) (lf 135252279746710) (lf 135252279746710)) (node (lf 6510321693) (lf 1099005864776204392) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 118209782210711) (lf 9298113863140357341214) (lf 118209782210711) (lf 118209782210711)) (node (lf 98531217821732469624815622) (lf 8781532959386884407304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 6778560549) (lf 3244399)) (node (node (lf 8486285992611741450374) (lf 8855355984270085161004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062962225558880396) (lf 7969786151448175050766) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 130307900154029) (lf 774711505823563816))) (node (node (node (lf 7231862348606289805445) (lf 954875284275494988) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719401) (lf 9298059833138968330294) (lf 3288719401) (lf 3288719401)) (node (lf 135804116164807) (lf 7969885242734605287460) (lf 135804116164807) (lf 135804116164807)) (lf 2072701)) (node (node (lf 783713206178758790) (lf 900805692616146972) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482909) (lf 8265105231896812109908) (lf 1482909) (lf 1482909)) (lf 6510338135) (lf 3350935)) (node (node (lf 237595) (lf 8855247895680004816936) (lf 237595) (lf 237595)) (node (lf 57730333745223) (lf 6051207673089068548108) (lf 57730333745223) (lf 57730333745223)) (lf 7449927719) (lf 3416479)) (node (node (lf 128104984289447) (lf 8264952088618760306734) (lf 128104984289447) (lf 128104984289447)) (node (lf 7584096335) (lf 7969732111551181389844) (lf 7584096335) (lf 7584096335)) (lf 16175194347) (lf 1008900885470511148))) (node (node (node (lf 13355835527) (lf 123151745400899) (lf 13355835527) (lf 13355835527)) (node (lf 131953275027628) (lf 1008918473160097856) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510288981) (lf 9002803832771928522790) (lf 6510288981) (lf 6510288981)) (lf 3219847)) (node (node (lf 14161191059) (lf 8855446047466539712540) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 6051171642093026263048) (lf 175926223028272) (lf 175926223028272)) (lf 15101321433) (lf 3342663)) (node (node (lf 14966579343) (lf 6641611587432091074604) (lf 14966579343) (lf 14966579343)) (node (lf 119310502125705) (lf 7969786150348663422988) (lf 119310502125705) (lf 119310502125705)) (lf 7584161893) (lf 918823944650850332)) (node (node (lf 8560118005452542083208) (lf 963865983540903982) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14295916691) (lf 6125057705276382412822) (lf 14295916691) (lf 14295916691)) (lf 16175194345) (lf 918833285130903604)))) (node (node (node (node (lf 1138823) (lf 10939383872) (lf 1138823) (lf 1138823)) (node (lf 11879686285) (lf 900818886755680308) (lf 11879686285) (lf 11879686285)) (node (lf 121510599237781) (lf 7969741127546529169444) (lf 121510599237781) (lf 121510599237781)) (lf 134705544077493)) (node (node (lf 1155085) (lf 1135030259721961539) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 1080973869248528456) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608356753915930) (lf 972885284000301124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359007)) (node (node (lf 954862087519248516) (lf 8265042151815214858270) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 117111478853765) (lf 8560081958509419560968) (lf 117111478853765) (lf 117111478853765)) (lf 1925283) (lf 3490145)) (node (node (lf 8412526040113556504708) (lf 954857684640202796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167947789) (lf 6493992582353198022670) (lf 5167947789) (lf 5167947789)) (lf 1941613) (lf 918841536971112478))) (node (node (node (lf 4630683653) (lf 109956397858883) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 8265105214304626065460) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 972878685588357156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577650871)) (node (node (lf 918820095354028164) (lf 8264952078723155656732) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717040857256) (lf 9298167931624653324364) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369933) (lf 1108019661100728436) (lf 8389369933) (lf 8389369933)) (lf 3457327)) (node (node (lf 963870386419851410) (lf 6420241649148895789096) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 963880284776317062) (lf 8781541966586139164680) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638241445) (lf 3252619)) (node (node (lf 26940786663461) (lf 1008900880974069804) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 972878684111962126) (lf 5302214727) (lf 5302214727)) (lf 130307497500845) (lf 1008898681950724136))) (node (node (node (lf 1543626759) (lf 1008918477656555596) (lf 1543626759) (lf 1543626759)) (node (lf 4362477613) (lf 1080963973643878454) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061571222) (lf 9002902910864219226148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347548)) (node (node (lf 95668115988614) (lf 918820091125661724) (lf 95668115988614) (lf 95668115988614)) (node (lf 2072733) (lf 9298167937122211463254) (lf 2072733) (lf 2072733)) (lf 6376054815) (lf 3473729)) (node (node (lf 1279038238836817932) (lf 954855485616947240) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7047028805) (lf 6493992581253686394892) (lf 7047028805) (lf 7047028805)) (lf 16040927463) (lf 3539325)) (node (node (lf 101716705222821) (lf 8264961095818015064110) (lf 101716705222821) (lf 101716705222821)) (node (lf 630857) (lf 9076536755975767752724) (lf 630857) (lf 630857)) (lf 16040943791) (lf 1135001675037114412))) (node (node (node (lf 1122313) (lf 138549404860494) (lf 1122313) (lf 1122313)) (node (lf 3557187603) (lf 117653516173376) (lf 3557187603) (lf 3557187603)) (node (lf 794713) (lf 882806693846089776) (lf 794713) (lf 794713)) (lf 3449251)) (node (node (lf 1946329107) (lf 8855211861385427648542) (lf 1946329107) (lf 1946329107)) (node (lf 614467) (lf 8559928836122088685576) (lf 614467) (lf 614467)) (lf 1843417) (lf 3178833)) (node (node (lf 1835166) (lf 8264925065921484406828) (lf 1835166) (lf 1835166)) (node (lf 128106595131529) (lf 882806691430170636) (lf 128106595131529) (lf 128106595131529)) (lf 108807456308923179341512744) (lf 954848888547205148)) (node (node (lf 3020251147) (lf 8265096203806836424750) (lf 3020251147) (lf 3020251147)) (node (lf 1744981) (lf 7305649325995941199894) (lf 1744981) (lf 1744981)) (lf 132507057856689) (lf 963869287243235380)))) (node (node (node (node (lf 1204363) (lf 116553870237760) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 9298059832039456702516) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 9076545771971115532324) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 3020136461) (lf 711654507326717980) (lf 3020136461) (lf 3020136461)) (node (lf 11437512780695877238806) (lf 8265105225299742343240) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 1098987173078532166) (lf 1827027) (lf 1827027)) (lf 3522847)) (node (node (lf 5838725143) (lf 8855355976573503766558) (lf 5838725143) (lf 5838725143)) (node (lf 8412670170696942895236) (lf 1044936277747367944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876069) (lf 3309923)) (node (node (lf 88859811084653856798556166) (lf 7527172396562072010796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 7969732108252646506510) (lf 112713566560397) (lf 112713566560397)) (lf 68727060930661) (lf 954849988058832926))) (node (node (node (lf 11074084997) (lf 1008916274136809539) (lf 11074084997) (lf 11074084997)) (node (lf 96768768655502) (lf 9298239976024551850036) (lf 96768768655502) (lf 96768768655502)) (node (lf 103367511432038939215052822) (lf 1098979475154960420) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986913369)) (node (node (lf 1171471) (lf 819740899323330588) (lf 1171471) (lf 1171471)) (node (lf 12416614568) (lf 1080980466318344270) (lf 12416614568) (lf 12416614568)) (node (lf 15101305037) (lf 8560262135479863541828) (lf 15101305037) (lf 15101305037)) (lf 3522869)) (node (node (lf 5972877333) (lf 8855211866882985787432) (lf 5972877333) (lf 5972877333)) (node (lf 1646665) (lf 9003074032256896827400) (lf 1646665) (lf 1646665)) (lf 16443547845) (lf 3449251)) (node (node (lf 57727649128487) (lf 8855392013067104190508) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197523471) (lf 9002983963562884136974) (lf 61028197523471) (lf 61028197523471)) (lf 9298240007368015970476) (lf 94568939257900))) (node (node (node (lf 4764917767) (lf 1135019267223158860) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446953) (lf 9298167919530025418806) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 9002983975657512042532) (lf 1777753) (lf 1777753)) (lf 2072817)) (node (node (lf 401423) (lf 954848888547295260) (lf 401423) (lf 401423)) (node (lf 4362592287) (lf 738668406630473742) (lf 4362592287) (lf 4362592287)) (lf 15101321375) (lf 3178821)) (node (node (lf 1286293) (lf 918826688195428392) (lf 1286293) (lf 1286293)) (node (lf 57729259970569) (lf 7969732107153134878732) (lf 57729259970569) (lf 57729259970569)) (lf 16577847527) (lf 756694358065217564)) (node (node (lf 128104447385737) (lf 1080959575597252654) (lf 128104447385737) (lf 128104447385737)) (node (lf 925769) (lf 9002803822876323872788) (lf 925769) (lf 925769)) (lf 7584211053) (lf 95662746656814))) (node (node (node (lf 110512261111943) (lf 1008922871206674499) (lf 110512261111943) (lf 110512261111943)) (node (lf 64324987412517) (lf 1008922871206674496) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509769) (lf 1062950678941237296) (lf 123709622509769) (lf 123709622509769)) (lf 3457297)) (node (node (lf 3556941829) (lf 8264925058224903012382) (lf 3556941829) (lf 3556941829)) (node (lf 1663171) (lf 9002677715489687502856) (lf 1663171) (lf 1663171)) (lf 942147) (lf 3424597)) (node (node (lf 1351843) (lf 7822230229749414133804) (lf 1351843) (lf 1351843)) (node (lf 1044945627757707400) (lf 1062950676525318156) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 128108474212521) (lf 1008913529384468508)) (node (node (lf 26941055131685) (lf 7379517383576880857140) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327403610133) (lf 9076536757075279380502) (lf 64327403610133) (lf 64327403610133)) (lf 16577896691) (lf 1008913530995081268)))) (node (node (node (node (lf 1597587) (lf 123151745310784) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 9298077846437966217268) (lf 26941189316623) (lf 26941189316623)) (node (lf 9002984002601856041108) (lf 7969786163542802956324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986798679)) (node (node (lf 95118293049483) (lf 756690503600504860) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802102669463) (lf 954875276826361932) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1098997068683182168) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 118208171532435) (lf 1080950779504345118) (lf 118208171532435) (lf 118208171532435)) (node (lf 56630687948871) (lf 7305793433487435923464) (lf 56630687948871) (lf 56630687948871)) (lf 7047258149) (lf 3260777)) (node (node (lf 96218610196615) (lf 8855337969871575646252) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886822541) (lf 9002749776382260445198) (lf 130305886822541) (lf 130305886822541)) (lf 68726792429613) (lf 1080953531370700830))) (node (node (node (lf 13221601413) (lf 112155421147171) (lf 13221601413) (lf 13221601413)) (node (lf 130853629116558) (lf 1080963973643763766) (lf 130853629116558) (lf 130853629116558)) (node (lf 122610110881943) (lf 8560172045895129923620) (lf 122610110881943) (lf 122610110881943)) (lf 206716105818200)) (node (node (lf 5301985295) (lf 85767141982236) (lf 5301985295) (lf 5301985295)) (node (lf 1007679) (lf 1135024762163740750) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 9002983994349209714758) (lf 14832803997) (lf 14832803997)) (lf 3522871)) (node (node (lf 1261056275651919880) (lf 8855220874082240544808) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 40136939708425) (lf 6051198665889813790732) (lf 40136939708425) (lf 40136939708425)) (lf 7986815079) (lf 3187075)) (node (node (lf 57727112224777) (lf 9298167914032467279916) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583948877) (lf 6493992585651732906004) (lf 7583948877) (lf 7583948877)) (lf 61029808201775) (lf 954857689941966892))) (node (node (node (lf 11208302727) (lf 116561319460942) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 1008916274136809536) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401673) (lf 9076870031144286797860) (lf 5973401673) (lf 5973401673)) (lf 16913400032)) (node (node (lf 1225005487863463944) (lf 8265096193911231774748) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 175926223028272) (lf 5239505895649074839560) (lf 175926223028272) (lf 175926223028272)) (lf 1843297) (lf 3162439)) (node (node (lf 10551960965571011592206) (lf 8855392010868080934952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333745161) (lf 9002749775282748817420) (lf 57730333745161) (lf 57730333745161)) (lf 16577781927) (lf 819744752848519196)) (node (node (lf 128105521160329) (lf 9298059828740921819182) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839167571) (lf 9002893894868871446548) (lf 5839167571) (lf 5839167571)) (lf 7584194665) (lf 819754099167117364))) (node (node (node (lf 900812293645844612) (lf 1135023665269669972) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1387172460461588500) (lf 1080981565829988416) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123159866687688) (lf 7969876242132420296752) (lf 123159866687688) (lf 123159866687688)) (lf 3424537)) (node (node (lf 117110136283283) (lf 8855247890182446678046) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926090784102505085681668) (lf 7231862342004387381256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1990885) (lf 3539287)) (node (node (lf 88255274378863047984037892) (lf 7379517379178834346028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 9003074034455920082956) (lf 1663051) (lf 1663051)) (lf 1049465172316979368) (lf 756694358199435294)) (node (node (lf 59926672416781) (lf 900818886352961588) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762089264516544363790356) (lf 972878684648833046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007157) (lf 100066497511478))))))
set_option maxRecDepth 524288 in
private def p20750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ea1f8c07b0703001c065432582ea08842ed8d54860704c4004807a860300bc176871d0e361d0439f86d90dbe0c041818327064a0fe41f884cd0702123c37e84329a2f05e41508d1699ef33dc03d4d919b2215ba6d4c1791b5137b638586f58e8e1bd26f5c6510c25362e175851d1b1537a667682de8e0b0bb43824de782aa05c26f2c175044e065a6f1c2eb060506660ba81989b4305d41db82271b4106ae0348179054206aa39bc155020d1c1621483268dfb1bf439b87049bc30a1415b4ddf80ce3422351c73f0d4635ea30bc5f70a6e185a6d4c55f1b513776183847a9bb701b45694dd98d4e13e436387189aff01ac6bf4409881212726ebc4bb083937560ad814d02d9374e2f3857a8e4f1cbc3934dd1866e01f26d6c1dd1b5936962968da49b9f00e403e4da588263692360c7510d820b0a6e6c1750516083c0cd821d04c90ede2a283b719411bee01a807c86630bd42a983690661108e0bc86fa883f107c24984229b97077c040431785e60c5a6e4c03500f5371e29585510af9371624d84990895370e019807a9b8300cc03e4db585e600fc6da4dbf876e170a6dec281056d168e2c285a29b7705540574db982aa05b26bfc55305ea0d946bf422f82ca03220e3c22f038d36de17682911b0e369c6cacd950dc936d61cf83149b670e741cb849c9b63055401d80ae835305e40d44daf853e0ad26d6c5f30b01185e20b82850c2d36ae0aa81089b530a740d445e38bc6153c2e94da585e6010c6d24da782ea15340cc41cb8aaa072a6d2c36b062d368e17681750a9a0664193828b084a18ca6d0c6e51b2a065a6cfc1d90101367614582b49b3713bc23d4d9989de11fa6cbcd070dc1365638386a49b2708441cf80b0887f10fc21d849c9b23352438d4d8f8b6a143430845bb85d614941f9830288a7055c2dd445188a2125c229469580da1a526c6c3e3089d362e1fa83029a9f14dc2088d4e9b1300ec0aa8d5e9b0f152421683269b0b017403f4d838aba01841994d638066358a6c0c52b0afd35ee0ba8d7a9aff110c1994d7d801200140954d7b8a8601540cc432d85ea0cb26bcc1df06e202026bbc06706611bee03686fa826700cc03d800f016104be0998011025d18660bb803d030d185616b84cb021d16ee07281068b6f186427f861489fb16ec27e85b69aeb12dc1d64d738c8a12bc04d8d3f0b42081c3a5c74b0d571cb43554d718c0a181c53d4d6f83da08b26b6c53b031d35ae04380ac9ad317dc3094d678bee14dc3094d6587960f641e98aa299ff14cc67f4d63810e02c26b0c1790357157c0d546bd8e6e1af26afc087015d35761f285fc9ab7021c0644c7b98f631d26acc21d0ba532be2a68ca185da0c9264cccaf0c76328231bc6371931355e0bc855b0a2935562b781971aa7033c38d46ef9a921bba69cc0111a710ff61fe8d518e921bde39b86f69a9f0bcc1b68039062d1d162a7857c8cdb1d14336870b09c535363a487358c7e19be33787349a970bac180432385da0c8a6a4c73f0dbd05fe0b9817e9a8f017403e46498c8a19222fcc2eb0a3a0d3c18040b58bf21272059c0b3000e02d2087c10f09c5351625d83070749350e0a482db022a0582060c14905ba03040b14d4185aa0b9269fc5a10c99043e172810b8e1e1c443684083821600240874081810600140404667802e004426d80c88ccb000c33386649a7b162c1c4433580d60cd233fc7370cfd0cd617a84490aba0cd263dcc730c7231ea0e5c1790536072c0d4441582f2070c14d81a88817102c20a849c838f05e42aa81c7034d34ee295857c9a73005c0644d3589760ea2063c1651a6a031a69bc043021934d600b812c9a6703940984d3187c61272697c71b0e4b1cfc3924d2d8d361c72695c53b008a0c5236dc7070db534a60b2812b002e031a34dc7410d35349e0b280cc9a4b17dc3194d1d8aa63482350c1651a3919ae33586a09a47022c064432f85ea0cba690c2f50661347e328865e9a3315642b082388d2b0bd468c46718ce21a5268ec0c9002e04aa68dc1ab0ab6157c32a4d198ac20cc268bc55f035134560bc81aa9a2705340b84d11820203f40104d0f8a1a184a686c4bb0835342e2ae8d0985ea0cd2569c2f50ac20cd2534c1790ac206aa4deca670cb629a2391c7230cb2196c5584723955a195c55746eb8ea21baa2d8c72f0e4516ae2d58ad30b5a26fa2d5c5ab0b6226f235bc4b7074919d633a86b69a0f1d0436c46fb8ac206a2376c7510df519c633886ec8d531d1c3544d05999a1c2a681c66f0df9340636c87410e3933fe2c385b48d671acc39b87488b0715442bd45818b0213ec2c14cfd8ce61d3267dc25b049e267a67cc3870939334e3228cd299ef001c0644cf58c8a12cc679c6050c9533c61698cd499df335c1714ced8d961a1e3a3868699d7335c1704ce98d961ac63a386b099cf0bdc17c849c99cb11641ef840099c703b42ff841c99c3166c1034cdf8966166c3264cdd817a13446644cdb828e12cc0a84cd98c8a1814170864919af33343654cd584da0a52669c4b30c951a6634c80cf8e7e1a8a066c0cd001e033a38ac2e10da719d436946638cc61c5427c46af8e5a1aba356c7510d5933460728020999f0f8c20e4ccd8e8e1d12665c05b019133260a4825b05ae0b940b1868f8d921a2e3a8868e8ce719cc3454cc7870a0e8a173c2d305cd) (ReplayFast.packedGroup 6 0x36d400b80e50bbe2f04619802f0422352c1c580b0986f114c38381d907f630c40ec807700f206b419b8c2d18120ecc2a08dfb1b2a3524145871b0262005c6c98c330a32177c2b7445383b20fec03c81ad06ce0d8c6048c31185e01446c0863b08a630da6c0cc310a8630bc6158bc11c3e1b542ae86d70c76033c61b81990bee0a2c3194c5b876a34242ac8c128e630e2c1c680b104223152383c1d901a62d42272c3b51a12156462d4085810a00ac70543fb9b161cc4272805f0666361c5c38b9500ae366403f8023007200cc01a8b9316722e041c78da1173215546c08b91173e1b1c29283fb17420c146cb87069b43015c70d842d174236a45c84d9983922e426c3cd8701011d066188b510e8230aa6c3c4e503920714679c0d7183103fe07f80ea8e5700ac6d044e589ca1cac04081df17211cae27287310e5602040d681df1b0e0ecc604805319e630626c3c1df1c2a30b2395cdad09cb02046c38d8b170e2e343988b991b322e3c0db85e11c322e542a181e30e56346c06d83c1167200cc03e80111bfe2e5c272847e9bff04dc5c08155020e0a146ff44e589ca11f45c983ef0a3a36d468082fc9bff18ec5cf472b8bc238645ca81b70a8632bc06d8d4916721c6c6da856f172614643958b9a9b3f04641934d999b0e367c5c84d87810238643988d8b1c22361c1d98dff1c19361e702804f035a035c6108c1d180e1ca46ca870f184a0a2c61485571a4a309c31d8d991b0d38165f783b31c09384670c8d8b03b2384471083b3185938860ec81ad0e622a2c08c8c2d1b2a3022708c1d917d5372e60f8137177d1cc66cc87308e7f150c2a68c488e631cc470c8dcb0e7d1cc670887310072018403e4e059c422f9a6ffce051bfd38860288bef17e22fa40db8cf29c3f385c6174e1d986230240db8c189c17382c6d04e1b805615046d08e019b2e0c9a3a8c41b09360e923a0c02b1b4215043a047318ea201843988e01187a0d3c6294c4d876a0ecc6264e1980c20cba70bcc390c7230c270ac0610e61384e26e81689c2330b41a08c2e9c130e1c0464d8b810201746c5873103ba077c7048e1107662e42708cb951c1f035c60e4e099b1607346a381ad00ba0024098828b1c1e1cc40198e111b2a38245c64e119c0e2e52707c05d1b161cc46a380391b321d42706c0d701a62d3a6c5cd8b0101382e00186d69c0b312460681b71839362e6a380330072008c004805d035a04c41458d8b1c0a382c5cc8b9516722e4c2a08da10dae341c067871d1b4e36d45c685e1038a2e3a705ce0500ba351c01c8033035a0024098828b1b16381c1d98d951c13035c0698b4f038a2d32703c0d316a9381602e832e9c0734046da4d539aa636d26c5c32f1b1631241a78c3a9c030d641a68c3e89cb11f425a84071c02139424e4e0181120e5c69e4dff98922e546068c1d0e8e150c10f80cf0e3615bc6da851918761cac6254dfd851634ca6dfc68b02c136de2a08ca0843f014410f8543032d36d628e856e9b4717842ee8c5a9b2b32bc6ca8da69b430e3c2fc4d8b86860ce461f4d879bea2e5c60f8cf3181d00a601483f5071e0bfa679c54d043e33cc6574d3f8bce160268bcd17174134a66fd854d043e33ca68dc3b307622e7239fc73f188e0d0c6294cf38dce1a9c0cb42318462337e2ad81a68ea31d44623833918791d461a6834118751d1e60e85e118911cfe1ac834118910cce2b083328e63154c199472f80b2368a110c05904411cb601d8db4864b150c19247298a8a368238cc5451b7d1c5e0318d28818f018c06346a180c61a82388c1791a351c3e02c8db68e0f0bb46c346378c6a18da327c6451a7d05460a3815082bb05240ae41638292058a0c0c6450c9d05ce0b9818082a7051c0a9414f828e053a17ec2eb05f90bfe17582fe860b0bac1824161829205820afc14902bd066e0ba819a832705d40c9432785da0c9a0cbc175032d06560ba81948e07191466f47018c8a33ca325c6450c951936322864c8dab0d4c6c546bf8daa1afa34bc6d50d2d1a3636a868c8d071b5434146f38e221c3a340c7110d010e0e38383828cd31c1c33446e58e0e1b9233bc72d0ced19e63a386788cc31d1c33040e38e8e038a247c751091d1ae63a886b88dd31ca439846c58e5e1bca001c73f000513e638c84f88d871c5c27c448f8e02123a33cc703091d0e0e374838285871b1416146618d860b0a071c67901c5000e33080028cd319a40014d8f8ca214c46c74dfb8a9a01641d98ca09bf3156419643b780a60eda6fbc05d1b85369e02c8da69aef0bd46bb4d6d82ee35b2657c059195d34f617b8d3c81831344060441580d210520d3c179034d0e2617b8388831f05dc0c7418d82ee06320c4c1770311062e0bb818a86330bcc18c433385ea0cca0c3c177030d0c5617983149a2f01a468b41cb80d2072a0e3c065038d29a60368a689a570bcc6954df580a601645c645c387c6112a229c28708a513c627885c29be711246f8c55d053e34926f7c0611a41362e0178d8a9b6b0554083801701590c960db83249b0715646904d5586ce0bd42208d828b67161c2d947419b2e32822e0c05f0b811cae2998db48dfb017403d46df858a09aa36cc03900f51b1e02f81c91b511a9e36386a68bb70e1c1d445c1838a01ea110c1750a8206dc2ed8221064a065c27886a70d8e1cac2e043f983b2)) (q (ReplayFast.packedGroup 6 0x2d5c0198dc3001e004439880b1168e2f1a058cd07005e352c2908c550bde0844135402987f60dbc19b80b1076637ec37186c501a6087c014803500f6003c00882230baa17bc23783db07160e346dd8b5a844737ec3708d07044605546dd80ad02120e2c10883ef05fa14846de8c328447089c5a840298be615346fd86e11a0e1b9c35380d3044600a438781371782089e36f82b68053034c6fd86e11a0e00a2111c05100ba37dc37e8009004604c42dd828b16be066c29582270e8a2d7210fcb531bee2fb46158dbd043d02c61fd8369185a034c5aa8df71b7a17dc5f7408580aa0fec19b80850766014c0588c110a8232843708d070446303c1b68c0b0a3a034c5a684ef1bce11ec5de83ef005e378a111cc110636115c31c863b18120dcc60b8c150c2e36bc5de813717cd02c61d983fb066e37ec37086e31a0e1b14058822318a60db461f80d316b200cc6e1800f00222fd462c8211026602b41c58155179200bc17f83ef08f6137c1ed85d504d5088e19b8dfb0dce1a9c2a6805304460ad4145819b043a09941078300864b1b8c36286e11a0e0bf41ed83ef09be11ea180c0531bf61b9c353854d056a0a2c36a4223866e37ec3708d0700a60ecc617836d0e8230ac0198dc30a3a004411185f905fa00bc1f78dab1781088e1c5838d064a04ca058c3fb066e37ec37386a70dc61c9c18d845706e600e437e80b117e230c409b8dbd179102c62a680530c7218ec05882b5056e0a2c0cd821d044e088c09b8301050a2e7c62e43019796194c5e7422395b22fda058c3b31c2e2fac2148653186a089c2ec8719157a16142f88c32810b01540428c0d00c22b5a042c3fb00aa02c4111808518920d9c629408586020ed41b38bef185a36740428dbd178902162a182eb00a205d4070802f010a2d545e185f90dae033c00184e58172066a1dacc4700c2370c0698b56844737dc0698b5706ce2d52058c0b1189201846e18706816318e40588223189a194c628422380c20ed2058c3fb0b8a18ec31c845709ca02c45f783730d463142058c2b50516150c028806106c6370c03d8035044602c436b80cf0dab066c069821d044e2e7c5ae44e588ae1394616803500c201ea2e2c63908ae01746fb86fd1772002401a83b50262139414f80d316c1139670b80510a8630b45e083630ca630ac6c08c350daa15ac11385c4860313941b3830089cb311c1b18c3c876b0ed42728d090c7215745f945c58dae1c942e24bf38ab2317a5dccc490c7230b46d78c5084d3153402e8df70dfa2ce40048023006a0e3c0988b8105160fd417f86d7019e35240cd8caf043a346c2f482688e8f303c3a38be7026e30246de8bbc8e8f37dc3a34b4782aa042405683ef04220bf42908c548e1f2ee401783f505fe0e2c1c6813304222fca014c70f00511d162f4874480532d1c0148bb897eb0e3429082fd1a960fbc0178dab17912f0e1c5838d026608446254b9f8bd609a2042c2eb00a205d40424ad98ca62fd256bcdc30e8f034c5a6473f8ab23422394c71d1a0e1cac6e18b388e1f04dc59f40b18daa02c2383c0d316b10c961088c3284472fb410fc137178502c63958b3e80ab0fec19b81ad00aa0da40ee81df18122e4460c821f1859015605880551732035c6104221896a106a10fc0511a51015605881e307f606b419b8221043e2e345c78055064a2e543878ba10d4a2e5c1b68b930a3a088a352c4570c760dcc5cf8617026e2e02192c33706ce0d8c5cb8b930c7214745d08223864a194c5ce421f87f602c40f182210446362c1fd81ad066e150c383804f043e178435280cf0dca1c6c6fd8db5188e0c061b68c3a809f013c19b83008e0f0cdc22b86390c760dcc61c8d87043e1a943728dfb0d47313c30b85f7826e2f12111c077035a0cdc1b383630bee301c62d8c0f1816178431c8c170ca6304c29e82230b8a34bc6da45f7835a150c61b8543035a18e431d873f0d46087c067871b1b6a15bc6228c430a2e14642ae8d250bee31041568dea8d47150c60d8c29184e36d42ae8d250e360a2c3514301983a1c3c3948d531871088605881e307f601dc0d683370e0e1d1c56c8ad7170e2e345c78b950a8617846fa8221172e0db45c9851d1b6a1c6c0678d491b4e0c9c14586211a660c045c042218c722e84329822117391d1e1fd80b103c61c1c19b8e050e8e362e06b8c068e8f06b419b85431b16364c1d98747183a311c10f836d019e30ec38d8db49b270cdc6c5805100ee06b46c9828b1a66035c60e8c1f177e37ec1b686e11836341c28e802f1b2b378c1f78d9a9b27150c19b81991b2a033c3a38c470e360db46da8c3a9b1706b431c8c3901ae361e0288c1d0e52354e3298c24987301446288d2918511c1e03b81ad066e0d9c1b18c390e0e2e1c5cb86390c762e846f88b9e98732f9c60786390c76305c6f88c148e0f150c3838c37983e30f410f85e11aa51c1e2a180510c7218ec383851d0e7e15bc38e871b1a0e033c36a821f03322efc6fe8be88e7f17642f08c250ca630a2383cbed188a37c4621445382aa020a058c1d9172202c41fd845303b23022229c04f03b206b419b8453185a1c3c3948c390ca630d2229c07706ce30bc6858e16816307645c881d917d607641fd807700f20cdc3838453186e30c460481ad0e7e30b461583b31bf614746ca86e11a920a2c683871b0262) (q (ReplayFast.packedGroup 6 0x1b41994ceb808a35b204ec4b105c633b404e4cdf8342016c0f24cd18956319607a815098bf06741514c5d849e0b7a62dc4ad17910a66258829898b3131c25384e298a7133c08b816098a312cc0a94c4f8cb60f2c5304bb980ca358214cc09902a5074601b81d117710a5e14c82b9052d02c602180b0989b01746994c4b88e211bc2318a968317341c0c54c498a9a01640678d59032d3116018852702fd310e2f68d8e831714746a5403d807a062a29ac5f104d5085e31782aa831714d410b818a977308345dc4c418d3205fa61fc33f194130f601980ae98771a3c17141a780da069a61cc4b30c991aae35586ce986f1a343a7864c978b03e45e245e38b0e178a615cd0f0b69305e2f285b48eaf1e9c04b8756982b0b5c1714c13822e057a04ec09d02a530462d285a90a29303e17c82f50899303629985310831302e35e86cc97ef05e411b4bf5894e2d1a5f9c11f024a00825f8c45108aa0f8c2404bef87c611d420d4bed85e60bdc1d14be786fa0dd42a98d08979f129c5e44bcb86520dca24cc49b0932113a5e4c09702a52f1e19c835116252f162558609030235446724bc384862f0a29cc539031d2f0e0f68206838708ec0e1823e8e8b31e43a28c18978312943804bbd83da09146b94b95972a1d225dcc53503152e86257864c831314d40c44b9f833a08e213dc26d04f52e7623284008c9f12bc3274b9b857209f25ccc3df08b210ca5cbc4d50ca92e5637b84008347068c1514b918e9e2b5a5c6c6090c950aa611182a8970f12641d44b8199d6192a5b0c4ab0e8f18fc3a3864a85c30b8466b864c96bb126c1d446b38d66192a5adc1b118c92d6634686f896af1b4c39e4b55999a192a5a9c3e308992d362ae832c968f03cc0a846b38d6609f259ccccd0e012b6625586030c952b5e3018cd295a7046414a47478cde1d223a2c53903111d063a4866f0c851cc6343867c8e4b01043924729833a08da393c06319a108c603282308e4b039c0834719859605c229dc0671b05088e0328222876b14ec02283b48e1f14ec0228318887b022469e4439887a10e424e4707838609aa2e2c53d0bb20ec42e2470580d6347236ac5271a9516361c2858c8d4b05940318d5a8d470b1415b41a78ac2069a2fbc38100f917be2f083430add17166c88ca08b77352c680856e89e314e40c643f583ae00dc1fa441780b63702207c42906820c9a204c54f1ba50fee01b807c87eb14bc1dac18d058a062a1d6c53b03190e9e29d818a866301841984187806e061a192c03700f50c061d38495075909a62d685f4846308d42ad8d14844708d466f42119c061caa05cc3ed01d501562a0871d0e36341c6a485f907823282027c40f081100a6014805f009e01545698b9480ab013c014805f07f60cdc02a807b0012008c01c8033006a2e4c59c8b81071e036c5c78231173a346c2a280b917320dc45cb83f505fe1b5c6a483230422109c68b8b868173151439586d71a92328402b8b87017204c2108c0570e0902e614d8b9080ab013c6cc8028809f00a402f83fb066e013c1b88369039a15541b781a7043a370c0698e0d1b9201ec5aa8b5316ae015459f8023076615141db83f50dc21b8c683872705fe378c1e984f0809f00a402f80b90392370c38380b90052017c0e48dc3009e014c1d9831b07f60cdc2a08ca10dc2341c069807b004600e41b98b530a3a365205cc0b919e5071627186790e1504ce2f085d9184902e60278053076600a402f83fb066e071405c836d1b861d0205cc029009e0c6c1fd837300721702027c02900be0fec0278367017207246e18e0681730fec02783671859013e014804f0392017c1fd80b900f5013e0278c2c817300e456983728163105c18c405580be08c46e18b5c809f00a402f8ad280530fec19b80550052013c5c68b8f01722e546fa854d01b62ce46fb8b8701622e5c1b8836d17322e4c0db85e11b6a1c6c0678d491b3e35ea058c04f00aa00a45c780db167237dc5c38b8d07f602e45ca854d1bea0cdc21483270dce1a9c5c880b1048e09a205ccb8f066e0da4030836317322e4c2a181b70bc21ca46da404f8052362c06b83fb009e0dbc1b88337026637ec3708d07005201541088c1f18362fa470681370066370c5df8c19001e00440aa8dbb020e04241c5828507de309c29282fc809f035c1fd8337026637ec37386a70dc215340ba805307660c6c176802900aa30841088e05183238340198dc3001e088c60f804f06da306c28e856b064a0e2c6dd8bbf005e038433280b904d336740cd422398420c6c22b83730c7218ec6148c270c2e372a10fc4df02dd08466fb8e0c826700a402a8e0f00c2370c70640858a5215f2014c05507f60cdc0148b8d04462e546fa854d010a2e5c1b8836d17322e4c5c882b5042204cc10f8d1b04d236f45c0802f0bf21b5c0678dcc84d32e1c59c8e1b085a194c5d04133871e04cc59c4211856e15346fb8b390dbe0e3c10885eb1a3502161fd8223172a0cdc5c8808506de2e4c1348b87026e36f45c0408597222e6431c808517421a945c3422386ce0da40308b97173218e46858ba0843f2e44108c51d195e1b9c19286a7043d04ce1c5838d026608445cd421f8ad602c66ce8198810b2e4431c8daf174100a602a83fb010a0dc43a383fb010a0dbc1b4837100aa0cdc0148c47187a37ec3708d0701a6) (ReplayFast.packedGroup 6 0x3465d78b1501a22dca007c00f1b5506261d381890c320c02760c687199a314461c808f1d8139be23181171cde314a761ced51d8628d276ac6051da93b8614f82b099e30b4c6784cf780b633da76fc0331abd3abe0038eae9dbb001c00280c89b53339c6d4849c9db705f44a84ed99cb601ea0cdc28b0335237e07988de9daf136c6c64ed58c0628aa103c68b18a507be2cd8ece812707bc04982069da7166c66c4dd982ca113a0cac1751bb20652768c61b0c7d339607c8ce48cc307b43304ecf8c0a1922722c26d1c890b0e161827c840b1aa4330827704093b366e58b469d9739046058296852709b41698e4118160a4a5fbc01900262fda764c08b07113b1e00b801101953b163038ce49d87181c5644ec18b1e086a703c4631c0d3afe09a8b069d7b09745cf4ebb8c1212ac07c86b29bd309246f448df81f2237a67ece9919fa2e3275ccb5b168d3ade0bb817903c53ad60c180a904353ace1dc88669d5b1a2c756453983c614e40f44eb1817a103a757c00501953ab63648c5c9cdb39b43444eab849e0ba229cc0370a711ad674d8e9c85871a0435a41f783ee0b0a615c53118553aa6341873d0c813a9e295857d0a0e184a752c52f04353a8e079814e9d43163c1804e9f9d06126c6a24e9b8d1a1d3c67a4cf19d3633c274ec4b3168d3a6e60582de9d3312b407d81509d2f00d40834e95853233f468d43ad89f6184a022c04507593a4e004801100f50606259818118a13a4617c82f30831364e2e78d928e6b0ba430d87350d99042600281089d1f0f9424e4e8d862604146864e8b89760eac24d84209d130cdc36a4e878ad62b6423586030e8138260508e0883f307e43244e7d9cfa2642282c50d0a0a18ca742c47507c63a0e1838d0c9d0314c42da4e7f8b9a08ea35fc6bf0e7939f6126895099c301a411e474b84a6166c670874b0c9139ee63b8c1904022d925fbc0c917ed39e61f1847509760c1c20c4e77824604740104ca79932329a2adc23b046e156c0d44d31897634c2574cdc30066003c0564ae195c203545744e7588d62b1a739cda100f92b4e3108ad29ce30fac24e4d0f8322343a737c6931cdb19fc0a04df79bee384a735c84f10a60082104c64f0e960822734c06b026137d66fa8e6913a9082604d85a1041139a612482451321399e0398144840707b41014e6580b601ea731c4db02d1398666b8cd2874712ec1d1413f8cfe04fa5c8c0f51721397e26d812702d1060634681809caf03645754e5189ba339a676c54f1ca12d6e67682e28e631cc40a240af9b8600cc0574b0f9cae30845ad8b0e9caf395c0dc81bf180d397633f814498cb12b46324e5b80b6017c11b4e59837231d249ec93d12a2091c4ea4e5795f606cc5814e559b9200d400881089ca7136c0928168838307040da8c6a9c9f01d423881429c5f023c7274b3b896638ba0c0c74f03012ba657480d916752b8657480d315c139462a886549b4301746d04b9199b61a345c84e4f8ce631421f8c05b07e1393602e8130860701741814e4b847608dc2ad805f035102be00780ae9ac307ac0f1805f1ac139262c783a89afb35f437e4e478b9a382c6e64e45822a0a52721c4af07261932720c2d305c51c4626e87109c7f18bc32a45d18ba21952715c5ad04352f0e5e186a91c5537a66f482989c17174411c855f1b291c463888e0b1b2938f63458d969c77186c6ca4e398d1638de16b8d969c6b0cac2284e338d9e0b7a718c687049e38aa717c64d1c5b33f46284b8789222e1a6fdc1490d161ab46fd86c09c571b2c1724e17899e385a16ec2dd02c5389e2598e2702a138160628e0496c3180c2358b609c5301940654e2799fa334a712c5ff0c95388e1838bee96d3168404d8b689c4304c40b44e1f8196384a0aec68f02b9366625d8d989c370b5c61d8c529c2f38441724e15860e0c02708c68f02c5383e16a82d711ed1c460d5871100ca384a705c2310e2201a40b44e0782320502702c0c30041380e3e387cb0a2937fe34086d09bfb12ec1838d25083137ee114828d02b937de05b80de986f12cc61b8d1494e3299c1e08a709b1718b46c5419f833e031411e493584aa093c49a4dcd8472373411d4ddd86ee37741bd4df58492093c4b74dbb85aa36ea6f8c2c702e137ae3658ccd15b1379e1698dd399de2b62697c2d71a5d373603281a89b9733b41744dbd849e1c526ddc2d3139d1a7627f84fb0c6516c62d8869c9b6b1bf47094dad8d1e0b7a18cc03f063136ae00b8130927b0954124893c8d331a640b94da98bf614526d0c05b1c25367e26e816e9b3b0df41b980611a11366e05581709b330c1c1d14d97817a13440b14d9589ba19526c9c5d10a2936461248d409b17189c28a4d8788c6050a680c5a11a0136061698cee9ae71b4c1714d6d99a603b42ff841e9ab317342bc82610be9354e34382989a7b04540ae4d338b9e1632697c0bd02c51c563278d730e9e0aec38a4d298e9e1b4c1744d2589360e8a68dc5991741345e12a82e89a2b12cc5e44d0f8b7a08aa685c703096633f45e44d018136081a679c22d0d5a1b2202ac33900a92e762508b9c8b8b0d0c2e245ef8a8217ba108c34f042130fe1a18e1a9827013461f440f899e304a0a5c057081d038e0a580e287070bbc1c146d580621b525c6c4ab1719326664c86350c72327a058c53701610e9e02283a68667)))) (q (q (ReplayFast.packedGroup 6 0x31840d98c74801b0bcc276800c868f0b5c78142f385e60f641a342f798ca03d439842f38cae0bcc25283c910e50bce30c82f30982394417b84d9079211b2179c61907460f4442c82f30f1e394425f884708ca2b643a686f306bd0bce17984cb090212fc42384650cda2b62240cce709b2386c426446d85e61e5443182d7079b3c0477d43c39e0220c21ddcb390e150e8e25284a310b10bde2608ce685e70f24409400d8746195c00641d79d322d64200400d801a20ca00ac1450cfe1b34171400d8776208444883a3002a0bdc179800d0eee0ef424f84af10a616b40eb43bd8c0a1c04359874f057235ca1ddc8210f96093c448817102de1c5442984c11ca10e8e445882107461a3c27043a39a261ddc32f83a3098a13743ce8d2f10d10be666b8c14802b03b417c801486ab2d5c32142f9906603b4280851105e60be413980f910f212fc21086131b3e0e8a00ac77706aa03cc3fb801505e60be430684bd08410eae3018b808747130c673435f89c61324422435581ea21e21a4c1c903510d1e1e4886c83af02ac1d5418d83ae063219fcbfb19010cee269844c802b005444842f58a463c420eac1fd188901fe19f834906be0d54659401f89b2127200dc33b068e2c8a00ac4ed001b00341d1845708da0ef2006c07f035a0e8c19b85090a020bd4006835116760ce41a78733165615ec20485d50be617b45978b0b165a148400a8b01006207f40bf85b10b45005617a8351069e0ce459581d5178d00361d1833705ea0bcc00a800d19660d742488b1e801b0bd4179801507460cdc2848501001a15ec58f85f301ba31f200ac3a306860d1419b82f3002a12445914015874620ac1a283370966142428082f30af610242f6800d164e0ec400a808f18a21a1c3858869066e0f3427184c519ce211425d8480802b0bcc592830115ca0e4c422400d8a020cdc284857b0bda00541798dc10602003442283cd10d1003600f8015001a006c1dd83c31cd520ae1a282f30e662c8203fc3a3066e0054006807f074620ac19b85090a020bd441a8339069e15fc5954835866e142428082f505e62c7c1a1857f164520ae1d183370a12140417a82f306a20d141ae857f19651cce19b849089c3096c1744491802a003403e43bd8966191c280851105e620cc6f88cfd0e02184c43c874d083e19cc0768cda87470e8c24883bd172220aa1dec3bd09222e443994491877a2e4424884ed10f1124624883bd08f213843a6867305311386259870110650ef62488457096620e41de88350e16138423a8b9110bd20e624884b311061c2c5c888389107333461c82f30d0e3144047858f06020f24422483988ae138c27084c908ea217a415c49108f23a84423473390f2214c25d8bec89c320e4271449189da0bcc17a837309c220ac399867d0ac60dd40378b9110f2354c0768cdb027a0514346811108c61d3c4418cd3181e17fc2488e909aa70bd417982f9083e106c2ff84910c7a190c30d84630896220a419cdf10fed20ae1798687199a20d46288c39011e163c180885309db13a42768ce689c30bcc27088330e161a1c666882b106a314461c808f0b1e0c04668884689c30bcc17a83730ac60dd417c84c509c220e4607844b0222186c0378ea9028520e626484c710c520d63438ccd1c863142419c4b3106311bc271482b8d0e33346b68cda8747354c41c883509663c64385883109920ef4271882b0746119c4194f1985e61a1c6668c511872023c721858f060220aa59dc38f071a2cea6a9cd5310563a8625b8bec9aa720d414c868d0e9e334c2ff8d5315b220ca6a9c2f305f23c2a41ac4571d4220ac41a82990d0e1c2c62c84ef107120d622b8ea110563c6425988351e3620e42718d530e153c6678e88351e363c6278ec4cd10613c6e2398b9110653a867508bed096e3c6641c84c910613a8625982f317da12dc41c8ea109c52fb617b82f317da0e942c78c87811e2cea1d1c2f705e60be425d841907460e942ff858f011e06025fdcc87085a2fea328c5310ca235a22f7c51f037a17ba78bc0311bc53c566778c3880bf017c03d4e5582aa3952789c053076636da788c1fd02fd3c3e07a8e6d18c93c363438cda87e70fcc58d4f0b896a1062784c17d1831125624d849508313c1e2698b529e0b12ec20c410980220422667c4b508e6333a750c70b0d0e33346288c39011e3a82781c25105c93c066b987129dff09442cd82e09dfb154c1964efb898e11742714b95971a18245ca4ef9861e03fc0104ef796420d3c5984ef596b6054a779c2d718a5182e30585fc85bb02ec16e4ef181ae2b8256fc0dd01b62b7a18cc39f06313bbe06b80dd15d93bae19f8b211dd62cc2776c49b092a1072497c37705e60c2428a40ff87ce03fa1abc075028507060e0892e867f0d5c65b833f19753bae19e8b2886af0d2c1ab8cb0862f14b418b4ee9823230163108c049dcf2b8c06d8b068f4f1e9c12787a88383070477381b716093b9e0e08b1683c305dc0f04ee5849e09243d84ee38a06143c2dc4ed585ae0b9272cc3e90c4a113a0f0c17903c10c6629983189c23189c1524dab85ae3842618cd8b0ca906fe6188dab036606fc5824dab95fa06e46044c31986231ac0d88b168a6f14dc308492f98c23964583461989be05c21d3c3a70c32091c12289308c3325a41268938874f093c1248255125d) (q (ReplayFast.packedGroup 6 0x360432547478956180c22c87468f0f3334712476d8996058217cc2f90e011d9e6828efa8ecb220c15c8eba8eb7129432547279cc20b8a308c4630c4218fa306c2cf02e1078638587130d0e1b4c17182d503c21f4210bc179024e085a293c4e309921da2251c2d705a61e1a1fbc4cb08de129427143578ff603e443f427581da333a0f0cbf50eb5043e08784c90fd106060f0827505020602148c097029d0896233872683030604164827483ef18fc5ab82e8830307dc0c08275044a142c005851300320fdc14887cf100e093c1ab8171015a1df404b8b6708e618cc443862116d90d5e16382748523060413a822505221ed412782e90d961a1c68a82c70ebd0a460c0822504ea0fdc13a82c703023904366867f0d96333434382d303ee05e4005801302ee00640b880ad0946093c3278d150ece20ac03e876503ca01d41ab856305222c0a251c00b003202b43ac80990f7620ac3dc83c50f790fde16383150f6a1f3c6f387be862b093c6e584a283ef060413a822503ee37c418a83f7049e0ba436586870cba0b1c251c4a318b61d7c6f3877c87ef09d40fb8315030237c43e682e90d961a1c32c87cd0a1e140c005851302ee006430885b5058e02b443c885f07ee128e3b68d1510fd0c5623587be851f0dd40ef837283ef09d40fb8df0851b12945c041f788ae060413a800b003212d41468eed083e333c16382c903ee0a3c056824f062a0c1c7718b6908c6212218ac50f0a0605e4005801302ee01f418a84a303c90a3e2318886851b09d414181e083ef118c3e1418183c209d411287b70f6220740fb845708d6118c2388815103220241f18281199e3a0c2ff860d1016209c163809b0b4206043b041f785021ff43d8881d0f6e05e400581770032149c40a87d302d602b43b08147012e03d47878c5b167e2d0456a8b43051e0a3433981f68fa70b1c0b645278f622074009801d0506333c09884ef0a4d1ec626f8df08a4f1ff428585130c663ba440c4275844a0ac40f0422583c2140c0bc8513055a149c3db87e10f620b3c41386130c0a08943e9823904ea214c2e687cc90a705dc0ac887884eb143c2818c16844b1914167850f0a0605e40bb824503da319c6138adb02b2055c572887917ae19242da85e504ea1d0c64582250d811ec63f087b70016007400c8171015a1d84083809701e62d0c3e6865d05a1149e0f082ad0a4e214c59787b105d21b3433f897d02e21964168497d8a06004c2898177003205ac16781590c26197c0658e1302220a7c6ca85e500fe01bc43c8a3f08de050a43ccae51911217e5df8b4304022f523f5c87912fa1faa3d8c52710a61ec416a82df0d9a19fc3658ccd0f66217c32b865b0f9e2f043e3485f8026006442f829f1c3d217e0bc82ab0222049c3e184630282217c248c2cf09212cbe0f082ad0a4e05e4394823902ca2cb632982aa90a705e477287cd0b9a08e2293c52717ee3b92293c16d0a06144c16786130a4e0b5c16f86c910a605b416785030a26184c29382d705be1b24345815905ae365c3f482d71b2e05dc437860515ca3362293c2cf02ee1e043c287a50c0a0ba43658ccd02b22b94324429185222c920f0cb2d03c23adc0bc800b002605dc03e857906e20dbc1b487cd18de31c460c8c6118e6149c2a6805908d6118c7008f16965b078400580131ba11116222847e964f179c6ca4b2585c62d5c32047cd8f9a208c12987b6960318143ef4af5880e36ca579c6050f092b96572820103fe309a572cb5f03fa2daa570cadf0ff6181c43f4adf8c0a180c3f545bb869e16ea0fdcc3318ee07ec5bb4a55960e06c46304a3f8fe61814446497d81e61db23e6c24f04b61f32482c15b02d9224603e81e4911709b475d488399de2e3243cc0f501f21d72439c873068a0d445ee487395ea0ce4579486d9d5a365a434c6c9090636fa085c10b05d1218e3d986050f9d217e3d980f30eb121666d582e890a70b5c3458d970f7921362e68654908f0674152407f95c23bc456f401b80fe3bac1a6801b163d2116284872f0a9e0dca41cce6d19b5058661d8160905712d418386b708f2126c20d40998962026477a46798c8a12ac33c42dd85ae09246d682dc8d1f293c34783c914a91a3e51f816b120a0b5c41540c18d1e030241ac2431a8120ce3038400906318ac31285088217042c271482b982a1b2471e8a4e9043025c71881529027090417447f781da3c323e5c4b31d711e763438ccd19b6338c325479596b631920ebc6050e8d03ee25680fb03ad1e3e01281b1009631040cc46ef86860f6c3778db6801b021c01d800c8eef093c6e58bc88e6f03cc6e5814e8e67019c197472f8b0e156428447278942138a2e1c30b014e0e922abc4d30b8514362ab86d7019e3524624850d0e5d003600687268e6300346184715801a3be2359c00d1ced1abe0068d928cdb003470245b1801a362a2d1c00d17e5148e0068c108a2b00346884511801a355a284c00d0a29008600680208a030b543578e32831b00dc0c644ed89562e52261c0e50e6d12f625e84c312ea16644bd44c38b42166c50e44bd943e25f42ce8a36893f14a424f44a38752127e2f685b4892305ac32f448187c611cc20c446d96260d0c58b4465801a38446c943a39c3a06ce0d981bd035e31aa1afc34306ba2c7a179c4ab07be03e45ca41b5981230640da8afc8367) (ReplayFast.packedGroup 6 0x6066cc849b1d0500760c0801d02e1060600c81c30596060200ec3150032070c0c082c50039070e3d481c3062a129c3d641c38efe1ea416b828705ca1b243458d970f5503060608d40813b101c23e4019813a196c0b881790032027400985f304be09840058177058e01ec15b81bf0fa1027604e810f862a197a04ec31503860b2c04e8823058a0c54165809d104e1d8474a880b09de043c67e8605102a389c10780ed07ae3a7c40441c389de0c54281851305a205ac163861302ae070c41387a51c36221c667835715c221fc2358be083870c5416885030a26055c0ac82c70c2605ac135850f0b6a0a240e188230f3e1fe470d8765110a333c43d42898f6e1e043d98e1b0eca1d7c3e141c38a06144c18a86130032090400580130b360a241fc82b10696070c3f0860516fe036459b41c38b3605e43df87bb0906044466482ab016e194c0e1434b8f121e141748cd703dd0a262cd85030a26184c1a5828915e632b21a5c7e10c0a32b2144c59b02f20b5c3dd83471dfe044436486cb09060a8c3458ccd05121922173c0bd09a22162168c09d0ec21edc4118d0b104d0576173811502b90a265798d431601007600e81e1859605b200ec4a702d6209c3f086b50ec1006600c801d05961d5c3b0401d8a4e006600e82890032007425184cb07920b743ea401d84ce006432d87991039006600c801d04ce196c40e401d851200661a5831503c2090425387db1a821b2435687c703da0b546f882670026006406586151c2608b416885bd003a3b846ca44a782d602720f0c1e102d622321a5c31506960f24437434b84820c5426f834b04ce17c425283c90faa1ef416a8bbd1702142c1ea882d1c2a180c42d434b801600641a544a38f12099c3c883c90cb61e6200ec31504821fa40098179003a128c15282a30c5e04b2251c4a3094d1e663ed879910ca134416e47e9862a090428180130a2600640b582c70196184c3f48615147e2eca3f4c4a507921f543f487df85aa1dce3028b808a1721041e4850a894f0b9436484a70fbe21bc3ea87ff0f221ef432281ed0ee51f7e17286c90d16365c1e4865b0f31142e287850b0a06144c44687db1c062ef442747d184d6196c3d6c7ad07921eaa3e7cdeb05c906d61f18473089d06be0bc8177036a06bc52a47cd894a075a3a0c6050e8207ba098c009000a04c23dfc2511a5219323ddc2d71e0621a477f47b58436011418047a797b204d458a477184861dc20d7c241035d170e26085c28f0700d437e455788e6155a240c4b50901130e01d84c28efb0d0c78947798a5635a2347c68f11710636297818c8b1b169c2c6477385b237ea3b8c2d517851db61288ed28ed30b6c722475985ae31723a9c3e708351c9e78084e2850f1c9c14387530eaf0b3441382c50d6a1f823a9c727050e0b2c3b04727850e149e1668527029a02740b84527862a0b2c293463389a205820ddc50b0a0615f20d7c17902ee06d40d781bb160918563ed80bf10c9129e25380bf017a1e0a253c7d501761e421a5c15901590a1e1208181050d0c5632c860c85130f2440742878f4e095412687b684670a141584217894a0b820f0c09d1119043e3f0809d0fe61fec29384a703c21f7c169828908de043a0f0c2870a4e02743f987fb046605dc23782b7042e1fbc1688c590e16078412e8ec0850f149c04e87f30ff608cc0bc81770546049c23787ef18b20b4438587131d821b4c4094233813a1fcc29387fb04662bcc16b84a7051211bc30a4233894e1d6c3a6874f0de61b4c77d8e410fde1f7c10b83f70f09027627782330a4e0c5404e82870c6605e41a581770e4e1ed43b6865b10091c9e1698e410eb21c9a319c09d0466149c281800b003a144c3a94287813a08cc29385030016007428982c50ea502762938233062a0a1c0bc82c50f9e0274403834b8c5e0a92143c503001600742898613020e1fec66780f315c22f6a04ec2330eae0c5426985270a16004c720809d0f2a1b3442b887f0cfe12dc1f1849d050e348441e8b53089611c4088861b164a050c1a58c92862b08cc29385030016007428983150c26041c66787690c650c5618a816c8c671d5c3ca887e862b149c119865b042e0a0416282830c661f3c66783148ebf333c3df475785ae0b4c3d28217100d09d62ff82748ea7184c0838ccf0ed118ce16282810506333c319876d17221efa319cb9110f50a26259824102ee0b8c3938f151dea1b2c0ff8ec110c508ce293875f0d6a196c11982c50ff21ad41e587e88467149c3af87530cb612cc2858013003a144c0bb82d10f9a0ba43658687199a336c628864b01da17fc144875704d6099c1568633026236541198e128eaf1f34285850302f2002c0098177030215f403d8b0f0ead1d4e32d875309661dc43a7864b15e60b5c70d8eb90fdd1dc6369868d182a336c07987848ea70b143a982d70f3e1e043b6c2511a521c0a3a9c4b305c61b2c66687531c361e7c77f87808ed32b7c3f58e268ebf196c44983cb10dd1d7615688468eb317fc36587f705111d4e3e1870311091b462598776850f002c00e83071d06125414381068a4f149c32d877907961da2293c77d0ee6129429387711df61c2c3898ccd0da61c04174875d058a093c3ac45278ee605e4293875f042e18bc3a982ab05ae04443b645278efa1dcc23784a51c821b4437985268f73))) (q (ReplayFast.packedGroup 6 0xb6616c8cd48ecf0f245374763815638aa3b0c3c9157d1d7e12482d503da33cc62e475782f236523aace9b168d1c9e39388d88ea3093478447318d6a28c2394c30708fe3bb2393cabd1a1626b238fc46f0f990fde1e483f68dd31c0451146718e52192a319cacd07962aea1fbc3d915790eee25283bb07ed188e07c88328c2b2b646828224878f03f474143358aba0cd2177c46505dd058e0b1814d078d0cd668483350b47019c70944f78c4e1952279c3e90bf90bb66ca83e309ba0bb2170c62f10990af616a8de882c70b840b182bd0c2a0af417081630c460af417084d90eea12fc1f1849d02c6115c27b879b09e618bc24c8867022213440b0881e89e713dc17082bd0f36207c401811505b613ca27bc2bd05c2058c238883709b21dd425f83e3093a13dc27a83870b4513de0b18457057a0b843ba84d908e220dc25f83e3093a1014709832b0116219c00e8e2309ed188e23188808c2b11ac43b45a38b46219a2d8c2d710d9168e17084f78782214224ac671077105de26d817702d1028605080a700250e9624a83a489eb12fc0928177003a16c2217ce13080a019c04581af01950bc62cd87be857b11bc0b141c5897e0f8c0e24163878e0af4170816305e2223c1708657085e2222279c63310cd0bc61e382bd02c60b3c17842ef89b20f8c0bb8d9505db05a476b845508ea14ea0e2c4750839058e0b1881b05c2220417682c70fe1058e0b181c5079220420e2c1630c2a071426482ef0d9633343ad85ff07a20f54421885d1cf220ba177c4d90c8e39046c882ef0c5e2002177c2e10cbe21343eb42ed894a13dc27a84f30c0a075c38087b90c460f643a4874f0dd219bc369871f0c86345c1ea856e82c7191c17084d9103e168c241886702c61e6c6f887f50c0a0bb47208d9105d2200c3ee825b0c5e213444442ed85c20bb417786c90d9a1bac337863f0c36365432f85bd0b9a0ee405f87dc82c70b842d188670906058c40f46ff909a197a0b1c2d7017a058a2d1c4d905c2207c3238df10fea075c380861b0e9e1954369865f0b9a1bfa217c2e10796219a15ec2bd078f0b840b841c5894a071215ec42f057a0b1c3f183c710520afe25287670e010af615e84a5057e0bc61e48870857f195c2d142bd898e071617882ef0e4e0af415f81c48b470f641e4886a878f195c41283c7102110be17085a30f36207c39886c90dd61bb421784cd10cd10be17082f105da0bbc218842f0222186c7098d95016e16f4759473185c2345c17487af04b6093c44487c905c2390440186970dff36443ee46978b9a3af22d1c2e1099e168c37f8697081e02f4433440381f2100a397c3850031100e30384028e2b33b42bd4275999a1a1c66d827519a50b86170871505c21cbc32d883a8e5f0f141eb865b10d506d626981b48e2b0f5c1e5882e8d5f18142578b808ceb1b4c270466d85d237fc727401581f20052309c11919e116d66948cf48b630c3c5f743ff83b607641be42e185c2196432d85b5112903ee30380fa87fb1b4c33a82eb97360b7a170c3ff08ae11e4175861505c2184a175c47908ae0bac25983fd0e290ffe357866d07fe05ac2d843ff85d60b8432d87a104b60ba43658ccd15b2346c1ff87968cdb19b417584b317221c5635a87770fda0b143e046af8d5e0b8432d87a107961e4a357c16b0d5e16c632d85b10ef51abe357866d172221d2357c2eb0cda12cc0a3864505e20bbc23186150cb621f412d82e90d92123c266885c8cdb13b432d866c89db0c1c27685ff1bfa12542c78c871a89184e3b7816b0f2d0ffe1f182e10eaa1e343578e8285d71c543b182eb0cb220a425983ff102e196c41283d3101a184c183868d09da1d3c394c5ff0c9a163c6fe43ff88d60ff2175c7150ec60bac178845708f2205c25680f507fe1be43468cd10cb220a238ac2e102d61e2a1fec4b305d60bc456b860307f9184e2598c5102a2023c07680f50c250b8632c82e110520b5c32d889504b60ba4364868b1b2e21c2359c103199d1abe18384810bfe0554324858f1ae9058616b81608c27205c415880c85c31abc24184d1099e20440ad816d05ae196c6e9885d10d6218412d82e10c262e02170c25b05ca0b845c086cb0b3217fc666884b199e1c0408187e68d5f196c357882507962042357c4d509de0b5c35780bd1c36374c0b08111022a217443088010c5e3632357c2d702c730ec0b1466d8cda0f041e588548cdb210c1e9886a8c2b0bac178860309560ff456c46138bfe39e22dac3cb10e116c61e5876a8b470bc417681170861101626d8b528807100c24284048a6306bc0b445279502148e1e48a7484af095c1744515897e0074210451381e62d6c0a744ed8976389c66980ed0e9a38bc3a8446788ce2e34276874d091a1bcc112450f84ba1ca2285c235010e38a2284c1311b09140e6f88a12894f129c07980f91191129e45580f51421128e2988589003100360de81728017002c006447d80161cba232c00b10610fe6005884486af002c232434b80161cc2168c00b0e290a26005892e850f002c6d441c380161aca0ddc00b0d5d06be005866c82f3002c2d841778016168a010c00b0a45007600585148033002c28440138042002e0058013003a06b403d81af02ee0a1c0bc8019161e196c0dd41af835e00740d68df1056d06be0058013003a06b400c807b035d) (q (ReplayFast.packedGroup 6 0x126c210472982321884219442189761ca421042ef870a0bba389c31306220bba101c24304050a361468713051a1ec440887a112cd204614687b113961ec4146824f094a042c26489c48e27195c1ec83c913d50a363d8828d0cae0eae1ec83c9144d0a36124828d0e261b4c6a0428d8f62092416a8381094a3bec14683f687030f24514428d87020f24514828d0756203e1ea85ff144239e4507480d806635aa405c3c914a11b06316862700421cba0fcc26d0d9607e4358827a83f3191436486cb0d8233340fc480985ae12cc77f472f860234d4188872e840b081436548079dee20161a6835906b62c8a401c06b02591dd658d8bdb026a3002083c005020d0d56231877484af0d5412b45598ab23482400c3e3003d1fee1a581790ff51ffe18083a906261ff61c380128ff735740dd44f388ca13ca07dc3df08b203ea3c5c3df0f151fde2398b528ad70cb439985598ab21a5411e43558ad60d523f8c37d0aa60dd23c2cc6f071e2d923bfc26d05a639043bf86c887a31864163878507a11e6e252864c87a318641e8838107ee1fc4165879b098e129415f810b049e25d23f8ca01057e29aa18fc6551a1e0aaa0ebc31f0642075a085c46f021506360c6821a8f7f17fc3df47cd84b62b123c4c25512750b6608c862105b103f6076810101fa050408885308eff1ae4569475d8c361d721fdc1190dd10e063c2878908de0f443d0877f0ff6087c26d86190fe2213430d87f7049e07dc1c083c90bfe2a9c5248de70f9a2a7c1fd8a188ff7186416787f109be1fe6170865e8fef268c4d4898109920b4c3fa479b87922a9a307c4651099147e307841e889716642ce898682ef05dc22543fb82060712122c3fb0489116e221879a880711ac201400d8a3e0032179c45b05e5143602d8dc2867b0cf428645bb8a3a16ea1fcc58707f11fd625283c28fe3087c1e887850efe0f244f08aa705aa374c54f87c30fe11fce07a8a048fe31e841e4877f0f120f443d789a3049e0b943658687199a2f3c4678657154e2f043f7c2c71431091612289d704a625a2122c24b048a264a1fdc25b0492093c4b841e383c60fec0f447ed88ea36323e1c1270f851fae2a9844a8fd32e9c06a8b0c8fcf0c2c1bb47e39ace2fba3f0c57500311f7632984548fb7181c49347d78a523a923eac3290aa211423e8cba501a62d923e4c4d91c7d1f1e33f8e668f8718bc17647c187c6106c2fe807c883700e401a841a8bfb01740308b52802f0fa400b41778356113200bc6290bf9002600b80091d8e05da2fbc06500b607a204fc05b0bed0236009809f01191efe13680f304f91ef61e483d514b91eae3de87ab12111ef605e80bf11e11eee1b9803906f51ede2498d248f5b194c3d6477b8c1e1dea3dac3e3089601ac6c647b384b6092412a893e8f5f0b4c16a89cc8f5b163423242e189b20b823d5c0bb13a11ea618980a906011e6e220879a8f4b02a475a87b48f430b2c30c479f8af2098c32985f48bd717ac6ca479b9b2a14ec709478587b2195c3c2458b8b163b223ccc1290242004a3cbcd711416180c50247938bca3652393c6cb091a1bd4393479197de359c0e245a78b5e169c00c478d84c61d8a3c5c60308011e261ec878587920f44552478185aa374a233c0f908cd13c602284f108311dee1888f0487030f541e483d1150902963bd83810219027e04f80a48eff0f241e88a648ef70044002810c8eeb11bc73a476f9b963192319c30708f20dd21fbc3f70cb206021fbc1810cae0fda052c0a500250fde1fb86328c4711ac31143c787ce0f1a398ce131c12070a393c60701f22e72374c0730285132e30380f904f90656265819487070e0c36141d78cd21b0a0cac4c9123906060ca81810cb62b441e58abe82bb0b5c0ae41958dd2075c0c081950e4e093c17486c90d961a2c343876f1a2a226416b87308edf1c9c12782e90d921a2c32d876f12520b5c3ba476f8e4e093c17486c90d161b2c66682c70ede07bc71b88fc8edf07bc511476788f237f2393c65b11da26ec16b825b05ca1b243458d97135906560c086e903ae196c3b3816b0e4e3aac36586871a2a06523b3c65b135a0f2c4dd46e98302075c37481e08e6322646cb88d88dd30b1432d816b0ede0ba43658ccd0ece12cc37483cb0e611dd655e8d9712511dbe12d88e5058a1cc23b5c4ef1dd91d9e46c8195879623920b1c1630329000e0b180028d87058c36144f982c613e2331c1630cc519a60b186688ccb058c3324761848a07b468041d783ae196c0c043bd86e615746ce41d794fe0f2c537418182de075c5678a7d1be228bc0c0876111c612cc07983bc8ec329f4567865f1be228bc16589b9049e36f455582e90d9a19bc3b28ac709ba213430d83350c0a07dc31e84571896158c18383728303075c53e8df1145e2b3c4f882d504920b7c365868703023a74471418183ae2b3c53e816f0cbe27c455d80bf05aa37c4517824905be1b2c3b28ac70ec226e46de81ed0ebe2aac10285bd0b1e365430d860503ee115c62581810e5a38523b0cdf1145e1d9456383c1078a2aac54b82178b5a02ac70a4205999a19143268649091608120ebc76102e205bc3b383f70792085c25284dd109a186c23781d7058e288a10bc3d507a20f243b5824f13ce2a8454582d51b22085c365858f199a2b6455981591c291dae1e482cb1359) (ReplayFast.packedGroup 6 0x8448746378042299a315c02114bd189e01089788c33008450d4615804228aa2e8c021140d16ce0108a328b27008451a458b8042260a2a5c021137d148e01089ae8a4300844d2450f80422642283c021136913fe010896089c700844a244df80422522264c02112a1131e0108962898b008445244a58042232a250c02111a1125601088ae891300844ac43db80420f6a242c021158511be0108ac088cf008455a445d8042293222cc02112b510ce01089e2883b008445443d9804227c21eac02113d10efe01089d484bb0084556422f8042289210cc0211255084e0108a9a8407008454641e180422a1a0c2c0211425060e01089da82f300844ce40e794123054364868b1c6e289a05cc2751459013e23c841e807f3af401f825d0d2e067402780b90a1e078406181c3165902e60c1807902f1013e01f8ebd04ba1a5c027854f0fae15ea027c25d0406143c0ce804f042a337c448404f84ba00fc10d8d2b030a3af410182cb058a143c2c5819d02da05c40b380c3035e070c1558d690172020c073804f1e15080e2878ebd033a2cb40038005045d05e61ec821a817302e40dd403f859607d42878ebd058a0864109825d033a3b7c0f2841d007e158c047817904063b0436582e904b60efc35a8a1c877f1ad41e08a268407080c34386cb05d2096c55883c10f9905e60bc88d507a623a20bcc021077e162c302817907aa234c47384af0c960be43b287491136238433784d7096a190c24e846307c606021eac5990796233a1dfc8ad07a622c20bcc6490e9219bc321863d08c6186c0c082ab024e05b201fc03f11860f4c45e403f8cbe357c01d803f1dbe162c0ce83bf051613542e781bb02f20f5425a8e8e87ab12843cb85b707aa2f445f18af7179a2f94290854b0f1d0efe6af803b007e3b7c2bb853b086603cc43983be8867280c1e08a00877f298452e83bf14b5107675e82130a1e021c12e819d187a179c0f242039d46080a1ecc5b30a5207921eac0830f2e16dc5ef43d18c5617420ffc49502bd07ee12081fb03fa07fc5a843cd879a23ec3018900879b18143ed43c9994e17fc31b8c9919510f0e0108a708777008449a43ab900e20141ae8351196d0e0658380d916c90c7e06a8ba485c700844c88edb140d0b760108df4857f008473e429581ae0374575428d8042297c12489da84ef13644124243920e0f04484422588b2354427f421f80420b7417189e91c721b220c9c59b0b32262a049c5930125042e0618e08809734742fa40218f62064c010821f051a137402583f705c21e841e8822504861294426861b021613244fc8b61101e1ee2085c4a50fea042c16986aa8097090c2528efb044a008410f828d07a21c2c666879b0b1e1d6c2ff870d0cfe1c2437684c70c2a117421287a103261374426861b09be042c1278977009605c2121c1930042195c1c042258042204a0c9c7b10325080e50f82991165064e01083aa8203093c12d88ee80431864167802081fb096c12789b68097130407e8421093a0f741f38433022214c405383a88043008423384a50c320f4426f846f057e1c7c5e0861b0e9a1bcc27184c5099204040d883f70326012c16a87af0f8627920c9ca6d1a620bb441487bc82030084252846f17821d3437984e3099218143a4866f0c861d3c36983bb1212012c3dc82e905aa178447a8193123d00861e8861908de008410f852309be04040d887f90c36202c13682d31c821b2436586cd0d721ac433782950c7e04442ff84cb1c260314061824307c61c4c28a410182020f244f68ab90a0e0b546c887270785040600484d907a234c41c383c907aa2a44742847509ea0404217402187ee0894121821f0c32080c29183c907b22b1416589b307aa093c54882e908de0f441fb84c709ba137c0d8861b04ee138c24286c90d9a1bb433f866f0e5203f431f880b0bfe189c31684210042366213bc4c708de0f4426084df0e121c34376867f0cde03f431f85ff084212741ee83e70866044420e85310b8611fa101c21f0a4618641fb82250406090e1e48ab88407137423783d1079227b416a83cd1b220f64124848909161b243658ac507aa1ab435c8a9105b2085c40589b303da1984101831f0f26047409180a11c29080e121861b0d8207dc0478277040520a61c384f4904f302c72043579d7a06741ab47c78f8e1a22096c05d02591fce12f823889431fcc07980f911810cce640833318c5089626382250942181c6f68ce4879b0b541e648258ca6113a3ffca091c8227f2025c2e319ae2f02012c02500951ca623187288f1712ec3ff44ff89561e2a279c4ff09e5208e14689c68f2312fc3c846ff80ca1bfa40fc17d04f5204e3d88812903b0644149441d8976107420f83e7062614c2355c24f12e5080e41a86ab0405206e26c884d1ab2206a37fc423035215541bd469980c633822f4c2611cfd06c626e86fe834b17a411f4195834a0aaa0c9c4c903260b844814193898e0652025c04b03621a640c94289851211041be481b8ca6373240cc34519751fa677787e88927124c5ae4817849e24da305c1bb07ca194c30581ba88b7136c22d8d770aba3762389c3e30976007c1c2871283c71a540f1406b80d6204240ac3e31d19046e08d8c0482ef29a40bb4507894a128455c43ad8a0e0eb2146c7b1051a204e1e48a0290230cd439f8d948843))))) (q (q (q (ReplayFast.packedGroup 6 0x7840558179049e031c3fc87c30e89031e1098171077e07840558179049e37c40878657030a0fdc6258e1b03ee18f430d80c6877f0f04101421382e2043c32b8213077e07846de83d5859605e21dfc10f06921b040878657069205bc3e180c68693043c38f85030cae1d9410940c7989611fc1fb865f1b2a06c42f582031bf2060c14680bf067e031c5d3433382d6087a186c80710521252181c65915210a5e66e89d884e724345488a8f1012266210fc4a50cb623341e588c682ef0b5c2ea8cfb05ca1b243458e37133104ae095816387962432095ce1b07ed03c63ad865b14820f2c52240e7829a129c66d8a1680d3039c14d806909b204ac1e8834901e104ae26c80690e2205dc074812a81e3039c07884d903960f4420a821f02ca058c1bd837d089219542e782c5052e1444184807f1be205ac059423b861a182a0b1c1cb01ce0ccc181829b01e201a426c83d1043e059420a81630ca608ea0b1c2730a06196432d84d90caa360c2ab816286670cdc34a880a8607039c26c83d1043e059420a87e8852f0a0c279416382c60f2c2358a88843f1f4c0784163948a2a545308de71539044e1e58a8881e30a6c15840e79bb6044c0e580f106f6039c14d811102c604bc32c819102d6060410f8a39148e22d4259825b0eee16d44bf82c513ed087e31082970d76333441388bb14c61c0c67a8989058a27fa0b1c66105361d6c08881910c420a5c35e86cd09c218aa089c1cb01e20dec073829b032204440898a99148a188414b86bd0d9a29147208a608227072c078837b01ce0a6c0c881110cb619843ad86211d9618aa078c29b03920c0a073c1cb05360cdc40581c90a11038e089826f01e20f840714021877e039c3e6802105f2120c10f40e781ce0efc3ed879b0d6a10743028e410f72122c0fc82cb0fad039e07383bf0f861d9435540e78d6a1074302864707b2118c32f86bf0e9e1cf4324863f0c86186c30f861d0bd60f5416585190c8e197c2ea8605077e0f64325828b08c61ec416e87d701ce165433181630e3615bc19b831d08fe0cca35fc3bf0d6a107436982e905960b72325c79b0fb609b430886bf15a5116622c822f02fa148a306c0670e7d0eee41a80b884f709ec6748e40857f2e940b28bf8803f183400f421987760afa00fc819021e1c9c29382191be2164c3bf864b1be21c9c15884850a4e37c42c9826d1c821b2c35884cb0d2e0f8c41d81111c260bb40b884bf003e022c41e80c5003a1e441e28212907b384c24280091d5e10bc1e28475042520ee13685270d961ac426586970d9a19fc36486b905a63354727861b042617ac59381b108ea1ef41248c7a9033056c0b7480f837608e2151c1c30545202e407880b10322ca241ccd191a4120de0998c20906b18143038aca8c9f189c3278618902716dc40941fb83f639ea418c65f106220ce13085cd173d20c60b7865f1be2149c38c854b0b26131c0be82b70b9a20c40d882e10f5e06242428335186a0ec461648319b7a1f861e084848ce7098c67545478a8e379214ec0b901e619ca0f5c1e503d60a745dc45738ae61f82417cc2f17d604e457e482d99262ff409c8b128e53174429386f311161ca2102c2050c3106160c28605042510ce31b8249086520a607a86149027201463c420585aa07b410288348baf175c65585df1949175e2eb85d9194516be2d78812904b2094576835d176920961ad835915dd206640783431661204e1848d74901f202c1ac83411655202e1ae835b10311f662328b4c86bf1f641a7835e8fff32441c78b768fb31f641a8833916551f66591834519651f1e20f87f11a760df23a2c63d0c56060c060820284bb1f643e388d304ba05ac48b874518291f1e39184b30eee269c3cac6b50e9b0b1405c47458d921a2c71b8aa48ce702e407c88e084170f8c1f5810c82c3181460a816104161b2a318c9dd04922982280c5d105e61bca153c1c3054d0b061608501045910c64cc8a9103de283a1d7c3af086116ce16b8e168ac703cc3e38cda898b131445383cb1145131632d84c4897b0ab462f446f95f22ffc09d8bba8417120c5aa41e99aca11bc1e0825c814b397c00480a4837315140268ca0832b18c40ca40e7835a07d4139817d056e1d1205cc5b30172196451b40b98b66039c47f8795141212cc05c8a3108c6191c5c88a2d0ce627f415887ff05a61ee408c86210d9a3bd478a85ff10723b2c592867f011e163c07681910ac6050c03781b9128e07a40f3820b19d63a2c25e4673972228b425986470b661ddc4bd84ef0ce61b2c6c88d171392251c01f8a2709da0f1450a46738b6612d42598687199a1e740a982991872126c0478e49143902e607388ff0b6602e45168ad90e9a19cc6328794817316cc50480e711fe1f0c4fe82d302d602e4458479582d622c205cc5b31c821e5405c86ca8043008470748078042237a402c0211d85140e01085028ddf008437747f5804224f23edc0211b7516ae01085aa8fb300844de472380421c8a3e2c0210f891f5e010896e8f9b008447b47bd804227ca3d8c0210fb11ebe0108aae8f430084551479b8042273a3cbc02113f51e3e0108a4a8eb700845214729804228f2393c02114ad1c7e0108a928e1b0084554470b8042248a384c02114a51bce0108a768d5700844f7469780422b22330c021152d192e0108ace8c7b) (ReplayFast.packedGroup 6 0x3c411e8033035e0f9c23d40ad807616a42d284db0c1d00ee01d8095007601f40568008817f31e406e8b1a815b0ca419584db109a356469986251036111c6e185f31b660a2204ac4dd066a213201dc03b012a01f400480ad0cb617cc0b18ddc815b196c04a803b015a01f4004801f1be2191c159872d09ba17344268d3302e208642fa869d1ad2130463c8571050e108440240ad84be391a01dc095017e01f400480ad01a20c2c053803b06ea3a1423b801f1be2191c15985b7100a0c345ed40d1801215c406886a1024a06a40d2855a81a3002405684db0a620fac226847708ea007c6f886470566114c2db88050ee902fe03e8009015a136c0bc80f10fce0e5c1ce843f1ce214c2056c4db00661bf42868168812b01f46ac800880fb196c03e8df1056101f604a80d1015a031419b808100fa370401c8301023e02fc2f680db16ea0d0c5b8411f9a3a078a05fcc71067231ba04ac0d1015a059405f811f09de025208fc0c5066e20e205fc0ad02ce034419b801f1be2191c08f8199030a02fc296884d19da17b42bf8d330ae617ec6d9819f81ba036c5714199818a14ec68e856b1aee17d42ae83ad072a0e6c21c83c8823f0cdc0f0856b07a235da068c0d1066e02b46bb811f09b60f42068c261056a0cdc04080d0823f098419b8081015a031419782b501a317cc05fc0bf08d902b60688337023e066415882c51be2135c0b58169001e04c40568d4700fd0666068811f066e15ac0cc85cd1c26067c08881ca83330cdc04082b50331060e1da821a823f03441fb833704be098404082b5066e118403a8aeb162a11fc26b816b02d2003c09880ad03dd034619b818304c2020415a824109b6398c08f8125040605c40688209056a04441e280d504260cdc2b68471162e2c54382843b1b660782109c66d1299082603a8aea83df03540f740d189de17cc068882506b607ba101c33704c20204050807515d607be0698ae283c32f1c58883451919060e73181110306049419b855903970cdc0cc8dc10396075e06b80db1679072e5b280d3057d066614a818483070ac47318125066e15646f881830332072c2f3823c833313bc40541839cc6049419b818300fa37040e48039047a17941804183856a060a0c2cb07068a31c20c1c337010201d414a8b0682f30dec405800882ef082431b4163806614346da41538c32118c3028735036105463ff838d16dd04ae231833e82271274045816881e30ddc1af80088037006c00440e7886e123421a40c783da181423182d90c8618fc29f861b0c3a13e46ca86a70b7a08ac6b78051033103060eb8669077216fc36140bf86ba0d1464a4095905a0d041a28b148013002404a40bb83de18146a640958c56313c52e4009818e00240a980c08013030412d809505aa02ec17286cb199a087c66987cf0d0e31440478cdb01da30e400480bf02f2044a05fc09505aa030412d80bb05ca1b2c666821f0d0e33d43818299132e0b1450640bb801205ac06081630182096c17486c90d16025477983f70182175405d82cb017d02ee05d875f02ba16f43e480f0812b025400480e711e60ccc04a80c104b6031c4ef82e90d96333434387031d3a25ac16289c281cf030404a829681830254004812b0012196c00480e7012a18c40b580c081cf039c00480950257196c4ee40e78012196c16a80c7043e039c54e84b310420b144cf40c19222030454740958012196c095815b012a07d40a8864702ee087c68a86850d1638dc139417782560b5c04a8151001231743658ccd0b62191c32d81f5151e0b1c21841518256025400486590b622a42095c0950012196c095891104a2031c4898d0b043e0ba43658ccd03de0b1c47c412b80120ccc06380090cb6025409586d1153904ae06380951a16054a077c4d508e634c408f8125102a1ff2063c6590011025604a8009018e196c05f88ea818f031c165821e818f002432c865b012a031c488825b058a244c2598ecd11f1031e00486590cb6025416b80c7058a04ac073ca9d0f962852063c009182a1b2436580c70d1609d471b8302818f002436486cb0d16333471b830315b22a2205fc177133d025600484d7017e087c0a8865b0cb2060c04a82c5018e285c12d8e9505d21dbc50686cb14221a1c6668c5119b630e4669808f01da163c2ff8e8b1a660c443fd4095843e060c07881851c821b2c66686870d921bb40048659012a0fdc10f82c50d0e002450b827501cd02561628621142e283c3f28c5119b630e466984cd023203bc2318095012216442cb860103ae10da0c2c0090cb61d320c1c0090cb2196c0c186b51539060e12d80090cb23b34259815387962a420a8c00902a219644d041518012196c4cf80bf043e3a544cb8cfb05d21b2c0a8868719a2266a0a8c4b300121b2c3438ccd02a6054461c8cd3011e03b40bcc58f0bfe1dac69a40c78e9a267a05fc16b001305c428180c701e209b41698df11c821b2436586cd0d721ac433784cb0e3e05bc00480bf0c360b3c0d840bf84da2b4c33084d907a233540888e131aee101422b81850c7d002628180c701e209b41698df102e2390436486b915a619840b782030d961ac4265871f097e13641f1849d0d5a060c1468009017e05e430d8cd50222384c757842f08ae07dc0c2c2cf030905e66ca85bd1ade0f52063c1710692043c32b8213077e)) (q (ReplayFast.packedGroup 6 0x370c72a850d002200a46f884d30bf90186000800900a70a3c60c40098002307c004822b183901362698d30801337bc0308001183e154c61080091b9e306a021c00108c6307a000c4ef0001009e0998c2507621bba000c0530086306c1098001183a0d9c57d802705ca308428e804d0e3a341c39585f906462d3c1c583ef04260d9c57d834117d2110c23d404d80a601340008c1d05ca30840218c1b0a3a084c0368c29088218340998c250a7a0c9a036c2e51842010c60d851d009a084c29f83270c6a17542ef8c271a3e308a029c213000230741b38348809b084c0008c1d06ce010c17281ad161e049421181a700da043c1708d088003010c60d82e5063603c402680290002014c03d850d169d01ee00082e518420e3c03d8223026630941d880be80f70b94610872b0dae033c0008541180e0e8c02c83f11be208740cd82b280a7010c60d82e5063603c40268029000230842a084ff00a62d3c39582110dae175410180cf0446301c6d3833d0c4230a2029c04d0086306c172831b01e200a4286800180b60b9461085410a3a084c0d6807900a601ec38e871b1a0e033c3958b4f010e004c00085c5184a3b1c285821d032e301a000c72b169e00042fc838b1dbe0b2c6b1407b835a0b9461085410a3a084c19383cb063a016460381c91831014e2a0851d0dc21b946838721064e0f4c23d83ef05f9013602182e5063603c460d82131842109423a804d035a01dc03c805301c21b84683872b169e021c009866700f503862a0831f060600041e083cb0b7501ee1f5821305ca30842a0831b0a3a1b843728d070e420c9c10183d30bf200bc5df80e50fb9014e1728c210a8214741098b8f0efa38346f886e10dca114c6838721177e0c9c01783d30bf101361098475084a010c172831b01e230842a08c1b009a2e3c029877d187e1b843738b4f0d4e00cc02f8c0702ea01ec7498df100ba04345f48bbf183200bc07082b30cca0a2c272404d842610941728c210a8214345a7872b187e1b5c02c8d49180e0c0c11183b11849010e60c821306da2bec1b08c1d009a0b9461085410662109423a831f0dce1a9c1a28349069a079411a823103d60a6c1568be9026a2efc0218d370416199c22a434d85ca088c6038b0f1b4e0a2c6f882b286932bec06a8b8e868b084c1b68afb05ca11d408785f506320d0e06c8b4e8663084c1b68afb06c230741728c2108f6104c2088bbf184e04d428d8be906622bec0268c21035a079406a85c505362e3c1188c2486630b946108daf0661084e1a182e51842084c57d434385ca30841448237183630746a78d55184e0cc631a8c2885cb30641728d7915f50b96277810f0662307411e836b183617542bc80d5171e0d0c2f38c250762304c37186c505ca0e342f68c22868715142a68c250446301a084c15502110d066c48342866335fc5f4836506620d021a1c135177d0d0657d828d026a306c6d28bbe867f0cdc19f83410f1e37c416986190f960b2c2504341867e0cdc1a1843306810d0e323803f091209541a0c2cb094216d46f88618867f07a432b87ae866f148432d833704b90ce62b2861f0c810cde1e589a2866b33dc725433388c61ba2197c46301cd0ca6194865b0e150ca649283cb123508961128ad8849712d45f74185865206141258938865306144a9424793a6091c4a74327866e15ba17ec33705f90c8e19b8de285ff0cdc17f431f866e0c9a18ec33719410c0e19b832285cb0cdc1ed400986a6002216cc3cf00110a5e1e28008852b11c4004428d86a20022144c34f001109ce1ad800884a3117c004423d868a002211bc343001108ae1a08008843f0ce4004421386ba0022106c359001108262b480088217346408540bf868602fa101cda3106d07be22d873283c701442a341e18cb237c2083c4b30f39004600881068083010439284f083a30d3400441cb88d20022090c4b7093a135c69c407580ea002207fc12101fd005e00b8629016a12641c38798838f00ec0b641b9852a0c7c58341a98702037477341a583de395c59e418584aa06120ccc1991266093c4a54199849a09544c5418b970604dc5c4418584b2091c4eb41678faa2f2a0b1c46f0f4e04dc09c8af0824b15842aa80f0823f0eac1be80088217376c6ef823681d30c7400440d196de0c6c19c83b101a22b8c078802703721b8468386d51a960bfc5a8852507de03745bd8b65041a310a068c3b1067203442ec85dd16ea2d940e88b510daa1b5c6a483b7195e2cf40e38b6281a30ce41ed80bf0de22dd468386d507ea2d4205fc3db0dde1bc4000818a815b0f5c0044095892e0f9c710407d9a3220e42b58d771ca5012e6c1804a800b05c403e800909ba213434e801f0c8e37c46b482b1012a060408580ad000a0c2c2e181310936145405f40ad80fa002426e884d0d3a007c3238df11ad20ac404a85cd01a2384c0568da10d3217cc6ee40ad80fa002400f8647012a13746f882b1109a1a746b4810b01a2384c26085cd002603a4072849d084211ec73f823f0b8202b2068c10b030203140b281af017e0c1c1f38514817f11ec4028c97193e10a460040ad803e191c0bc8be70be60c1c40280be8077137403e800900760e7c05680d1109a17b41de40d1815a00ec1cf8399074216a42d2807d00120344143884c81a313bc2b885cb0be2213404a849d0abe) (q (ReplayFast.packedGroup 6 0x11741e0878e804300844114011881614da006c0db16e5002e017825500f605ac005865b0019002e0178073004601ec01782550052010c0b5800b118212cc1628755004d002e01680430052135c017800b0482004403e8033024e1fda019c2c502d609541fb8251052e22fc2b18a02802300bc03984b5005a05ac01486470016090423c80111cbe049c0da8033018a00d415b8dc9008200f44178481037a1de458b4011848200b4014804308f200bc12c825502160124025801109da0f0412e404b88f205ac35182c50096014c18787a90f760dd4057818c80a73b6431981a91abe06e2025c5ed0bca05e43dd805f0fe5012612a865b00b1010e014802f049a09544c7816b098a010c23c84ed03320f044c64043852e2632014c02f049a095402180290cba2652021c02f04b20954016800b0482196453d8a83058a29d4039816b118a282c079804900860a640a78a6b011e060c180404382d6231453a8a0b009203cc26b86890cfe051409e8457022205a406180430f520adc15382a3052a088c6fe877904d101262d68043878229aa017c02f0086012432c89548093010c32d825b008600bc32c8964808700bc10c82cd098d00f618783071abe06a201ac4b50fc6333a019c127032a397c06180c509b612d42398b5301fe35dc16881af020a2fba017c02f099200d40148033002100d632d84c880671ad41628940805f01ec12d865b005205ac3ca88a0805b010c32d87f4804711ac17b401182d6003644f82591185002e03d82b50016015c006804b0482392c72d8e651b9200e4162801104960abc0114011801a196c025805704820cd47058e4b1cca00e472d83250a1a086c04284ef1b39003632d8042801709040cf800b0fea00bc0b78e4703d1002e030819f010e00340258479001600b4019806701920594008403388f2021c1ba830f1abe05ac6ad8063002100b623c830706ea019c04380690195002e030804b001a11e425a819f010e00a4016830701520dd408f806700261d4c1f3800b1e0a04845f38dc7093100b6025800d08f20184019819e802336c40b1400d833e0034017803501ba00340258b15009200b4588811f0fe200f4030806d002234ec1f9404988d6014a016c39700960c2401680610dfe021c120803d002604841f6880e807b0184062816d0156015a01ac00d09de00be6cd8218805b02a405383a7038e00a2011c00d0716036c0258241005a0dc41b68367005e2dd45b7830116e2075c2f0854101a2399402d832516f2008c5a883f1046a06cc2dd402d81ae00d4286802d175d00d606d802d16e50036120800d08ae00b403081a90067362404e402d81ae036c01681d71cca00d45a28137169205946be402d8a1a370c02e81090315003606b80db009600b40068baf0a1a2dca006c0db06e20db41b3802f03ae2dbc5b88b751cca016c192851d004600d45a88b450bde1c74683869b064603e4006402f86ce0db41b880d70a1a00cc6e18bab175a2ec402f8049021215042f0851d17462e0c0db802f00aa0c9a016c0dd0096090403081a9162a3624578803d06d60d843878319162e2c4c57e8b19005a06f42f78d2d05e900f606e8061048206a46c48af100962c4401780b1162e03c42f0851d08462c140e08543064e16ec38e838d1a0e1a6c58c8323007a03e40b98afc8163037412081a900c2012c058815902e102c61b28b13010e11dc27384eb07ee1a8457c842d163a154434e850507120a1a025c0b1009602fe16c82970f4102c604080610096090415a81a9010e36c427782b5013b1a840b1404b809601ee38c82188097020412084b7009600a40218581056a018416581a9015205b426b807d035e05e407883971b6639c404e406d810e01a601d80c88097015c1208081058a0abc0d480ab0b5a1e94030804b02da135c03a80691625012e033804a80d308ac11b821f162a2c5c5888af5062d018612082b5037101664a6825914e5015e32d802880a7091c124878880871ecc0c240298052095412c824d132500a6014825304b624c2014c81712a5009e502825512850046008825b04aa257a008ca7904b2253a004c27303a22c22000c00915f6000460f813b177e04e45f48c1906860a042614009804e00a460c800900220dbc6108001183e18ec31c8c27185202c414f8bbf026e2fa2013c02918320024008836f1842000460f8027053e18e46144027801200441c58363183a0dbc6108be900ae009c000800900220d8c021865308a20fda014c00900220d8c60e8001183e014c5df813717d20dbc610854100521b9c3538c1900d2301c02c863918520ad432981ad184a065c0f1821d0e2e2e3a029cc19001200441b78c210002307c31d8639184e185c614402b82d637c2008c0090002307c60d801106d2308428e863b0c7230646138c291be61b1c5f48c070a8604dc5df82850ca2308c2ef802b035a0c9c38d80cf1af60a2c158402b8002307c004801106d2308431d8c270c7230a460c8df317d204dc6f08bbe8023307400885490a9a30a460386c7183100460008009183a306c60f8011169e00ac1c7806117d2014c0a5406198362d3c1c7802b0012000460f802900a71b84683846b05fd00a6021800906060c7c1d983b100b22e3c6128c07046a349a008c001001200cc0088be900a61bf2008c001183e018409b8bbf02aa) (ReplayFast.packedGroup 6 0x1f0c1fb8057005e1d7c0f685bd0b0a08a46ca8175006607d4010824905aa0b7c366866f0d96333436486b90d5a00a42cf80c70c9d00ce05b804700021f0c36080491d8e023c05080df1b4201d42bc8ddc805f015c0238171021e0b1c32b8021049202dc16a82df0d9a19bc3658ccd0d621b2437586ad0f860fdc01780e30066012401a87c50a96148c3808605099a118c24381f70c86186c30e85191b2a16f411682c1077207cc0f8827d064203dc0604035808e1f0c1fb800104c6085c055847f0d82012a019c02f00ae05c408782c70cae008412482d5006a0f041c88773006500be0238171021e0b1c313822f005e085c14b4057808e05c408782c70cae008412480b705aa0b7c3658ccd00ae01cc3268ecf095e189c01a8217052e08ba039c04702e2043c1638657004209243e183f70002152c1318463090a01cc1e0803480e717542d5821708fe320a02bc04704921754163875f0ee216f4047809b1b2a1b041028722804300843de404b82ca04aa023c02d021d00ee33e867f0d621b34175402d82de37c401681710cae20142db803b0ff2397c31787c9014a02dc2f585bd008e012c37985d101f22e342358bd70e92037472e404b80961d943c0882280971aac3af82cb0a0d011e29385930d2e1ef407c824917ad00ee0168df102e2195c2db8805000211ec1aa8c9f008e00ec29385930d2e20c407c87bd17c209240aa8c8516fa098c2f881cf0a96330c1008c56808f077c2bc8075166900ee1fb84dd1be200ec02386151ba61d1c16a861b109a208a023c3f705e600ec6f881710cae16dc402847b06aa327c000804908ce32fc0bc81d903a60f041d88c850e1a3314124824f0ec617344b6403b9be214041fb402d803e191c6f882b1100a16dc0258add005a37c400f86470e5100b6000801f0c8e2014016870908ce18541698e4104f60f040fc817b0e1a1e34283402d8eca379c3cb402b9a7e0024204400182d637c4015816b05960004135865704ca011c016803b0ff200ac01d80a702d617cc39880490a1a3772000c02b008e05541658189005a05ac00584c10002124432b8459056e015c5e9830717de012463883b3174a0afc2868ebe80af0adc40940478016011c02b82b70fa1015e01584c1005a0b2c0ab853500e5011e01584c1005a0b2c0ab80730a6a00ac01680570b860e140b584c10616055c1658189008e0fc416780730cbe16a42e687571c8d015e0158e65098200b4165815700e614d402b40738bb62e1c2498301061601ec132807302ca03ac0d7407382d2070c37e807280f70c041858b8700f601fc37e816880f70c041858e6500ad01ce15781a480af0adc0d4404589ba1272016c2cb005601d40408189005a0adc57e402d82d60a5c22c402b805600b40228e5f024e1f2431782b70551011602282b702d601ec03983f7005a002c31b803503ea01f402b8b0680fb01ec0b58619006a05f40fa83f70c6e0adc016800b030e306402bc265059e054c418404582d601ec15b810f00e600b4005807d05d21b3c33b8045010a36846e187850be2015a022c045013a2c1c2f585f30be206fc58c82a1072637da04ecda10db102165838b110be20e3458c407d82d60f0a03dc16b021e05ac03d8657098d01ee0b5848909c6132400584af05d2335c380402d82d6002c00f802d0992138c244807b09bd00b60b5802d017d01ee16986ae805b05ac03d8637001600b4011861905d21b2c358826d003e0b2c290817d103e09e42ff860901da0714386407b82d6002c011801f095e00bc1e182d30ee500b60b5807d055e002c1fb802d07861f6c16f86cd0cfe008c1fd802f0c26012430d84270bd631c2016c01f00160214016825f00f5021617486cd0cfe008c08c833280fb05ac0f4407b8a1e0b8c0bb406b815a01ea004c06b0aea15dc004807b85b20972004c57500d6043c296852b0aee13ec14b800900f637bc1968481156e072c03a809c80f700242968575021e15dc03d808503b6077403e8b10810b31f41158084813b13bc590408589de31fa03dc0090aee01ac2ba82970a5214b408783010a5e035c06e807b010a26c40fe8aff082e2e4a042c06b0aea14a42968577052e0c0404780ab059a236c5628c510d1a1d3c67a874c80f732d411584ef19710026294852d0aea01ac0878577052e0c0429784fb0a2e06b40e8828d043e002406b8085013a01ec6f784ef197902160428def1aee2b9a04ec08f071600c40fe81d513621a7c05582cd0db6236c56283051c5a2b5a042c4ef188d00262bb821f051a14b42ba806b0a5613ec042828d052e043c6f7832d09022adc04e81db09de002204ec09d0172181c58d409d85922b143018b1a810b02140ed81dd1625021658581df18e101f611e827309de32c203dc1d1051a13bc599406d89de320a035c5770159016e02d8aa70b3a26ca034c4ab05e1018608f80610601018e2358a6c80c31adc2c4849e80bf37e45a6865480b7166c2cc89a280b3097456285a11361015e3ff839302a101565508a9f044a2a9a004c00918fe0a34586405384a201d40a1404b8b6e0c34041880517b5012603585a31021010e360879280830e1424f403d89760e9201ac33f0c6d00ce32b8484805f08bc1e08618805b13240398b0705961744264850f030e1d42014c7e10f5d009e29086270a961f5c25787de8047)))) (q (q (ReplayFast.packedGroup 6 0x5c3528e351ab5005e013805300420c543e48edd019a018400b81ba80c30c2403f800100c1042e02b84ec815f13440ff40a780ae02ba02ec05d014d036e00780da816300dc0584059806e0162084c05302cd041e01b8ea680970dcc025403980722002082c065102903fe02b83c681ef015c74140f580723032079c037123d03c601b857c81df00dc55b40eb806e26c2071c03711b5038601b8ac481bf00dc36f40db806e1f1a06bc0570ce101ae01b806a81a319d43a740ab9cde118c08b80aa819f112c52c85a11309032620c804f07ce3a5a063c1d9044d01de183801d1a420eb46eb401380f201dc00940c587c6019403a82950412019c0028b30818700dc539408787ce021a060c00f009502fe01b826a8003000466540b7804e027a05ac53308f9016e0ef82b680870dd402140558baa015202cc05b00b102be11d851f0c1502ae0a082b905850286158816280cf0194033409d800a02ba04ac6070c0a2ae2048c021075101f618a807c81030f04050407d812202ac02a83c100fa2b1448f84af013a0b5c05a818105f2305404a80b90d961e1c04040b580aa0f04055807d123e386c04e40ab805a024603e809d00aa0f0446d82990d0e1b2c56282bd1b7a345c72089eb136202ac01f8a4e80fb0f4c02ac09d04ba0f2c035825b00fa015448a82d71daa1b243458c530302014c553825d04b63b5436486b905ae008c3e78a9f1002024400f87c90c3629243b487ee812302a408882c702c2286203ec25d07962a9c12d88cf00aa245416b8ed50d961a1c62880d30b66060403e87cf153d015612e83cb00d62a9c01688cf00aa12cc0a3825b0c8a0f2c41f82e917221b2436586cd153e1a1c666867f0cde00e403e8c511872334c08383f701b202442ef85970b2218041ee84630672361c32083830856123a02ac05700a62a7c07a8054815702ac1e083d312b902c65398a750b362632057c065023d029e0108d0d08360394009406780ce00e43e0404b814e012a021c043015e2c8410f8b28815f08f41468cb0815709741e589568153194c24c40a7841a08ac0e88cb2814b24241e5890a81430f2c12e409f804233e204ec09d04ba0f2c532409d87a60f04539400580ce001401a87ea8137019c72c409587820f4c5398ac51ba62ada025c04b196208dc65b404b843e0a2465d400180960002045c76700010186030800080db01b400040899e0e0002043c221000101360268000810b03bc00040818d66000203fc5af0001013e027800080fb09d4000407b90560002039c6b70001019e269800080cb11cc000405788f20002029c477000100e625a8000806f196c000402d82d60002013c4e90001008e25c8000804312dc000401f972e000200dc001096e153c2f18cc70ba5006600084d309720cec029849c801f13bc000400986f2006a003c633000100162c080090af500060b7810f003237c41588007005a05c40008005189611fc03a8b151ce6368437d8dc1007204c4165841f006e384a002c1710002043c01684bf003237c4158800709ba15e400f800f02ca00142f5884d1b2a06e438885c700ee313404a849d0712085c29c8420800b000400c85050d3a0084165800480430004010857904c61e7c10a8d6080431c440b28131001e00042bc84bf09ba063c0f38d6100ee17c40ac8095093a38541c4401f821e00b40b88019003e191c6f8800707ee384c05b80570186021c04580211a8a0f0c1658249004e0ba43af86cb0b7a1aa46ca87610046186c309861880af043c6f88019056205c4000805709ba019442680ca80cb05c41658df1021e006400382b10002015c065800580321a74282801f0c8e356400285b880af15e46d0806700ca17dc0f3867301e1001e6f880190562043c00f8647005a0f8c26d800708ea05c425f80571c260bb408984050f22019c00e405787c6136c25f849d02ca13d404481d70fa217ac0ab8790800f05c40ac8007021e00b41f184db1be200641588171000201d416580570d4207bc5f8807317720b7458385f303ce33ac0784073821e37c415882610351015e6f8801905620692003c1710002043c01684bf09b60f8c6f88019056239cc6d087c1000e00e41658515006e384c2f4844505ba17ac3e840379ce600dc0878019003e191c6f882b1013e09842e681b10472186c328819103f6143c31382930b15014e0338d228097022c04386b6808f092412d89f4808b03545db404384e608ac0e88b1e806b160400485828067044413b402f8e2a00242c0402985b634f200cc10f003205c441980008033011c0b8810f0032384c091811d00520284021878a805300647098111008e05c4163810f0cae00843e183f700020124014829f0542118c1e182d504920b7c366867f00a6050c2bc806f01e206e433981e68053011c3e183f708c636540878b270bd6011c0b887c3009200647098111058e195c01084bf0786092417486cd0cfe050c037807f0fd203c421e84070089006601483c3008e05c47578ec70f86012408784bf000213740178b270f2636542e485c70032357405a808b0196070c0d082aa80331cbc00c80a106223684078402f821e00a40b886570a4e011c16385d10c0a1f0c1fb84630c361b0431f80ab0e720b7433b80328053011c0b8810f058e195c010824905aa0b7c36786770d921ab405b8001035a) (q (ReplayFast.packedGroup 6 0x2614a8074800b00440a6816d001e015c004800501721ad418a800d01e2005c0058047018e00fa00bc009000a02e435a8315001a03c4008814d02da003c02b8ecd0962031c039400d812e093c39b4005862a00440a6816d001e015c00487c307ee118c00286cb0d0e0a64039830702160054078800d012e093c14880df01da2d9c57480da802b015c00d400d855a015c078824f052231cc076808b014e12f40ce8165047d001602b814d05d2093c00582ad000a042c16280b30019004600a801100e60a64346874f002e07840928ba1058a00da00bc009002202640394011802a05340b6800f00ae002418380111c821b3433f866f002e0fdc1f1804d020a02dc3bd82ee802f381c30880ed0bfe013a008c00f0216004200ac00f00ae002405c86b5002a0c1c00882d31c82144c365808f0d621efc01e4015801202e435a807305321a1c3658e4100230c54092400f80d6003c0a6816d0022005c00a8e19018200ac01a8d94802f05340b680110626008400ac049005e05e2008c3e3002202dc389401180ca01da004c009052e030a004c00902160052004c0730782030a002c2c501e100066ea890500020fdc00280091d621a4c6818691022e118c26881490796008c70d812107be0ebc33c400580020014004815b00220a5c01380ff100604b4003401187ee045c2318315001202f40ad8297004e00cc02b801b060e01ec02780f717161edc6ad80cd026e0a0c0d1400580020fdc004815b025e045c0028463001e046c1e58126800b056c097861b0ca6002400880e900ae00142318c028023002405e84d102be1a4c681832e800b0ec4004400180120004002808080030074000801700320b2c00840198f9216f40078009017a056c14b8027003236e4030831b011a0dfc0548111015d00662358b8501f2009200bc01d001213440938d43022a1a443498ccd0cfe0c5400482cb002211ac0a180dd05ce2b640364011801204842d8811e80030074004815b062a0a5c0138053002e049c35081150136006424d804500020b1c008814b05623002022c6a102b63b7469c82c7021a028200ec3cb00110016032803902b60e1c00283071cf23a146dc801d02060c043288138800b0c541f18065000900ce0ad8db901da045c2318033001e103c5a5869301b204fa019c00f1b72034c5a54025858e02e2011ce1b002b0c540364009920a009400a864702b6008c07580c30eb236f470d82d71ba61b2c03983f701de33341f1806500520016002805f0011008e0138905004a0054323815b006601141f18023014901160198045002a191c01280b1131a0fdc231805914061d0430280ab0412018c076808f00f5018e324874b0e860aec1034033804a01144c68253002a191c058815b00c629b456c86031d0e1d0c3a4894d0dda19bc033803307ee133c08b8611178a2e6451d875d140500ce00a8025131a29b456c87490dee19fc255806300b2280c05d80f90c4602b430d814107ba014c019801e80cf033404587ab00ce04c45d44059858e2412022c905004a00540ad82d704b63b543e786cb199a01144d5876d058e2882022c0ad0053191c1838057005236e4081803d026e0c02014c057060e03dc20f87b70bfe163c32440258596241200ac3151baa237400a82cb1365005618a81f51baa056c53a88dd1c360fdc0a8801507c6009c011c3071cf23a140118db9026a0c0200aca751baa237470d83f702a2014c07083470d9a19fc36586f50d921a2c16b81f502b62ae42358029004a0054094402994ea375446e8e1b07ee07d402c80e1157211ac1a386cd0cfe1b2434582d702b6005600a8a51022a00a406a8142802b054455c846b00a60b1c00b85b71452005404a8044804b11ac12d8c9b1906019c0628133017e08745998c6d03b60ffc0e780d519820bec62a815d0ace100c0124151815a038203ac075028903d607789ab1a162ae2067c07314d6262c45e8193186d02661698098818f1f0c00d402380460e1407a4037806e033a062c037018d029601b80c4800b00dc0024081806e020203ec0370149009e01b807c8023009c008402f806e009c017414b806e0eea0a3c0370539011e01b8046820300dc08040fd806e03f209ec0270fd904ee01b82448273009c3da4137806e30aa09ac0371d0104ce01b8706826300dc6c7412b804e113a094c03709f9049e01b868e824b00dc52c4121806e29e208fc037136d044e01b8aca821f00dc4704107806e24b205cc037017103d6013849c81e300dc4e040c9806e23ba05ac0371185027e01b88e8813b00dc44d408b806e099a039c03704b901b601b8a8280cf00dc122826700d90106180804100e5002601b80670116002477e804280ef00dc033c3e300ce027202fc02706220f8c6988067013e0e140bc82c70fb21ed403b4009804e017c004408b804e00dc70c802f018100d601b8034804339cc0b6401b8036008202dc4fb0a563672010c027060e163432a84f7069618b41de85a70a56022a00dc037060e0c5401082cb02da0124003837300360b14064805b020e14ac1ab409187c636543d680f50a56175a03fc027077a01246768043002636840788dc300fd0236013802100e6024424e83e90169018601380370c5e01840298021062a1f246e2816d1ce201cc04885c3011a33fa030c053025238d200bc0530c5e) (ReplayFast.packedGroup 5 0x2600280ad00110006000807d02da0b2c0058003015a0c5427086cb199a009c00080290035002e18a8001001601cc0838005013a000c165810105d21b2c66680290002005a005c001000a02740838dbd05960322001c001000a0c540078329003a000c00c800b058e0272005c00109c21b2c6668ad907a62462001c001003a003c1948315079a090c000846b000612a400f81071202096c27080f9001602b200fc76515b2034405c401d80020c54007801d079a0e2c19480190007000400181070eca02e2001c00108d6096c2708257015a1b2c36686a90d621bd4666867f0cde2b6432187a3120215942b380f90806132c13f814504de09c4744803100e21b5c36e80030cc619ac049817e803b00040078329062a001400e889d112e02740688ad8803b0b2c000800f06520c5400282c7098a227444b80690139006e1e5892080330004007807c802f0a5c0794011839a17040ce81ab027631ea007c02d000a003c2628011062a001405a810f013e093c6948ad8801f003c18a8005005a005c087809f0eca0b1405c4017800a00b4008c0110796235a008c00f09c21b2c6668ad9062a00b400283cb11b9003e0168005001e02d2005c03b07fa1b340a086f902223b1400583f6801f0f2c45f4009852e038a002c315000a0534004800f09c21b2c34380170032015c00d814f011e00741fb83e3004e0c1c7428e79016e05b400887c304ee08cc0b2805d03490076007800509c21b2c343801b029e1b3433f846301b2051200dc0170032015c004814d01da006c1838e8500f603dc0b68087009e1edc05183e500b60fe403f801e8037003c00284e10d961a1c14c8054803300141e5800f04b61dbc00480190d6a0b145104019800a0f2c007825b0ede2ae2008c7c300a63a1473c82330121003e0028011004e00145c8801702160f2c5364009800a0534004800f00323a54067810b0159006600280090021005e0568004801f001400780091a1600461e58a74801f00244c78b9113290026002825b0ede00241e580f48013001427086cb0d0e0534366866f001202b414880ed004e003618380f71d0a05b402787b707ee17fc09a84630c7e161c71d4009800a00241e589b28013001427086cb0d0e0a6466684b31a160cdc00480d7015900260028d0b04b61dbc1e589aa800b001418a800d0012003c08986d1023d003e2568c650d1a1d3c56c877701e1003618a800502422e440364009801a0c54002814d058a02e42db80830296051c35a8009022611ac07d8be100a60fda006c315000a19f433f86870d9a319409081130d6a0ba405c82c501f9002e029866f0dee10041ee8ed10255))) (q (ReplayFast.packedGroup 3 0x3a5c0d682ad002202dc1528c8f175e31a4206861b0ca6014464f80e70c82327429285c4801700140008e130246044400180090f86005418383f708c60c5402b800d0e761a040a1806f17cd0016001800900ae00040028027060e002c0078e13002e039404340179c9a39a4021400f800a000c0008009004e002c1838057001e0ad4024828e801f00040018009004e0594002800b07ee118c02b8bff0232049c1e588b680170c1c02b83e3007239e474280b7070a08cc0058165027a022404d80a90212186c232832b09461dec29580cb0602175c396820f016a02e4093881d0471002e1f180b71c26021402e84c30349) (q (ReplayFast.packedGroup 1 0x12c406804080170004004800300ae00143e183f708c60c1c00a8e1302462f9c037811d0222002c0a1867b0d061bb439e8111060e015c3c180790026) (ReplayFast.packedGroup 0 0x802d004e000c00080050f860c540048015001601241838057000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20750 : (runProg 6 (evenMask 217) (s20750,get4 s20750 0) p20750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h64 h72 h76 h80 h94 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u96 := (R u128 (R u94 (R u80 Z1648 80) 94) 128)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s20750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4483 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R Z5599 u96 96),Z1114,Z1114⟩,⟨Z2159,(R Z7350 u28 28),Z2159,Z2159⟩,(R u60 Z2947 60)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4675,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u94 Z1345 94),(R Z5745 u96 96),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R (R Z2294 u76 76) u124 124),Z7653,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3437⟩,⟨⟨Z503,Z5245,Z503,Z503⟩,⟨Z1735,Z6797,Z1735,Z1735⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨Z907,Z5445,Z907,Z907⟩,⟨(R u45 Z1873 45),Z7039,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2679 u124 124),Z4194⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4536 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,(R Z5625 u103 103),Z1155,Z1155⟩,⟨Z2187,Z7506,Z2187,Z2187⟩,(R u60 Z3009 60)⟩,⟨⟨Z282,Z5084,Z282,Z282⟩,⟨Z1406,(R Z5790 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R Z7716 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩,⟨⟨Z554,(R Z5290 u103 103),Z554,Z554⟩,⟨Z1783,Z6841,Z1783,Z1783⟩,(R u49 Z2528 49),Z3799⟩,⟨⟨Z970,Z5471,Z970,Z970⟩,⟨Z1970,Z7093,Z1970,Z1970⟩,Z2754,Z4239⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4590 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R Z5664 u103 103),Z1201,Z1201⟩,⟨Z2223,Z7526,Z2223,Z2223⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z320,(R Z5141 u96 96),Z320,Z320⟩,⟨(R u29 Z1477 29),(R Z5828 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z7818,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3589⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5341 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u40 Z1823 40),Z6904,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u49 Z2578 49),Z3868⟩,⟨⟨Z1008,Z5504,Z1008,Z1008⟩,⟨(R u40 (R u8 Z2034 8) 40),(R Z7204 u28 28),(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,(R Z2809 u63 63),Z4343⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4627 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1234,(R Z5713 u96 96),Z1234,Z1234⟩,⟨(R u12 Z2251 12),(R Z7567 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3317⟩,⟨⟨(R u1 Z408 1),Z5174,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6719,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u40 Z2440 40),Z3644⟩,⟨⟨(R Z747 u16 16),Z5403,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1846,Z6957,Z1846,Z1846⟩,(R u113 Z2617 113),(R Z4146 u96 96)⟩,⟨⟨Z1036,(R Z5551 u103 103),Z1036,Z1036⟩,⟨(R u45 Z2096 45),Z7275,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u40 Z2859 40),(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4514 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1121 u30 30),(R Z5604 u96 96),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2166,(R Z7490 u28 28),Z2166,Z2166⟩,Z2965⟩,⟨⟨(R u65 Z227 65),Z4695,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1357 u89 89),(R Z5761 u103 103),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u45 Z2300 45),Z7679,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454⟩,⟨⟨(R Z507 u76 76),(R (R Z5260 u96 96) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1750,Z6819,Z1750,Z1750⟩,(R u113 Z2513 113),Z3758⟩,⟨⟨Z931,(R Z5454 u96 96),Z931,Z931⟩,⟨(R Z1920 u103 103),(R Z7057 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u113 Z2713 113),(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4547 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1169,(R Z5630 u103 103),Z1169,Z1169⟩,⟨Z2198,Z7510,Z2198,Z2198⟩,Z3041⟩,⟨⟨Z292,Z5110,Z292,Z292⟩,⟨(R Z1410 u89 89),Z5797,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u45 Z2334 45),(R Z7721 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3528⟩,⟨⟨Z558,Z5299,Z558,Z558⟩,⟨Z1799,Z6849,Z1799,Z1799⟩,(R u113 Z2549 113),Z3823⟩,⟨⟨Z986,Z5479,Z986,Z986⟩,⟨(R Z1974 u104 104),Z7115,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2772,(R Z4270 u96 96)⟩⟩,⟨⟨⟨Z88,Z4598,Z88,Z88⟩,⟨(R u8 Z1209 8),(R Z5672 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2235,Z7533,Z2235,Z2235⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5150,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z5845,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u45 Z2384 45),Z3614⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5358,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1827,(R Z6921 u28 28),Z1827,Z1827⟩,(R u49 Z2589 49),Z3876⟩,⟨⟨Z1023,Z5517,Z1023,Z1023⟩,⟨(R u40 (R u8 Z2039 8) 40),Z7209,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,(R u127 Z2818 127),Z4351⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4632 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z5721 u96 96),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u12 Z2257 12),(R Z7581 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3325⟩,⟨⟨(R u65 Z447 65),Z5188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6736,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u128 (R u80 Z2471 80) 128),Z3668⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z5420 u96 96),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1854,Z6977,Z1854,Z1854⟩,(R u60 Z2645 60),(R Z4158 u103 103)⟩,⟨⟨Z1040,(R Z5561 u103 103),Z1040,Z1040⟩,⟨(R u109 Z2121 109),Z7308,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2873,(R Z4438 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4523 u96 96) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,Z5610,Z1137,Z1137⟩,⟨Z2176,Z7495,Z2176,Z2176⟩,(R Z2993 u124 124)⟩,⟨⟨(R u8 Z249 8),Z4704,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1380,(R Z5766 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z7692 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3462⟩,⟨⟨Z512,Z5273,Z512,Z512⟩,⟨Z1755,(R Z6829 u28 28),Z1755,Z1755⟩,(R u113 Z2518 113),Z3763⟩,⟨⟨Z936,(R Z5459 u96 96),Z936,Z936⟩,⟨(R u40 Z1938 40),(R Z7084 u28 28),(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z2736,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4560 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,Z5639,Z1181,Z1181⟩,⟨Z2211,(R Z7516 u28 28),Z2211,Z2211⟩,Z3045⟩,⟨⟨(R Z296 u72 72),Z5123,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5812,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2338 45),Z7734,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3564⟩,⟨⟨(R Z562 u76 76),(R Z5316 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1814 u103 103),Z6863,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2553 113),Z3855⟩,⟨⟨Z992,(R Z5484 u103 103),Z992,Z992⟩,⟨(R u40 Z1983 40),(R Z7122 u28 28),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z2780,Z4314⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4603,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1216,(R Z5685 u103 103),Z1216,Z1216⟩,⟨Z2239,Z7537,Z2239,Z2239⟩,(R u128 Z3195 128)⟩,⟨⟨(R u8 Z354 8),Z5160,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R u94 Z1552 94) u96 96),Z5858,(R (R u94 Z1552 94) u96 96),(R (R u94 Z1552 94) u96 96)⟩,(R u45 Z2397 45),Z3618⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5368 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u40 Z1831 40),(R Z6948 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨Z1027,(R (R Z5534 u96 96) u103 103),Z1027,Z1027⟩,⟨(R u40 (R u8 Z2045 8) 40),Z7224,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,(R u127 Z2831 127),Z4370⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4643 u103 103),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u29 Z1261 29),(R (R Z5727 u96 96) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z7634 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3335⟩,⟨⟨(R u12 Z462 12),(R Z5224 u96 96),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6753 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2491 49),Z3690⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z5427,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨Z1864,(R Z6983 u28 28),Z1864,Z1864⟩,Z2660,Z4166⟩,⟨⟨(R u29 Z1056 29),Z5572,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2145,Z7314,Z2145,Z2145⟩,(R u128 Z2881 128),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4530 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1141 94),(R Z5617 u103 103),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2183,(R Z7501 u28 28),Z2183,Z2183⟩,(R Z2998 u124 124)⟩,⟨⟨(R u8 Z262 8),Z5067,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1385 u28 28),Z5775,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),(R Z7712 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3488⟩,⟨⟨(R u12 Z522 12),Z5283,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1763,(R Z6834 u28 28),Z1763,Z1763⟩,(R u49 Z2523 49),Z3774⟩,⟨⟨Z960,(R Z5465 u103 103),Z960,Z960⟩,⟨Z1960,Z7089,Z1960,Z1960⟩,Z2748,Z4234⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1196 u85 85) u95 95),(R Z5653 u96 96),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨Z2217,(R Z7520 u28 28),Z2217,Z2217⟩,(R u60 Z3060 60)⟩,⟨⟨(R u8 Z303 8),Z5134,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u29 Z1473 29),(R Z5821 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z7749,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3572⟩,⟨⟨(R u12 Z574 12),(R Z5329 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u40 Z1819 40),Z6887,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2557 113),Z3862⟩,⟨⟨Z999,Z5494,Z999,Z999⟩,⟨Z2003,Z7174,Z2003,Z2003⟩,Z2785,Z4330⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1220 8),Z5703,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u60 Z2245 60),Z7552,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R Z5166 u103 103),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u29 Z1564 29),Z6115,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3633⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5385,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u40 Z1835 40),Z6953,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u113 Z2613 113),Z4130⟩,⟨⟨Z1032,(R Z5543 u103 103),Z1032,Z1032⟩,⟨(R u40 (R u8 Z2050 8) 40),(R Z7241 u28 28),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,(R u40 Z2846 40),Z4401⟩⟩,⟨⟨⟨Z183,Z4656,Z183,Z183⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5734 u96 96),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨Z2279,(R Z7640 u28 28),Z2279,Z2279⟩,Z3403⟩,⟨⟨(R u12 Z475 12),Z5237,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6768 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2505 49),Z3715⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5438,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1868,(R Z6988 u28 28),Z1868,Z1868⟩,Z2673,Z4174⟩,⟨⟨Z1102,(R Z5590 u103 103),Z1102,Z1102⟩,⟨Z2154,(R Z7332 u28 28),Z2154,Z2154⟩,(R u113 Z2927 113),Z4454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1116 u30 30),(R (R Z5600 u96 96) u103 103),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2160,Z7379,Z2160,Z2160⟩,(R u60 Z2958 60)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4676,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u94 Z1346 94),(R Z5748 u96 96),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u45 Z2297 45),Z7668,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3439⟩,⟨⟨Z504,(R Z5250 u103 103),Z504,Z504⟩,⟨Z1736,Z6806,Z1736,Z1736⟩,(R u113 Z2510 113),Z3735⟩,⟨⟨Z921,Z5449,Z921,Z921⟩,⟨Z1894,(R Z7042 u28 28),Z1894,Z1894⟩,(R Z2680 u124 124),Z4198⟩⟩,⟨⟨⟨Z35,(R Z4538 u96 96),Z35,Z35⟩,⟨Z1158,(R Z5626 u103 103),Z1158,Z1158⟩,⟨Z2188,Z7507,Z2188,Z2188⟩,(R Z3025 u63 63)⟩,⟨⟨Z283,(R Z5094 u103 103),Z283,Z283⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z5791 u103 103),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u45 Z2331 45),(R Z7718 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498⟩,⟨⟨Z555,Z5293,Z555,Z555⟩,⟨Z1786,Z6842,Z1786,Z1786⟩,(R u49 Z2529 49),Z3813⟩,⟨⟨Z979,(R Z5473 u103 103),Z979,Z979⟩,⟨(R Z1971 u104 104),(R Z7096 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2757,Z4245⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4591 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,Z5667,Z1203,Z1203⟩,⟨Z2224,Z7528,Z2224,Z2224⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z340,(R Z5144 u96 96),Z340,Z340⟩,⟨(R (R u29 Z1483 29) u30 30),(R Z5830 u103 103),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u109 Z2365 109),Z7824,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3591⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5345,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u40 Z1824 40),Z6905,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u49 Z2579 49),Z3873⟩,⟨⟨Z1020,Z5511,Z1020,Z1020⟩,⟨(R u40 Z2035 40),Z7205,(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2810,Z4346⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4628 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1240,(R Z5715 u96 96),Z1240,Z1240⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7571,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3318⟩,⟨⟨Z429,Z5178,Z429,Z429⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6720 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R (R Z2458 u16 16) u64 64),Z3645⟩,⟨⟨(R Z748 u16 16),Z5410,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1848,(R Z6960 u28 28),Z1848,Z1848⟩,Z2628,(R Z4147 u96 96)⟩,⟨⟨Z1037,Z5554,Z1037,Z1037⟩,⟨(R u109 Z2110 109),Z7284,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2867,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4518 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1132 94),(R Z5606 u96 96),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2170,Z7491,Z2170,Z2170⟩,Z2982⟩,⟨⟨(R u65 Z233 65),Z4696,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,(R Z5762 u103 103),Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z7682,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456⟩,⟨⟨(R Z508 u76 76),(R Z5264 u96 96),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1751,Z6820,Z1751,Z1751⟩,(R u113 Z2514 113),Z3759⟩,⟨⟨Z932,(R Z5455 u96 96),Z932,Z932⟩,⟨Z1924,Z7061,Z1924,Z1924⟩,(R u113 Z2719 113),(R Z4211 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4556,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1170,Z5633,Z1170,Z1170⟩,⟨Z2208,(R Z7512 u28 28),Z2208,Z2208⟩,(R u127 Z3042 127)⟩,⟨⟨Z293,Z5117,Z293,Z293⟩,⟨(R (R Z1412 u89 89) u95 95),Z5802,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u45 Z2335 45),(R Z7723 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3531⟩,⟨⟨(R Z559 u76 76),Z5305,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1800,Z6850,Z1800,Z1800⟩,(R u113 Z2550 113),Z3825⟩,⟨⟨Z988,(R Z5481 u103 103),Z988,Z988⟩,⟨Z1975,(R Z7118 u28 28),Z1975,Z1975⟩,Z2774,(R Z4282 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4599,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1211 8),Z5675,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2236,Z7534,Z2236,Z2236⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5152,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z5848,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u45 Z2386 45),Z3615⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5364 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1828,Z6925,Z1828,Z1828⟩,(R u49 Z2590 49),Z3877⟩,⟨⟨Z1024,Z5519,Z1024,Z1024⟩,⟨(R u40 (R u8 Z2040 8) 40),Z7211,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,Z2820,Z4352⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4635 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5723 u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7582 u28 28),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3328⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5212,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6737 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u80 Z2474 80),Z3680⟩,⟨⟨(R u80 Z807 80),Z5421,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1858,Z6979,Z1858,Z1858⟩,(R u60 Z2646 60),(R Z4159 u103 103)⟩,⟨⟨Z1041,(R Z5562 u103 103),Z1041,Z1041⟩,⟨(R u109 Z2122 109),(R Z7309 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 Z2875 128),Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4524 u96 96) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1138 94),Z5612,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2177,Z7497,Z2177,Z2177⟩,(R Z2994 u124 124)⟩,⟨⟨(R u8 Z250 8),Z4714,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1382 u28 28),Z5769,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2314 109),(R Z7698 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463⟩,⟨⟨(R u12 Z516 12),Z5275,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1756,(R Z6830 u28 28),Z1756,Z1756⟩,(R u113 Z2519 113),Z3764⟩,⟨⟨Z957,(R Z5460 u96 96),Z957,Z957⟩,⟨(R u40 Z1940 40),Z7085,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2738,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,Z5643,Z1184,Z1184⟩,⟨Z2212,(R Z7517 u28 28),Z2212,Z2212⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z297 u72 72),Z5125,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5817 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),Z7735,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3566⟩,⟨⟨(R Z563 u76 76),Z5318,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1815,Z6864,Z1815,Z1815⟩,(R u113 Z2554 113),Z3859⟩,⟨⟨Z993,(R Z5486 u103 103),Z993,Z993⟩,⟨(R u40 Z1984 40),(R Z7125 u28 28),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z2781,Z4318⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4604,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1217 8),Z5688,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2240,Z7546,Z2240,Z2240⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z5161,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u29 Z1554 29),Z5864,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2409 109),Z3619⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5369 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1832,Z6949,Z1832,Z1832⟩,(R u113 Z2604 113),Z4122⟩,⟨⟨Z1029,(R Z5535 u96 96),Z1029,Z1029⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z7227 u28 28),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,(R Z2836 u103 103),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4644 u103 103),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1307,(R (R Z5728 u96 96) u103 103),Z1307,Z1307⟩,⟨Z2269,(R Z7636 u28 28),Z2269,Z2269⟩,Z3337⟩,⟨⟨(R u12 Z471 12),Z5225,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6754,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2493 49),Z3691⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5431,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1865 u104 104),(R Z6985 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2661,Z4170⟩,⟨⟨(R u29 Z1057 29),Z5579,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2150,Z7315,Z2150,Z2150⟩,(R u128 Z2884 128),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4531 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u85 85),Z5620,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2184,Z7502,Z2184,Z2184⟩,Z2999⟩,⟨⟨(R u8 Z263 8),Z5069,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1394,Z5781,Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R Z7713 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩,⟨⟨Z531,(R Z5285 u103 103),Z531,Z531⟩,⟨Z1765,(R Z6836 u28 28),Z1765,Z1765⟩,(R u49 Z2524 49),Z3793⟩,⟨⟨Z962,Z5466,Z962,Z962⟩,⟨Z1967,Z7090,Z1967,Z1967⟩,Z2749,Z4235⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1198 u85 85) u95 95),(R (R Z5655 u96 96) u103 103),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨Z2219,Z7522,Z2219,Z2219⟩,(R u60 Z3066 60)⟩,⟨⟨(R u8 Z308 8),(R Z5138 u96 96),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1474 29),(R Z5823 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z7776,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3574⟩,⟨⟨(R u12 Z580 12),Z5333,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1820,Z6889,Z1820,Z1820⟩,(R u113 Z2558 113),Z3863⟩,⟨⟨Z1001,Z5495,Z1001,Z1001⟩,⟨(R u40 Z2031 40),(R Z7177 u28 28),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z2786,Z4334⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4622 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1221 8),(R Z5708 u96 96),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u12 Z2246 12),Z7553,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z5168 u103 103),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u29 Z1565 29),Z6481,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2421 109),Z3639⟩,⟨⟨Z724,(R Z5392 u103 103),Z724,Z724⟩,⟨(R u40 Z1836 40),Z6954,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u113 Z2614 113),Z4134⟩,⟨⟨Z1033,Z5546,Z1033,Z1033⟩,⟨(R u40 Z2051 40),(R Z7245 u28 28),(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2847,Z4402⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4658,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1329 u28 28) u30 30),(R Z5736 u96 96),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7641 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3432⟩,⟨⟨Z478,Z5240,Z478,Z478⟩,⟨Z1712,Z6794,Z1712,Z1712⟩,(R u113 Z2506 113),Z3716⟩,⟨⟨Z883,Z5439,Z883,Z883⟩,⟨(R Z1869 u104 104),(R Z6989 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2675 u124 124),Z4175⟩,⟨⟨Z1107,Z5593,Z1107,Z1107⟩,⟨Z2156,Z7336,Z2156,Z2156⟩,(R u113 Z2933 113),Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u30 30),(R Z5601 u96 96),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2162,Z7381,Z2162,Z2162⟩,(R u60 Z2959 60)⟩,⟨⟨(R u1 Z195 1),Z4678,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,(R Z5753 u103 103),Z1349,Z1349⟩,⟨(R u45 Z2298 45),Z7670,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3451⟩,⟨⟨Z505,Z5254,Z505,Z505⟩,⟨Z1737,(R Z6807 u28 28),Z1737,Z1737⟩,(R u113 Z2511 113),Z3737⟩,⟨⟨Z922,Z5450,Z922,Z922⟩,⟨(R u109 Z1905 109),Z7046,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2682 49),Z4202⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4539 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1166,(R Z5627 u103 103),Z1166,Z1166⟩,⟨Z2189,Z7508,Z2189,Z2189⟩,(R u127 Z3037 127)⟩,⟨⟨Z290,Z5097,Z290,Z290⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z5792 u103 103),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u45 Z2332 45),(R Z7719 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3505⟩,⟨⟨Z556,Z5294,Z556,Z556⟩,⟨Z1788,Z6843,Z1788,Z1788⟩,(R u49 Z2530 49),Z3818⟩,⟨⟨Z980,Z5476,Z980,Z980⟩,⟨(R Z1972 u104 104),(R Z7107 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2763,Z4246⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4592 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1204 8),Z5668,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2225,Z7529,Z2225,Z2225⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z343,(R Z5146 u96 96),Z343,Z343⟩,⟨(R u94 (R u93 Z1531 93) 94),(R Z5833 u103 103),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨Z2382,Z7827,Z2382,Z2382⟩,Z3595⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5347,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u40 Z1825 40),(R Z6906 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u49 Z2587 49),Z3874⟩,⟨⟨Z1021,(R Z5513 u103 103),Z1021,Z1021⟩,⟨(R u40 (R u8 Z2037 8) 40),Z7206,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,(R Z2812 u63 63),Z4349⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4630 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z5717 u96 96) u103 103),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u60 Z2254 60),Z7572,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3319⟩,⟨⟨(R u65 Z434 65),Z5179,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6721,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u128 Z2467 128),Z3649⟩,⟨⟨(R u80 Z755 80),Z5413,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1852,(R Z6971 u28 28),Z1852,Z1852⟩,(R u60 Z2633 60),Z4150⟩,⟨⟨Z1038,(R Z5559 u103 103),Z1038,Z1038⟩,⟨(R u109 Z2115 109),Z7290,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 Z2868 128),Z4429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4519 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,Z5608,Z1134,Z1134⟩,⟨Z2172,Z7492,Z2172,Z2172⟩,Z2991⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4702,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1374,(R Z5763 u103 103),Z1374,Z1374⟩,⟨(R u45 Z2302 45),(R Z7688 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3458⟩,⟨⟨(R Z509 u76 76),(R Z5269 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1752,Z6822,Z1752,Z1752⟩,(R u113 Z2515 113),Z3760⟩,⟨⟨Z933,(R (R Z5456 u96 96) u103 103),Z933,Z933⟩,⟨(R u40 Z1936 40),Z7082,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R (R Z2731 u85 85) u125 125),Z4219⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4558 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1172,Z5634,Z1172,Z1172⟩,⟨Z2209,(R Z7513 u28 28),Z2209,Z2209⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z294 u72 72),Z5118,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1441,Z5807,Z1441,Z1441⟩,⟨(R u45 Z2336 45),(R Z7724 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3536⟩,⟨⟨(R Z560 u76 76),Z5308,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1812 u103 103),Z6851,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2551 113),Z3830⟩,⟨⟨Z989,(R Z5482 u103 103),Z989,Z989⟩,⟨(R Z1976 u104 104),(R Z7119 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2776,Z4294⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4600,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1213 8),(R Z5682 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2237,Z7535,Z2237,Z2237⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5153,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z5853,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u45 Z2393 45),Z3616⟩,⟨⟨Z671,(R (R Z5365 u96 96) u103 103),Z671,Z671⟩,⟨(R u40 Z1829 40),Z6946,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u49 Z2591 49),Z3878⟩,⟨⟨Z1025,(R Z5524 u103 103),Z1025,Z1025⟩,⟨(R u40 Z2041 40),Z7212,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u127 Z2822 127),Z4354⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4636 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R Z5725 u96 96) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2259 60),Z7613,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3331⟩,⟨⟨Z459,Z5216,Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6741,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u128 (R u80 Z2477 80) 128),Z3684⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z5424,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨Z1859,Z6980,Z1859,Z1859⟩,(R u60 Z2648 60),Z4162⟩,⟨⟨(R u29 Z1044 29),(R Z5564 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2128 109),Z7310,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 Z2877 128),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4526 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1139 94),Z5613,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2179,Z7498,Z2179,Z2179⟩,(R Z2995 u124 124)⟩,⟨⟨(R u8 Z258 8),Z4715,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1383 u28 28),Z5770,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2315 109),(R Z7699 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3464⟩,⟨⟨(R u12 Z518 12),(R Z5277 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1761,(R Z6832 u28 28),Z1761,Z1761⟩,(R u113 Z2521 113),Z3765⟩,⟨⟨Z958,(R Z5462 u96 96),Z958,Z958⟩,⟨Z1956,Z7086,Z1956,Z1956⟩,Z2743,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5645,Z1193,Z1193⟩,⟨Z2213,(R Z7518 u28 28),Z2213,Z2213⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z299 u72 72),Z5128,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5818 u103 103),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2356 109),Z7736,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3569⟩,⟨⟨(R u12 Z567 12),Z5322,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1817 u103 103),Z6866,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2555 113),Z3860⟩,⟨⟨Z995,Z5489,Z995,Z995⟩,⟨(R u40 Z1987 40),Z7152,(R u40 Z1987 40),(R u40 Z1987 40)⟩,Z2782,Z4322⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4607,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1218 8),Z5698,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2241,Z7547,Z2241,Z2241⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5163,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u29 Z1555 29),Z6035,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3620⟩,⟨⟨(R u80 Z708 80),(R Z5371 u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1833,Z6950,Z1833,Z1833⟩,(R u113 Z2605 113),Z4123⟩,⟨⟨Z1030,(R Z5537 u96 96),Z1030,Z1030⟩,⟨(R u40 (R u8 Z2048 8) 40),Z7233,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,Z2840,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4651,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1315,(R (R Z5730 u96 96) u103 103),Z1315,Z1315⟩,⟨Z2270,(R Z7637 u28 28),Z2270,Z2270⟩,Z3339⟩,⟨⟨(R u12 Z472 12),(R Z5227 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6755,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2497 49),Z3708⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1866 u104 104),(R Z6986 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2667,Z4171⟩,⟨⟨Z1095,Z5582,Z1095,Z1095⟩,⟨Z2151,Z7316,Z2151,Z2151⟩,(R Z2889 u104 104),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4534 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5621,Z1148,Z1148⟩,⟨Z2185,Z7503,Z2185,Z2185⟩,(R u60 Z3002 60)⟩,⟨⟨Z267,Z5071,Z267,Z267⟩,⟨Z1395,Z5784,Z1395,Z1395⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7714 u28 28),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3491⟩,⟨⟨Z550,(R Z5286 u103 103),Z550,Z550⟩,⟨Z1770,(R Z6837 u28 28),Z1770,Z1770⟩,(R u49 Z2525 49),Z3794⟩,⟨⟨Z967,Z5468,Z967,Z967⟩,⟨Z1968,Z7091,Z1968,Z1968⟩,Z2750,Z4236⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u95 95),(R Z5658 u96 96),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2220,Z7524,Z2220,Z2220⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u8 Z309 8),(R Z5139 u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1475 29),(R Z5824 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),Z7777,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3575⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5335,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1821,(R Z6890 u28 28),Z1821,Z1821⟩,(R u49 Z2576 49),Z3864⟩,⟨⟨Z1002,Z5499,Z1002,Z1002⟩,⟨(R u40 Z2032 40),Z7202,(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z2787,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4623 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1228,(R (R Z5709 u96 96) u103 103),Z1228,Z1228⟩,⟨(R u60 Z2248 60),Z7561,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z5170 u103 103),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u29 Z1567 29),(R Z6521 u28 28),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3641⟩,⟨⟨(R Z745 u16 16),(R Z5393 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u40 Z1837 40),Z6955,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u113 Z2615 113),Z4138⟩,⟨⟨Z1034,Z5547,Z1034,Z1034⟩,⟨Z2083,Z7248,Z2083,Z2083⟩,(R u40 Z2850 40),Z4403⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4659,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5738 u96 96),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R (R Z2292 u76 76) u124 124),Z7643,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3433⟩,⟨⟨Z492,Z5241,Z492,Z492⟩,⟨Z1733,(R Z6795 u28 28),Z1733,Z1733⟩,(R u113 Z2507 113),Z3719⟩,⟨⟨Z894,Z5441,Z894,Z894⟩,⟨(R Z1870 u104 104),Z7019,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2676 u124 124),Z4182⟩,⟨⟨Z1108,Z5594,Z1108,Z1108⟩,⟨Z2157,(R Z7344 u28 28),Z2157,Z2157⟩,(R (R Z2942 u89 89) u125 125),(R Z4470 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u30 30),(R Z5603 u96 96),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2164,Z7489,Z2164,Z2164⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z221 65),Z4686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1352 94),Z5756,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u45 Z2299 45),Z7671,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩,⟨⟨(R Z506 u76 76),(R Z5259 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1749,(R Z6818 u28 28),Z1749,Z1749⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨Z930,Z5452,Z930,Z930⟩,⟨(R u109 Z1906 109),Z7054,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2708 113),Z4206⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4546 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R Z5628 u103 103),Z1167,Z1167⟩,⟨Z2197,Z7509,Z2197,Z2197⟩,(R u127 Z3038 127)⟩,⟨⟨Z291,Z5098,Z291,Z291⟩,⟨(R (R Z1409 u89 89) u95 95),(R Z5794 u103 103),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u45 Z2333 45),(R Z7720 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3506⟩,⟨⟨Z557,Z5296,Z557,Z557⟩,⟨Z1789,Z6844,Z1789,Z1789⟩,(R u49 Z2532 49),Z3821⟩,⟨⟨Z985,Z5477,Z985,Z985⟩,⟨(R Z1973 u104 104),Z7111,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2770,Z4254⟩⟩,⟨⟨⟨Z87,Z4596,Z87,Z87⟩,⟨(R u8 Z1207 8),Z5670,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2229,Z7532,Z2229,Z2229⟩,Z3158⟩,⟨⟨(R Z347 u72 72),(R Z5149 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z5838,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u45 Z2383 45),Z3613⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5348,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1826,Z6918,Z1826,Z1826⟩,(R u49 Z2588 49),Z3875⟩,⟨⟨Z1022,Z5516,Z1022,Z1022⟩,⟨(R u40 Z2038 40),Z7208,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z2815 127),Z4350⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4631 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5720 u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u12 Z2255 12),Z7575,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3320⟩,⟨⟨(R u65 Z441 65),Z5183,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6734,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u80 Z2468 80),Z3651⟩,⟨⟨(R u80 Z759 80),Z5418,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1853,Z6975,Z1853,Z1853⟩,(R u60 Z2639 60),Z4154⟩,⟨⟨Z1039,(R Z5560 u103 103),Z1039,Z1039⟩,⟨(R u109 Z2116 109),Z7307,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u128 Z2871 128),Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4522 u96 96) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 Z1135 94),(R Z5609 u103 103),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2175,Z7494,Z2175,Z2175⟩,Z2992⟩,⟨⟨Z247,Z4703,Z247,Z247⟩,⟨Z1377,(R Z5764 u103 103),Z1377,Z1377⟩,⟨(R u45 Z2312 45),(R Z7690 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3460⟩,⟨⟨(R Z511 u76 76),Z5272,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1753,Z6823,Z1753,Z1753⟩,(R u113 Z2517 113),Z3762⟩,⟨⟨Z934,(R Z5457 u96 96),Z934,Z934⟩,⟨(R u40 Z1937 40),Z7083,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2734,Z4220⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4559 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,Z5638,Z1180,Z1180⟩,⟨Z2210,(R Z7515 u28 28),Z2210,Z2210⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z295 u72 72),Z5122,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5809,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2337 45),(R Z7730 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3540⟩,⟨⟨(R Z561 u76 76),Z5313,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1813 u103 103),Z6852,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2552 113),Z3854⟩,⟨⟨Z990,(R Z5483 u103 103),Z990,Z990⟩,⟨(R u40 Z1978 40),(R Z7121 u28 28),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z2779,Z4295⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1215 8),(R Z5683 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2238,Z7536,Z2238,Z2238⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5157 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z5855,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u45 Z2395 45),Z3617⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5366 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u40 Z1830 40),Z6947,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u113 Z2602 113),Z3879⟩,⟨⟨Z1026,Z5527,Z1026,Z1026⟩,⟨(R u40 (R u8 Z2043 8) 40),Z7213,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,(R u127 Z2828 127),Z4362⟩⟩,⟨⟨⟨Z141,(R Z4642 u103 103),Z141,Z141⟩,⟨(R u29 Z1260 29),(R (R Z5726 u96 96) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z7633 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3333⟩,⟨⟨(R u12 Z460 12),Z5218,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6742,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u128 (R u80 Z2480 80) 128),Z3689⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z5426,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨Z1860,(R Z6982 u28 28),Z1860,Z1860⟩,Z2651,Z4163⟩,⟨⟨(R u29 Z1050 29),Z5567,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2136,Z7311,Z2136,Z2136⟩,Z2879,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4527 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z5615,Z1140,Z1140⟩,⟨Z2182,Z7499,Z2182,Z2182⟩,(R Z2996 u124 124)⟩,⟨⟨(R u8 Z261 8),(R Z5062 u96 96),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1384 u28 28),Z5774,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),(R Z7702 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3467⟩,⟨⟨(R u12 Z519 12),Z5281,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1762,(R Z6833 u28 28),Z1762,Z1762⟩,Z2522,Z3773⟩,⟨⟨Z959,Z5464,Z959,Z959⟩,⟨Z1957,Z7088,Z1957,Z1957⟩,Z2745,Z4227⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4571,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1195 u85 85) u95 95),Z5648,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨Z2214,(R Z7519 u28 28),Z2214,Z2214⟩,(R u60 Z3055 60)⟩,⟨⟨Z300,(R Z5130 u103 103),Z300,Z300⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z5819 u103 103),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2357 109),Z7748,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3570⟩,⟨⟨(R u12 Z569 12),Z5323,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1818,Z6875,Z1818,Z1818⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨Z996,Z5490,Z996,Z996⟩,⟨Z1996,Z7155,Z1996,Z1996⟩,Z2784,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4614,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1219,Z5700,Z1219,Z1219⟩,⟨Z2242,Z7549,Z2242,Z2242⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z5165 u103 103),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u29 Z1556 29),Z6113,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2412 109),Z3632⟩,⟨⟨(R u94 (R u80 Z709 80) 94),(R Z5382 u103 103),(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨Z1834,Z6952,Z1834,Z1834⟩,(R u113 Z2612 113),Z4126⟩,⟨⟨Z1031,(R Z5538 u96 96),Z1031,Z1031⟩,⟨(R u40 (R u8 Z2049 8) 40),Z7235,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,(R u40 Z2843 40),(R Z4391 u103 103)⟩⟩,⟨⟨⟨Z177,Z4655,Z177,Z177⟩,⟨Z1316,(R Z5733 u96 96),Z1316,Z1316⟩,⟨Z2273,(R Z7638 u28 28),Z2273,Z2273⟩,Z3395⟩,⟨⟨(R u12 Z473 12),Z5230,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6761,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2502 49),Z3710⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5436,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1867 u104 104),(R Z6987 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2670,Z4172⟩,⟨⟨Z1096,Z5588,Z1096,Z1096⟩,⟨Z2152,Z7318,Z2152,Z2152⟩,(R u113 Z2921 113),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4535 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,Z5623,Z1154,Z1154⟩,⟨Z2186,Z7505,Z2186,Z2186⟩,(R u60 Z3007 60)⟩,⟨⟨Z281,(R Z5077 u96 96),Z281,Z281⟩,⟨Z1396,(R Z5789 u103 103),Z1396,Z1396⟩,⟨Z2329,(R Z7715 u28 28),Z2329,Z2329⟩,Z3495⟩,⟨⟨Z551,(R Z5288 u103 103),Z551,Z551⟩,⟨Z1782,Z6839,Z1782,Z1782⟩,(R u49 Z2526 49),Z3797⟩,⟨⟨Z968,Z5469,Z968,Z968⟩,⟨Z1969,Z7092,Z1969,Z1969⟩,Z2752,Z4238⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4589 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1200 u85 85) u95 95),(R Z5659 u96 96),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨Z2222,Z7525,Z2222,Z2222⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u8 Z310 8),(R (R Z5140 u96 96) u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1476 29),(R Z5826 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),Z7779,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3579⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5336,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1822,Z6903,Z1822,Z1822⟩,(R u49 Z2577 49),Z3866⟩,⟨⟨Z1005,Z5501,Z1005,Z1005⟩,⟨(R u40 Z2033 40),Z7203,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z2806,Z4342⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4624 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,(R Z5712 u96 96),Z1231,Z1231⟩,⟨(R u60 Z2250 60),Z7562,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5173,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z6713,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,Z2435,Z3642⟩,⟨⟨(R Z746 u16 16),Z5399,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1838,Z6956,Z1838,Z1838⟩,(R u113 Z2616 113),Z4142⟩,⟨⟨Z1035,Z5549,Z1035,Z1035⟩,⟨(R u45 Z2084 45),Z7254,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u40 Z2852 40),Z4422⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4666,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5739 u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7645,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3434⟩,⟨⟨Z495,Z5243,Z495,Z495⟩,⟨Z1734,Z6796,Z1734,Z1734⟩,(R u113 Z2508 113),Z3724⟩,⟨⟨Z906,Z5444,Z906,Z906⟩,⟨Z1871,Z7028,Z1871,Z1871⟩,(R Z2678 u124 124),Z4190⟩,⟨⟨Z1111,(R Z5598 u96 96),Z1111,Z1111⟩,⟨Z2158,(R Z7346 u28 28),Z2158,Z2158⟩,Z2946,(R Z4482 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20750 ok20750)
