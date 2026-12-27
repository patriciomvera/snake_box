import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s33839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 1098969576328855590) (lf 57349)) (node (lf 1071952929991475342) (lf 98962489376796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223433) (lf 139649654702176) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187077582389300) (lf 1062957274601717828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11342520455) (lf 138546787147806) (lf 140751447720016) (lf 11342520455)) (node (lf 171531867463732) (lf 819754091852234782) (lf 171531867463732) (lf 171531867463732)) (node (lf 104576584825608356753915930) (lf 9372062998708729348180) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440295481) (lf 1130537662861443182) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12147925125) (lf 11678277728) (lf 12147925125) (lf 12147925125)) (node (lf 2105533) (lf 1144013272673927220) (lf 2105533) (lf 2105533)) (node (lf 1892515) (lf 1098963530625744908) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 9076536751577721241612) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499013) (lf 1117010363385823299) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 963880282963492936) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1098963531296833558) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 9076536757075279380502) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 4496539676) (lf 8781587028970692018232) (lf 1335431)) (node (lf 64325255864357) (lf 1117004865827602460) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158293) (lf 9150548929844295155764) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 138004279394374) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1155085) (lf 13087604832) (lf 9076870070726705397868) (lf 1155085)) (node (lf 16711622837) (lf 109957605818398) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 698140414741495816) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 7231790284410349322248) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 1135006070465912884) (lf 14429642887) (lf 14429642887)) (node (lf 97926090784102505085681668) (lf 963882481718313036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 85221681184782) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8781695091172493295628) (lf 3457297) (lf 3457297))) (node (node (lf 100617059360903) (lf 1144052852273938499) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 1117010366875762774) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 1062939682415673380) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457357) (lf 747687702794911780) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 116553870237724) (lf 8560226106682844512324) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 11544100894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 9298122883533751631926) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260727) (lf 1071971070926241872) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11745222795) (lf 109964250415176) (lf 11745222795) (lf 11745222795)) (node (lf 1564843) (lf 1144031961552699422) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 137997836812296) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347516) (lf 882780299661443080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269907) (lf 918844288233209928) (lf 1269907) (lf 1269907)) (node (lf 56630687899719) (lf 1135043456814514296) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 1130504671472320532) (lf 7986864231) (lf 7986864231)) (node (lf 3490079) (lf 747675609374965774) (lf 3490079) (lf 3490079))) (node (node (lf 128104447385737) (lf 11678318620) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301381) (lf 1135006073821823028) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452463) (lf 1062940781927301158) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539291) (lf 936838887815823396) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764803079) (lf 13087637534) (lf 1044949469739221062) (lf 4764803079)) (node (lf 100617327796375) (lf 116559775957022) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 9150548943038434689100) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421687) (lf 17181925464) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12013707411) (lf 136352529481848) (lf 12013707411) (lf 12013707411)) (node (lf 2072765) (lf 138550009200764) (lf 2072765) (lf 2072765)) (node (lf 843877) (lf 698140415009931276) (lf 843877) (lf 843877)) (node (lf 141304358953199) (lf 1107960283043397640) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351843) (lf 1117004865827602499) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 954862088592457780) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915977) (lf 140754333892628) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506485) (lf 7674584206371291693076) (lf 3506485) (lf 3506485))) (node (node (lf 95119232770189) (lf 117659287601180) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845521) (lf 963882482120966220) (lf 16040845521) (lf 16040845521)) (node (lf 16577896691) (lf 1062950677531951160) (lf 16577896691) (lf 16577896691)) (node (lf 3309929) (lf 1098968476817227812) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155655) (lf 3473789) (lf 1153051258119880742) (lf 155655)) (node (lf 1466419) (lf 954863182198259740) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 7379517383576880857140) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 1130537660042870852) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 110512261111941) (lf 11544101027) (lf 9003074071839315427408) (lf 110512261111941)) (node (lf 136901614297269) (lf 963869282075574302) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056413) (lf 1144031961552781398) (lf 2056413) (lf 2056413)) (node (lf 66528305946681) (lf 1108019659154571380) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 954862087049461892) (lf 138550143377532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 565315) (lf 100066833203254) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 140747891376140) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 7674674273965792755724) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 1144031961552699459) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839309448) (lf 954875282731991116) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726059) (lf 140754333909014) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 7674728322658879438870) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 11544059932) (lf 9076861034940148318264) (lf 1597579)) (node (lf 93089501971846011145191444) (lf 1135023662652096540) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1135006070466150452) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 138004682096710) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 42333143932933) (lf 138551552704636) (lf 42333143932933) (lf 42333143932933)) (node (lf 16711622825) (lf 112156629106718) (lf 16711622825) (lf 16711622825)) (node (lf 6510321693) (lf 1130494775062216712) (lf 6510321693) (lf 6510321693)) (node (lf 1153058410315284664) (lf 1153003977105915912) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659209) (lf 900819991971561526) (lf 10134659209) (lf 10134659209)) (node (lf 117111747322053) (lf 1144026466813460556) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 137998239465486) (lf 15638241477) (lf 15638241477)) (node (lf 3162391) (lf 7674512145478718750734) (lf 3162391) (lf 3162391))) (node (node (lf 8486322024707362447522) (lf 11677188124) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 138550008840288) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 140754334023716) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3539285) (lf 1153012775078117412) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 10939531292) (lf 9076734940747651481668) (lf 11074084997)) (node (lf 31339772698647) (lf 112161460944926) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 9372080996614564446262) (lf 65426781003799) (lf 65426781003799)) (node (lf 113039213253971786519593014) (lf 1107999867945271376) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 122893) (lf 112163273670732) (lf 122893) (lf 122893)) (node (lf 1466523) (lf 1135043453861691422) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1130533257969762312) (lf 8523603999) (lf 8523603999)) (node (lf 141304224719085) (lf 936823494653034504) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606868) (lf 963880284506996808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027736542807803314182) (lf 100067236479030) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 137998641971220) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 7674728318260832927758) (lf 3260709) (lf 3260709))) (node (node (lf 1044928033423917192) (lf 116559507521564) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301325) (lf 954863188238303286) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976937) (lf 1107976778201088038) (lf 7449976937) (lf 7449976937)) (node (lf 3440993) (lf 1107975676206039076) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617434119) (lf 109964249595934) (lf 140751447654470) (lf 2617434119)) (node (lf 135801968320663) (lf 138550008840222) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 1135019264605683788) (lf 66526426882121) (lf 66526426882121)) (node (lf 135805189939383) (lf 1130534363923857512) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220629) (lf 138551552737404) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 109962841096264) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 828747552983023628) (lf 942183) (lf 942183)) (node (lf 9445881521099734106302) (lf 1153052355618258952) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 1144026463994478659) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1135006073687605300) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 828747553654112278) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506487) (lf 882786895523250196) (lf 3506487) (lf 3506487))) (node (node (lf 846771849111306380) (lf 139649520484380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845455) (lf 1144026467216113740) (lf 16040845455) (lf 16040845455)) (node (lf 16577880243) (lf 1130537659237564472) (lf 16577880243) (lf 16577880243)) (node (lf 3195253) (lf 1153051257985663012) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 882806687940509752) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 1135007169977434140) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 9371765743541136310324) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 140750642962500) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1006739467) (lf 109962438402120) (lf 1062977062656868440) (lf 1006739467)) (node (lf 12416639145) (lf 1144013269854748702) (lf 12416639145) (lf 12416639145)) (node (lf 2056415) (lf 1144050653250650208) (lf 2056415) (lf 2056415)) (node (lf 13872496543862660726840) (lf 5239505895649074839560) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 30238650327047) (lf 139649654702147) (lf 30238650327047) (lf 30238650327047)) (node (lf 1614019) (lf 918844286421270600) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 738668406630473742) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 882782498684698636) (lf 3482023) (lf 3482023))) (node (node (lf 1324114369164140578) (lf 138549404860512) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7181279307) (lf 1135019267827138636) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 882795697320525860) (lf 1941613) (lf 1941613)) (node (lf 3424585) (lf 140747555258390) (lf 3424585) (lf 3424585)))) (node (node (node (lf 872488965) (lf 11677491228) (lf 936856480001867844) (lf 872488965)) (node (lf 134702322573477) (lf 1135024762163740700) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 9150485880549023481910) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 17180876870) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 112159649513604) (lf 11678351523) (lf 112159649513604) (lf 112159649513604)) (node (lf 1007679) (lf 963886874261880862) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 1130511267736879112) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 1153012773199069192) (lf 1024123) (lf 1024123))) (node (node (lf 12416376969) (lf 954870335600754742) (lf 12416376969) (lf 12416376969)) (node (lf 125908377247941) (lf 1144030864859971668) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1130534357884059662) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 7231862345302922264590) (lf 3391773) (lf 3391773))) (node (node (lf 101716168335525) (lf 112155286552604) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827885064449117683724) (lf 1144052855360962684) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 1130511269750145062) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3178841) (lf 828752497295687716) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 136352529055772) (lf 1071964470836396100) (lf 13221601413)) (node (lf 65424633159703) (lf 136350717116446) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 1135017065582428232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538359) (lf 129752774836312) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 106505) (lf 117659287601187) (lf 106505) (lf 106505)) (node (lf 2056347) (lf 98967590600756) (lf 2056347) (lf 2056347)) (node (lf 53332690018385) (lf 1130537656016338952) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445872513900345131196) (lf 1098953083654291464) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551816850382935736334) (lf 1135017065582231619) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535120453701) (lf 117659422523478) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1044920335634071572) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 1153035863346249742) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 138549740404764) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1135007173333450806) (lf 130305886822541) (lf 130305886822541)) (node (lf 909417) (lf 1130511270958104632) (lf 909417) (lf 909417)) (node (lf 3162467) (lf 8707800041680603316260) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134560903) (lf 116561319460894) (lf 134148203937862) (lf 10134560903)) (node (lf 9076626847213796245654) (lf 109962840309790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 9372081008709192351820) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9150697582724241866934) (lf 140754334580840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190509573) (lf 107214464729140) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564855) (lf 11678318688) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 85221546967052) (lf 1892581) (lf 1892581)) (node (lf 141304359002361) (lf 639588118806249484) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10773348927598900822020) (lf 116561319559252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 954863188104085558) (lf 57730333810761) (lf 57730333810761)) (node (lf 1117020816129425576) (lf 85222218055702) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 1153055654958497812) (lf 3359035) (lf 3359035))) (node (node (lf 8707709974640019669132) (lf 116559910174748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065159822) (lf 1135023666007867476) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727329415253) (lf 107762541969476) (lf 68727329415253) (lf 68727329415253)) (node (lf 3252619) (lf 7674728331454972461094) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 140749836959800) (lf 1335429)) (node (lf 8929043885775664726162) (lf 1144024264971190300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 918833286473154612) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 138002668585030) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624254603) (lf 116559507521571) (lf 140753326932056) (lf 13624254603)) (node (lf 1515701) (lf 100062001020958) (lf 1515701) (lf 1515701)) (node (lf 1728667) (lf 1130480481410842632) (lf 1728667) (lf 1728667)) (node (lf 136905775554745) (lf 1152998479547695112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10256777044238822162438) (lf 918841538447507508) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 46734412161093) (lf 1117002670025932872) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1130494775464869902) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1044912086343942156) (lf 3211529) (lf 3211529))) (node (node (lf 96218610196615) (lf 1135043453861691459) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 1117009267364134996) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 90170356072484) (lf 8389501005) (lf 8389501005)) (node (lf 3293515) (lf 140747555405846) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 107214597963804) (lf 1098986069003124804) (lf 1409392645)) (node (lf 6936804533563976614036) (lf 139646433230876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 9298113876334496874550) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511255) (lf 1044949473161969744) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112161729912964) (lf 107214464712756) (lf 112161729912964) (lf 112161729912964)) (node (lf 1548459) (lf 1144030862041055262) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 1130517864806744072) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 828737104132898824) (lf 2056435) (lf 2056435))) (node (node (lf 1515657) (lf 1135007169977540662) (lf 1515657) (lf 1515657)) (node (lf 7822338331541218279556) (lf 1144031964371599446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 738675560972320788) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8560027918612425900046) (lf 3522845) (lf 3522845))) (node (node (lf 128105521160359) (lf 136347495153692) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 954862088726675508) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718443) (lf 1130517866820010022) (lf 17114718443) (lf 17114718443)) (node (lf 3342681) (lf 882795691616272420) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7231862348606289805445) (lf 139651063988252) (lf 9076861041537218084932) (lf 7231862348606289805445)) (node (lf 93696104730988573316399126) (lf 98967589650462) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135254360342678) (lf 9372081006510169096264) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775440087) (lf 138005084799064) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1225023080049508360) (lf 11543511107) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8389107765) (lf 116559776645204) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 140754333794312) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902529118) (lf 1153035862943596552) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 954875284275494988) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 139649655079038) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365787996326) (lf 1130534358286712852) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309867) (lf 9076861011850404134926) (lf 3309867) (lf 3309867))) (node (node (lf 15772000427) (lf 100067101294620) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 1117002670428586056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893009) (lf 1130517868027969592) (lf 893009) (lf 893009)) (node (lf 3342691) (lf 1153035864822644772) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 6442999838) (lf 140753863868486) (lf 11208417415)) (node (lf 66524279136309) (lf 11677728798) (lf 66524279136309) (lf 66524279136309)) (node (lf 761939) (lf 1117009263874277460) (lf 761939) (lf 761939)) (node (lf 66528440393833) (lf 1130537662727225452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981059645083369476) (lf 116561320198228) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114325175) (lf 900818892795478068) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 1044920335097200652) (lf 1876131) (lf 1876131)) (node (lf 141304291885304) (lf 1153003977374351372) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877768) (lf 1135007173199233078) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020815994978472) (lf 137998776336406) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3350935) (lf 7674584207470803320854) (lf 3350935) (lf 3350935))) (node (node (lf 131403384971407) (lf 138550143057948) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 1135024765519495254) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 107762542116932) (lf 66528305913909) (lf 66528305913909)) (node (lf 3424633) (lf 140748629000230) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 1107976775717814310) (lf 155653)) (node (lf 1071961176664260750) (lf 1116991671687872540) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 1135043457217167480) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187077582258228) (lf 1130533261996294212) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13490004103) (lf 138551552344094) (lf 8707908152260916215888) (lf 13490004103)) (node (lf 12416639157) (lf 900818886352863262) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 9372081013107238862932) (lf 1827037) (lf 1827037)) (node (lf 66528440164409) (lf 1108016360619688046) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14295408773) (lf 11677728835) (lf 14295408773) (lf 14295408773)) (node (lf 2105529) (lf 900819992307105846) (lf 2105529) (lf 2105529)) (node (lf 1990891) (lf 1130537656284774412) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1153011673955860492) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 1117010368419266646) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035209) (lf 1117002670294368328) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960523) (lf 1130537656955863062) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 1153011674626949142) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597575) (lf 13086474268) (lf 1153035866164822072) (lf 1597575)) (node (lf 64325255864341) (lf 1135019264605519900) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 9298122882434240004148) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 129752774836294) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1946263563) (lf 136350717468792) (lf 9076897092324469669996) (lf 1946263563)) (node (lf 1515689) (lf 1135017065582231582) (lf 1515689) (lf 1515689)) (node (lf 6510321749) (lf 738675560167014408) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283577) (lf 666607517547266056) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 1135014320561684532) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 112161461108812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 137998239318030) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 9076861010750892507148) (lf 3195157) (lf 3195157))) (node (node (lf 127005875364007) (lf 1144052856904466556) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1135024765385277526) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 1071946881670430756) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490125) (lf 7674593222366639472676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 116561319460892) (lf 8707800059272789360708) (lf 4630814725)) (node (lf 9002857885867424645268) (lf 11678318622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1116992771199860790) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975162455) (lf 1130534362313244752) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11745222791) (lf 112161729380387) (lf 11745222791) (lf 11745222791)) (node (lf 1564827) (lf 136347495694366) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1044920334828765192) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675216444) (lf 8560172030501967134728) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269899) (lf 954873085252239432) (lf 1269899) (lf 1269899)) (node (lf 47833655336967) (lf 1144050656069271672) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927751) (lf 882790749048438804) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 7674674275065304383502) (lf 3522847) (lf 3522847))) (node (node (lf 128105521160329) (lf 100066832859164) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 1144013273076580404) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 1130533259983028262) (lf 16040911023) (lf 16040911023)) (node (lf 3318163) (lf 90165859631140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 11677229086) (lf 1062963868517138502) (lf 1543626759)) (node (lf 135801968418983) (lf 117659287601182) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 9298122895628379537484) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310323415) (lf 1062977065811017832) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12013723795) (lf 138550008840227) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 139649520828542) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 738675560435449868) (lf 942181) (lf 942181)) (node (lf 141304358953183) (lf 140746615881736) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1368227) (lf 1117004870861127756) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 963869287847215156) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 1130493676490096662) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 738671708655091732) (lf 3359031) (lf 3359031))) (node (node (lf 130303739125925) (lf 11543511068) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966988943) (lf 112161863761996) (lf 14966988943) (lf 14966988943)) (node (lf 16443662547) (lf 1130533261190987832) (lf 16443662547) (lf 16443662547)) (node (lf 3285391) (lf 1107975676206186532) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3506557) (lf 1153055656166457382) (lf 548871)) (node (lf 3691421747) (lf 963870381587218460) (lf 3691421747) (lf 3691421747)) (node (lf 14027423944) (lf 7527091336166825705524) (lf 14027423944) (lf 14027423944)) (node (lf 136905641320661) (lf 1107993270875504708) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13490266249) (lf 13087637672) (lf 9076861048134287851600) (lf 13490266249)) (node (lf 12416639145) (lf 98962489376798) (lf 12416639145) (lf 12416639145)) (node (lf 1810587) (lf 9372062999808240975958) (lf 1810587) (lf 1810587)) (node (lf 66527500640313) (lf 1130538762775740532) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 138550143057987) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1116992774421282870) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 140754333827084) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 828739303156154380) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 1144031966183538774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309112456) (lf 963882481986748492) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040943819) (lf 747687708499165220) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 882787996242837526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 13087637532) (lf 1153051259327840312) (lf 1597587)) (node (lf 93091568025198314593337380) (lf 1144030862041055260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 1144013269855109172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618513076) (lf 134150821412934) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112711552835723) (lf 139649252352126) (lf 112711552835723) (lf 112711552835723)) (node (lf 516157) (lf 1117004865827602462) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 828747552714588168) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 7674584199774221926408) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416376981) (lf 900827140072210486) (lf 12416376981) (lf 12416376981)) (node (lf 125907840344261) (lf 963886879764824148) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1044920335231418382) (lf 15638241445) (lf 15638241445)) (node (lf 3277079) (lf 6051207674188580175886) (lf 3277079) (lf 3277079))) (node (node (lf 8486285992611741450374) (lf 98959536406556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 139649520484448) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 828753601303609382) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359063) (lf 7231952429390097743908) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 6442999836) (lf 1153035866970128452) (lf 13221568645)) (node (lf 65424767508519) (lf 116559507521566) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 7896125307828606435400) (lf 65426780905495) (lf 65426780905495)) (node (lf 113038991888536552793096246) (lf 1130538760359821392) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5435940877) (lf 116559775957027) (lf 5435940877) (lf 5435940877)) (node (lf 2056371) (lf 1144050653250650142) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 1071941932593037320) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 74772696842248) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164998020038606860) (lf 109964249792584) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98531217821732469624815622) (lf 109962841129032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1130517865612050452) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 882783598196326414) (lf 3309861) (lf 3309861))) (node (node (lf 8560118005452542083208) (lf 117659019165724) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323533) (lf 963870387493060662) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 1130538757541249062) (lf 7449976913) (lf 7449976913)) (node (lf 3473761) (lf 140748494782500) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764917767) (lf 112155286855710) (lf 127550328864838) (lf 4764917767)) (node (lf 7010591510958326464662) (lf 139649520484382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 1144026463994642508) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372063017957968363734) (lf 1130537662458789992) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 29139004465171) (lf 139649520484387) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228309023) (lf 112161864351820) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 1130504670935449612) (lf 843843) (lf 843843)) (node (lf 9445881521099733975230) (lf 1153055654153191432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1315079680977813508) (lf 1144026468625399884) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57730333745221) (lf 1144013272942362676) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 1130504671606538262) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178809) (lf 7674728321559367811092) (lf 3178809) (lf 3178809))) (node (node (lf 1062952877763674276) (lf 98967723868188) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783577290) (lf 963886880167477332) (lf 130856783577290) (lf 130856783577290)) (node (lf 16309182643) (lf 1107986673805738040) (lf 16309182643) (lf 16309182643)) (node (lf 3277173) (lf 828753596807315494) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1153029269094957112) (lf 1106053)) (node (lf 12282388627) (lf 1144014369366392860) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 7896107282434980642868) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 140750642700356) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5033271307) (lf 109964250382408) (lf 1071984262045827160) (lf 5033271307)) (node (lf 136901614297257) (lf 900819985864507422) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826971) (lf 1144052852273938528) (lf 1826971) (lf 1826971)) (node (lf 13872496542763149099064) (lf 630578719320277000) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 47830836371463) (lf 139651064381566) (lf 47830836371463) (lf 47830836371463)) (node (lf 1663171) (lf 954873083440300104) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 738675560569667598) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 140746884169740) (lf 3514795) (lf 3514795))) (node (node (lf 1324114368157466630) (lf 138551552344160) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12175328511995280900106) (lf 1144026467081896012) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8389501035) (lf 1130511269615927332) (lf 8389501035) (lf 8389501035)) (node (lf 3457353) (lf 936831191771381782) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 13087653916) (lf 107758045675588) (lf 1409359877)) (node (lf 101716973625493) (lf 1144031961552699420) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 7896125297933001785398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040562678857908) (lf 17181925446) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 918828891447050372) (lf 13087654060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558540946620442) (lf 116554675683358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 85221278531592) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 7231952413996934955016) (lf 1040507) (lf 1040507))) (node (node (lf 1220745) (lf 963877534855512118) (lf 1220745) (lf 1220745)) (node (lf 117111747289221) (lf 117659019247702) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 140754333843470) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 738668408912248846) (lf 3440925) (lf 3440925))) (node (node (lf 92919941079177) (lf 116553869934620) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 819754099905314868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 91269867552806) (lf 1957999) (lf 1957999)) (node (lf 3211609) (lf 8560118002699601379364) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074183301) (lf 138546787147804) (lf 1098986069003272260) (lf 11074183301)) (node (lf 93694038668630720082395158) (lf 138549740404766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135254830145746) (lf 1144024264971386952) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204444672231) (lf 138004547862616) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5435924489) (lf 117659288232022) (lf 5435924489) (lf 5435924489)) (node (lf 9224227824150015983770) (lf 100067102228534) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332555800657) (lf 1107970729612066824) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345000124) (lf 140746615734280) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960965571011592206) (lf 1135017070347386952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933166964805) (lf 11678351456) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1130531059751780372) (lf 16577847527) (lf 16577847527)) (node (lf 3260711) (lf 1044913185855569934) (lf 3260711) (lf 3260711))) (node (node (lf 1342130965958639626) (lf 139649252048924) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898132676) (lf 1144014372588208182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909393) (lf 101165472202808) (lf 909393) (lf 909393)) (node (lf 3195235) (lf 8781587017975575740452) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 117653516083230) (lf 135247849783366) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 112161863598110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457864) (lf 9150548947436481200212) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9372063017957162926262) (lf 1071986464089030764) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46732801187861) (lf 107214598946870) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 136351120162936) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 137998105100300) (lf 1925349) (lf 1925349)) (node (lf 17249067261) (lf 1152999579327774732) (lf 17249067261) (lf 17249067261))) (node (node (lf 10773348927598900822020) (lf 1117009263874179139) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852041) (lf 963870387358842934) (lf 48933703852041) (lf 48933703852041)) (node (lf 1049465172316979368) (lf 137998776188950) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391803) (lf 6125057705276382412822) (lf 3391803) (lf 3391803))) (node (node (lf 1062952877763625100) (lf 117659421818908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783577230) (lf 1144030865262624852) (lf 130856783577230) (lf 130856783577230)) (node (lf 68727329415221) (lf 138001863196740) (lf 68727329415221) (lf 68727329415221)) (node (lf 3277175) (lf 882796792335859750) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1597573) (lf 112163272884259) (lf 936849883469054008) (lf 1597573)) (node (lf 1482805) (lf 954875276826345500) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9371864822732938641460) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 10402594886) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11476787339) (lf 116561320149076) (lf 140753461166168) (lf 11476787339)) (node (lf 16711622837) (lf 1116992771199516702) (lf 16711622837) (lf 16711622837)) (node (lf 2056395) (lf 698136016694919176) (lf 2056395) (lf 2056395)) (node (lf 141303956300009) (lf 7674485120582419595272) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159251) (lf 954870335466537012) (lf 12282159251) (lf 12282159251)) (node (lf 55531042086981) (lf 1135017068535447624) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 828747553117241358) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 1071933684510818316) (lf 3260681) (lf 3260681))) (node (node (lf 127005338443943) (lf 1135043458626453624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1925323) (lf 1135023665873649748) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 137999715860516) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342667) (lf 9076861016248450646038) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 109964249595932) (lf 1107993268392083524) (lf 2483134469)) (node (lf 9002857885867424759972) (lf 1135043453861691420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 9371900852629469298742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511223) (lf 1130531063778312272) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1171471) (lf 100067101294627) (lf 1171471) (lf 1171471)) (node (lf 1548443) (lf 117654187327518) (lf 1548443) (lf 1548443)) (node (lf 138553297895628) (lf 74772696489992) (lf 138553297895628) (lf 138553297895628)) (node (lf 2056427) (lf 1153022668803866632) (lf 2056427) (lf 2056427))) (node (node (lf 101165137297544) (lf 1135014320695902262) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412634141899923931268) (lf 136350717116512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 1130493676355878932) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 8781388847497343172622) (lf 3359007) (lf 3359007))) (node (node (lf 128104447402121) (lf 138546786844700) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 963869287981432884) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 91269867700262) (lf 140203773485231) (lf 140203773485231)) (node (lf 3359067) (lf 7674728330355460833316) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 13087604766) (lf 1153051260133146692) (lf 1105927)) (node (lf 101717107859607) (lf 100067101294622) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830145686) (lf 9298113888429124780108) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775440055) (lf 135250333057112) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1204243) (lf 13087637600) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 117659288272982) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 698136016963354636) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529086) (lf 1044909887320686600) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 319523) (lf 963882483530252364) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 819754099771097140) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130537656821645332) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 6051207677487115059220) (lf 3326251) (lf 3326251))) (node (node (lf 11745452171) (lf 109962706092060) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 1135017068938100808) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860241) (lf 101165472350264) (lf 860241) (lf 860241)) (node (lf 3178857) (lf 1044925280483475492) (lf 3178857) (lf 3178857)))) (node (node (node (lf 747680011046158471) (lf 13087014942) (lf 1044949469739286608) (lf 747680011046158471)) (node (lf 171527639580724) (lf 136351119769630) (lf 171527639580724) (lf 171527639580724)) (node (lf 761931) (lf 1135023662652194900) (lf 761931) (lf 761931)) (node (lf 66528440393817) (lf 1108015261108060268) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12147925139) (lf 117659421818915) (lf 12147925139) (lf 12147925139)) (node (lf 17114325167) (lf 918833291304992820) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1130531059214909452) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7674584201973245181964) (lf 3187075) (lf 3187075))) (node (node (lf 99517145063557) (lf 1144030862041055299) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485861384) (lf 1144014372453990454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1130531059885998102) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 738672808166719510) (lf 3547567) (lf 3547567))) (node (node (lf 131403384938639) (lf 139649654702108) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 1144031964774252630) (lf 6510223437) (lf 6510223437)) (node (lf 68727329300533) (lf 138001863344196) (lf 68727329300533) (lf 68727329300533)) (node (lf 3449251) (lf 936839987864404006) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 140748629147686) (lf 548869)) (node (lf 1071961176664227982) (lf 1135006070465789980) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 663625) (lf 1144050656471924856) (lf 663625) (lf 663625)) (node (lf 112434528969722038816768052) (lf 1071964473856475204) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11342520453) (lf 139646432993310) (lf 1153049061915164752) (lf 11342520453)) (node (lf 101717107974313) (lf 918833285130780702) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 1117010363385905238) (lf 1810643) (lf 1810643)) (node (lf 66528306077785) (lf 1130538762373087342) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14295670933) (lf 13087653984) (lf 14295670933) (lf 14295670933)) (node (lf 140750240579768) (lf 918834390816620598) (lf 140750240579768) (lf 140750240579768)) (node (lf 1925315) (lf 1107970729880502284) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 7674593209172499939340) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855906) (lf 1135024762163740739) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127557309112516) (lf 1135017068803883080) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040960235) (lf 1107970730551590934) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 1153022669743390742) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 11275624476) (lf 1062950674377670712) (lf 1204363)) (node (lf 64325524299797) (lf 1144026463994478620) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972254741) (lf 9371909858729212428340) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664330421) (lf 138004547862598) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1946263557) (lf 136352529449080) (lf 1153055660864077932) (lf 1946263557)) (node (lf 16711622825) (lf 954875276826345502) (lf 16711622825) (lf 16711622825)) (node (lf 6510321741) (lf 1130493675550572552) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 1153002877594271752) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963870385950048390) (lf 1144013269854871604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 1117004869049188428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 936833944174329870) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 1153055654421626892) (lf 3277077) (lf 3277077))) (node (node (lf 127005338427527) (lf 11274534940) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162629) (lf 1144031964640034902) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1130537657895387172) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375445) (lf 747687704002871332) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 117653516083228) (lf 8781587035567761784900) (lf 9463472261)) (node (lf 1499191) (lf 100066832859166) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1135007169977778230) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162423) (lf 1098992668690514000) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 95667109314694) (lf 112161730093132) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056383) (lf 138546787385374) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 1130531058946473992) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050138345532) (lf 9002893888271801679880) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478020865789331144716) (lf 963880277192015907) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027736550504451858498) (lf 1144052855092527228) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927719) (lf 1130511268542185492) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 9002839848374808018958) (lf 3178789) (lf 3178789))) (node (node (lf 828755251310133384) (lf 109962437656604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724033677) (lf 900819992709759030) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 1130534359494672422) (lf 17114718383) (lf 17114718383)) (node (lf 3375457) (lf 1044925280483328036) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617368583) (lf 13087653918) (lf 1098992666072973382) (lf 2617368583)) (node (lf 135801968418967) (lf 11543511070) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 9371909871923351961676) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 1130533264412213352) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14161436819) (lf 138550009159804) (lf 14161436819) (lf 14161436819)) (node (lf 16980091061) (lf 98967724818484) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 747682759690207244) (lf 827459) (lf 827459)) (node (lf 141304358887647) (lf 9076861008551869251592) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1400995) (lf 1135019264605519939) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 98967590010932) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608430249) (lf 747682760361295894) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408183) (lf 747678907909849108) (lf 3408183) (lf 3408183))) (node (node (lf 130304812884133) (lf 136350985551900) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730767) (lf 1117004869451841612) (lf 16040730767) (lf 16040730767)) (node (lf 16443662515) (lf 1130534360702631992) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 140748494929956) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 882806686732550200) (lf 286739)) (node (lf 12282405043) (lf 100062001020956) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 7896026217641687826484) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 1107993268728021060) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 900812293645844612) (lf 11678318755) (lf 1153051260938453072) (lf 900812293645844612)) (node (lf 1515703) (lf 1116991671687872542) (lf 1515703) (lf 1515703)) (node (lf 1827027) (lf 9372081014206750490710) (lf 1827027) (lf 1827027)) (node (lf 13872496543863466164312) (lf 140754334679156) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30238650327059) (lf 138551552753788) (lf 30238650327059) (lf 30238650327059)) (node (lf 614467) (lf 1135007172930797622) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 698139315632504846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 8781478918390379118604) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 136350381572192) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 112161729544268) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 1130494776941264932) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 1153029266813255702) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 11677229084) (lf 1153052358839484472) (lf 7158066364012550996100)) (node (lf 93091568025198314593337364) (lf 117654187327516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 9372062981116543303732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618382004) (lf 138005084799046) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 112711552835717) (lf 139651064332414) (lf 112711552835717) (lf 112711552835717)) (node (lf 1007677) (lf 1135019264605519902) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 1130504670667014152) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315186360) (lf 1153011673687425032) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237129) (lf 918841538581725238) (lf 1237129) (lf 1237129)) (node (lf 125908377215173) (lf 1117009267095699540) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 1130531059349127182) (lf 16443613413) (lf 16443613413)) (node (lf 3326231) (lf 6125057700878335901710) (lf 3326231) (lf 3326231))) (node (node (lf 8486322021408760414342) (lf 100059182252060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 1135043457082949752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 1130504672680280102) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3424599) (lf 828752496087728164) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 13087014940) (lf 1044942872669519940) (lf 10000375941)) (node (lf 65424767508503) (lf 117659019165726) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 7896161336625625464904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204444672243) (lf 127553751547992) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122889) (lf 116559776604244) (lf 122889) (lf 122889)) (node (lf 1400987) (lf 1144052852273938462) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 1130534357481406472) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527069) (lf 1044909887320539144) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663780156267462668) (lf 1117002666804314179) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 112161864384588) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 85222083985428) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 936826793724870670) (lf 3326245) (lf 3326245))) (node (node (lf 1044936279962468488) (lf 11275075612) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960629957) (lf 100067235856438) (lf 130306960629957) (lf 130306960629957)) (node (lf 909421) (lf 140754334040102) (lf 909421) (lf 909421)) (node (lf 3490145) (lf 936838888352776228) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4765048839) (lf 112163272884254) (lf 129749620555846) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 98967723868190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 9298276018015710412876) (lf 66526963769429) (lf 66526963769429)) (node (lf 9372063017957968363702) (lf 1108013062084804712) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46731190509587) (lf 139649520484419) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341879) (lf 116559910862932) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 882790748511567884) (lf 942147) (lf 942147)) (node (lf 9445881521099197104318) (lf 6051171644292049518604) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1315106070263537698) (lf 963886874261880899) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 48933166948361) (lf 900819992575541302) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835670185) (lf 882790749182656534) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211577) (lf 1153035863748902932) (lf 3211577) (lf 3211577))) (node (node (lf 1062944631225090188) (lf 100067235512348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122059750981774) (lf 116559910273108) (lf 122059750981774) (lf 122059750981774)) (node (lf 9224480056519836713138) (lf 1130538758749208632) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309941) (lf 1153022670817132582) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 936849882932101176) (lf 1138821)) (node (lf 16308953267) (lf 109957605818396) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 9150485879449511854132) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028069) (lf 140754334285892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033287691) (lf 112161460944931) (lf 1099008059235991640) (lf 5033287691)) (node (lf 16711622839) (lf 918834384642424862) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 9372081032898448162936) (lf 1728715) (lf 1728715)) (node (lf 141303956300021) (lf 7674476113383164837896) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 47832447049751) (lf 819754099167117364) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 963880282695057480) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 738668412469018638) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 8560226075896518934540) (lf 3383707) (lf 3383707))) (node (node (lf 10847144912192639614982) (lf 139648916504672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679563) (lf 963886880033259604) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 90170355925028) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195211) (lf 9002947939163911618582) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 107214463729692) (lf 1044942872669372484) (lf 2483101701)) (node (lf 134702591025317) (lf 136347495694364) (lf 134702591025317) (lf 134702591025317)) (node (lf 990909030104334484) (lf 918834385984782390) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 114359611883600) (lf 2023543) (lf 2023543))) (node (node (lf 112161729912970) (lf 98967589650467) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564861) (lf 1117009263874179102) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 137997836664840) (lf 14832804045) (lf 14832804045)) (node (lf 2072827) (lf 828737102924939272) (lf 2072827) (lf 2072827))) (node (node (lf 1515669) (lf 107214598307894) (lf 1515669) (lf 1515669)) (node (lf 125907840311429) (lf 1117010366607327318) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 698140415546802196) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 7674584203072756809742) (lf 3473693) (lf 3473693))) (node (node (lf 128104447402149) (lf 117653515780124) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 900818893198131252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735147) (lf 137999849930790) (lf 8523735147) (lf 8523735147)) (node (lf 3277145) (lf 8707691955289546227748) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 138551552344092) (lf 1107993268392230980) (lf 13221666949)) (node (lf 93696104730989123407855654) (lf 139649252048926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122060220809366) (lf 9298276015816687157320) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204444672215) (lf 138004682096728) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 663565) (lf 11543511075) (lf 663565) (lf 663565)) (node (lf 1548349) (lf 109962706878536) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 1130538755527983112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513899808129212) (lf 936823495189987336) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777399830) (lf 1144024264971190339) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259987013) (lf 136351120195704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1062934734143586324) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 1071934784022446094) (lf 3309863) (lf 3309863))) (node (node (lf 11745468587) (lf 11678351388) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 963880283097710664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 138001057890360) (lf 7315726417) (lf 7315726417)) (node (lf 3228003) (lf 9002947946860493013028) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134610055) (lf 117660831105054) (lf 17180590150) (lf 10134610055)) (node (lf 9076653868811560468630) (lf 116559910174750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 9298122900026426048596) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9372058511608756486326) (lf 1130534364192292972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 46732801122309) (lf 109964250431560) (lf 46732801122309) (lf 46732801122309)) (node (lf 2089151) (lf 138550143418492) (lf 2089151) (lf 2089151)) (node (lf 1990885) (lf 936833944040112140) (lf 1990885) (lf 1990885)) (node (lf 17249067257) (lf 7674512144379207122956) (lf 17249067257) (lf 17249067257))) (node (node (lf 99517413531813) (lf 1117009268907638868) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745161) (lf 100067101638710) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150634525732254580904) (lf 936833944711200790) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506491) (lf 7231862349700968775702) (lf 3506491) (lf 3506491))) (node (node (lf 96218744414351) (lf 11677728796) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528078) (lf 117659421900886) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727597867093) (lf 936856485035114564) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309943) (lf 1153029267886997542) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1138823) (lf 116561319460899) (lf 8560226100085774745656) (lf 1138823)) (node (lf 64324987412501) (lf 963882476215304220) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369429) (lf 9371900851529957670964) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641205941) (lf 16845045830) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624270987) (lf 117660831776854) (lf 140753863868504) (lf 13624270987)) (node (lf 12416622761) (lf 1135007169977434142) (lf 12416622761) (lf 12416622761)) (node (lf 1663131) (lf 698139315229851656) (lf 1663131) (lf 1663131)) (node (lf 141303956299961) (lf 639585919782993928) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14429642899) (lf 98966986031156) (lf 14429642899) (lf 14429642899)) (node (lf 46734412128261) (lf 1144024267790205000) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1130504671069667342) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 1107962482066653196) (lf 3293449) (lf 3293449))) (node (node (lf 100616656707719) (lf 1144050653250650179) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663115) (lf 1144030865128407124) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1044925283906158628) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375437) (lf 1153055655092715542) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 112155286855708) (lf 140750642266180) (lf 4630618117)) (node (lf 9002857885867424759956) (lf 1144050653250650140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 963870382258569270) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440148023) (lf 1062963871671484496) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2080497675) (lf 107214598930486) (lf 2080497675) (lf 2080497675)) (node (lf 2056381) (lf 1117010363385823262) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 85221278679048) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 882780298453483528) (lf 2072701) (lf 2072701))) (node (node (lf 237595) (lf 1144014369366499382) (lf 237595) (lf 237595)) (node (lf 8412670170696942895236) (lf 138549740404832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 747682760227078164) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 9002749776382260445198) (lf 3408159) (lf 3408159))) (node (node (lf 101716168319113) (lf 139646432690204) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 98967724228660) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 137999850078246) (lf 16040943791) (lf 16040943791)) (node (lf 3391835) (lf 882795692824231972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006706695) (lf 11543011358) (lf 1153055658179723332) (lf 1006706695)) (node (lf 135802102669479) (lf 109962706092062) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 9371900864724097204300) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775308983) (lf 138005219033176) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1543675923) (lf 136350985551907) (lf 1543675923) (lf 1543675923)) (node (lf 1548469) (lf 11544100960) (lf 1548469) (lf 1548469)) (node (lf 1585320401457315920) (lf 698139315498287116) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902398014) (lf 1062924286098604040) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 352291) (lf 112161125564492) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 900818893063913524) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 1130538756333289492) (lf 8121032777) (lf 8121032777)) (node (lf 3375413) (lf 6789140490831622602772) (lf 3375413) (lf 3375413))) (node (node (lf 15772016811) (lf 112161729380380) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 1144024268192858184) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 138001058037816) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3211625) (lf 1062939679261392932) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 136347495456798) (lf 1062963868517204048) (lf 1122313)) (node (lf 1405189058262908980) (lf 138550143057950) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 778323) (lf 1144030862041153620) (lf 778323) (lf 778323)) (node (lf 66528440393785) (lf 1130538762238869612) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295408787) (lf 117660831826006) (lf 14295408787) (lf 14295408787)) (node (lf 2105535) (lf 954862088324022324) (lf 2105535) (lf 2105535)) (node (lf 1990887) (lf 1062934733606715404) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 738667310608580620) (lf 3195139) (lf 3195139))) (node (node (lf 125906229469349) (lf 1144030866671910996) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 918844286689706056) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 1062934734277804054) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 8560027923010472411158) (lf 3178821) (lf 3178821))) (node (node (lf 855780147877691534) (lf 954862082686615580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 136351119769696) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 1044942876092203076) (lf 68727329169461) (lf 68727329169461)) (node (lf 3187075) (lf 1153035864956862502) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 9076861025044543668262) (lf 90119)) (node (lf 8781505959233624260750) (lf 1144013269854748700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794705) (lf 1144052855495180412) (lf 794705) (lf 794705)) (node (lf 112434676557187076642734132) (lf 1130534361507938372) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13490004101) (lf 139651063988254) (lf 8781713142954398154832) (lf 13490004101)) (node (lf 12416639157) (lf 954862082686615582) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1135024762163822678) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 140754334629998) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117110136283269) (lf 136352529498232) (lf 117110136283269) (lf 117110136283269)) (node (lf 1597507) (lf 963870387090407478) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1130538755796418572) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 1153012773467504652) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 1135024766928781398) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114362699776136) (lf 1144024268058640456) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726091) (lf 1130538756467507222) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 882787995034877974) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 13087604764) (lf 140749837107256) (lf 1335435)) (node (lf 64324987297813) (lf 116554675683356) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 1116991671688233012) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 130852286480454) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5167620109) (lf 138549740724348) (lf 5167620109) (lf 5167620109)) (node (lf 2039993) (lf 963882476215304222) (lf 2039993) (lf 2039993)) (node (lf 8389402717) (lf 747682759421771784) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185273) (lf 675614716802023432) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237141) (lf 1144021519816441908) (lf 1237141) (lf 1237141)) (node (lf 97926681115943859833552900) (lf 1135019267558703180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 85221681332238) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 6051198666989325418510) (lf 3293461) (lf 3293461))) (node (node (lf 6715398561535624495238) (lf 11542970396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 136350985551968) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1130538757407031332) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391829) (lf 8560036937906308562980) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 117660831105052) (lf 9002947964452679057476) (lf 10000343173)) (node (lf 34638441930775) (lf 109962437656606) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426781003847) (lf 1144014369366736950) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 1130537660848177232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1006739465) (lf 112161729380419) (lf 1006739465) (lf 1006739465)) (node (lf 1466539) (lf 139646433230878) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1062934733338279944) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 1153029265873731592) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164980977407000588) (lf 963880282359513160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027664485213765386246) (lf 98967724851252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 85222083837972) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 1153022669206519822) (lf 3195173) (lf 3195173))) (node (node (lf 1044936279962468516) (lf 112161460944924) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306960662733) (lf 918834391219273782) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144045712696983726) (lf 1130537658029604902) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408225) (lf 1062939679261245476) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764852231) (lf 109955995164702) (lf 1107999865461932102) (lf 4764852231)) (node (lf 135802505322663) (lf 136350985551902) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 1117004865827766348) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310192311) (lf 1071984265065775208) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7748434236364146507923) (lf 138550008840259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 100067236446262) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 1130494775330652172) (lf 827427) (lf 827427)) (node (lf 9445881521099734106334) (lf 1153051256106614792) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1466531) (lf 1135019269370642508) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 1116991675178090548) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1130494776001740822) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 1153022669609173012) (lf 3424567) (lf 3424567))) (node (node (lf 130303739076749) (lf 138550008840220) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 1135019267961356364) (lf 16040681615) (lf 16040681615)) (node (lf 16577880275) (lf 1098979474550980664) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 9076861023945032040484) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 7674728341350577111096) (lf 548883)) (node (lf 12148170899) (lf 1116992771199516700) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 819754094670823476) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 1130538759554515012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1138699) (lf 100066833752118) (lf 1153055658985029712) (lf 1138699)) (node (lf 16711622839) (lf 1135006070465789982) (lf 16711622839) (lf 16711622839)) (node (lf 1827019) (lf 1135043453861691488) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466033208) (lf 140754334695542) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 47830836371475) (lf 139649654702115) (lf 47830836371475) (lf 47830836371475)) (node (lf 680003) (lf 1144014372185554998) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 698140415144149006) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 1153022669072302092) (lf 3449251) (lf 3449251))) (node (node (lf 1324087979878400006) (lf 136352529055840) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1663051) (lf 1117004869317623884) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1130504672546062372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342663) (lf 82469278236694) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 11678277660) (lf 1153055657374416952) (lf 1089541)) (node (lf 99517816152213) (lf 1117010363385823260) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 9372080995515052818484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150688575524852891828) (lf 138005219033158) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 94567463469188) (lf 11678351395) (lf 94567463469188) (lf 94567463469188)) (node (lf 516147) (lf 1144026463994478622) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 882790748243132424) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410180968632) (lf 747672310840082440) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1515671) (lf 954863182198366262) (lf 1515671) (lf 1515671)) (node (lf 125907571875973) (lf 1135023665605214292) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 1062934733740933134) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 6789140487533087719438) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707295297670) (lf 109955994861596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344237589254090412032012) (lf 1144050656337707128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 882796796832153638) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539287) (lf 7674674287159932289060) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074117765) (lf 136347495456796) (lf 1062957271447437380) (lf 11074117765)) (node (lf 65424633258007) (lf 11275075614) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 9150548940839411433544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775538391) (lf 138004279394392) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 663567) (lf 116561320181844) (lf 663567) (lf 663567)) (node (lf 2056363) (lf 11678351528) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 1098963530357309448) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345131228) (lf 1062924286098456584) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636696838159) (lf 1117002671837872200) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 116559910895700) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 137998642118676) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 8560226076996030562318) (lf 3162407) (lf 3162407))) (node (node (lf 1044936279962452104) (lf 136350717116444) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121509793800333) (lf 1116992774823936054) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 882806692436803640) (lf 7449944145) (lf 7449944145)) (node (lf 3514795) (lf 8560226089090658467876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 116553870237726) (lf 130849266401350) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 100067235512350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 9372062994310682837068) (lf 66526963769417) (lf 66526963769417)) (node (lf 9372063017957968232630) (lf 1130538761970434152) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29139004465157) (lf 139651064365182) (lf 29139004465157) (lf 29139004465157)) (node (lf 8523341855) (lf 117659422490710) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 1130511268005314572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 7674485122781442850828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1315106069256880132) (lf 963886881576763476) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259970569) (lf 918834391085056054) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1130511268676403222) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277113) (lf 9076861015148939018260) (lf 3277113) (lf 3277113))) (node (node (lf 1062952877763674252) (lf 112161863598108) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130855844003982) (lf 1117009267498352724) (lf 130855844003982) (lf 130855844003982)) (node (lf 2007157) (lf 140754334187576) (lf 2007157) (lf 2007157)) (node (lf 3211639) (lf 882796791127900198) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 101160975908920) (lf 1204357)) (node (lf 16308920467) (lf 1135017065582231580) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 9371846808334429126708) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028053) (lf 114359611818054) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9597722763) (lf 112163273637964) (lf 1108015258624950360) (lf 9597722763)) (node (lf 12416622761) (lf 963870381587218462) (lf 12416622761) (lf 12416622761)) (node (lf 2056403) (lf 698134917183275016) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 630578720528236552) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10256777031044682629126) (lf 900827139937992756) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 109962437853256) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 747682759824424974) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1153035863212032012) (lf 3178761) (lf 3178761))) (node (node (lf 100617059377319) (lf 139651063988320) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772262603) (lf 116559776055380) (lf 15772262603) (lf 15772262603)) (node (lf 8389501029) (lf 137999715713060) (lf 8389501029) (lf 8389501029)) (node (lf 3244363) (lf 1153035863883120662) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 100060054863900) (lf 1062957271447289924) (lf 4630585349)) (node (lf 134702322458773) (lf 138546787385372) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 9371864823832450269238) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511283) (lf 138002668650576) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 918828891447050372) (lf 98967590559796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548467) (lf 1135023662652096542) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 936833943771676680) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 7674674271766769500168) (lf 2089211) (lf 2089211))) (node (node (lf 12416360585) (lf 1116999922186387510) (lf 12416360585) (lf 12416360585)) (node (lf 8412670172896167502018) (lf 1135024765116842070) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1130485979774369812) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 738668410120208398) (lf 3490077) (lf 3490077))) (node (node (lf 101716168335497) (lf 6442696732) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082885) (lf 918833291707646004) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 936839992360697894) (lf 8523735143) (lf 8523735143)) (node (lf 3293529) (lf 1153022670682914852) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13221798021) (lf 139646432993308) (lf 140750642413636) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 11678351390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 9372062992111659581512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 134148673929304) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 663561) (lf 11544060000) (lf 663561) (lf 663561)) (node (lf 4094074909) (lf 112161730134092) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 140747891343368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 8560226073697495678984) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399822) (lf 1144024269602144328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 138550143451260) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130533258775068692) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 140747018534926) (lf 3326247) (lf 3326247))) (node (node (lf 11611234443) (lf 98967589650460) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 109962840506440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893033) (lf 936849887965347896) (lf 893033) (lf 893033)) (node (lf 3309923) (lf 9076734923155465437220) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 10939531294) (lf 1108015258624950342) (lf 11208351879)) (node (lf 1515577) (lf 117659421818910) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 9371909876321398472788) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 1099008061853302892) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 112161863598147) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819292335) (lf 139649655046270) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 85221547114508) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 7674521151578461880332) (lf 17249050873) (lf 17249050873))) (node (node (lf 95119098552453) (lf 1135023662652096579) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877828) (lf 1116992774689718326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129196200) (lf 85222218203158) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522875) (lf 738672806958759958) (lf 3522875) (lf 3522875))) (node (node (lf 131403384971431) (lf 136351119769628) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 1117010367009980502) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1130517868833275972) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342711) (lf 91265371258918) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1204359) (lf 117660831105059) (lf 8707800052675719594040) (lf 1204359)) (node (lf 31339638464533) (lf 112156629106716) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 963869282746941492) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 127553751547974) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7453250302387237781643) (lf 11275624544) (lf 9076861061328427384936) (lf 7453250302387237781643)) (node (lf 136901614280873) (lf 963880277192015902) (lf 136901614280873) (lf 136901614280873)) (node (lf 9224371956932425629850) (lf 1130484879457419272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456441) (lf 1152999579059339272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159239) (lf 107214464090164) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943860034904130) (lf 954875282463555660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 140746884317196) (lf 3326217) (lf 3326217))) (node (node (lf 127005875314855) (lf 1144050657881211000) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 117659287683158) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1130531060825522212) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391821) (lf 6789149506826970382372) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 112163272884252) (lf 936856480538820676) (lf 2483200005)) (node (lf 9002839869819446395028) (lf 1144052852273938460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9150548930943806783542) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 1130533262801600592) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 2080497671) (lf 109962706837576) (lf 2080497671) (lf 2080497671)) (node (lf 1564851) (lf 1135024762163740702) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 74775045799944) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675347548) (lf 7674728314962298044424) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 253979) (lf 1144021519950659638) (lf 253979) (lf 253979)) (node (lf 8412670172895966150788) (lf 139649252048992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1130494775867523092) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 9076536752677232869390) (lf 3440927) (lf 3440927))) (node (node (lf 128105521160357) (lf 11544100892) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 1116991675312308276) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718439) (lf 1130531060959739942) (lf 17114718439) (lf 17114718439)) (node (lf 3490139) (lf 1153029267752779812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617319431) (lf 11544059934) (lf 114355115524166) (lf 2617319431)) (node (lf 135802102669463) (lf 112161729380382) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 963882476886474828) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421719) (lf 17180876888) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659219) (lf 136350985904248) (lf 10134659219) (lf 10134659219)) (node (lf 1548461) (lf 136350985945208) (lf 1548461) (lf 1548461)) (node (lf 1585320401323098192) (lf 1130484879725854732) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544365527102) (lf 1098953083654438920) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 417827) (lf 112163273048140) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 918833291573428276) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757368004680) (lf 140747421474836) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424565) (lf 738671707447132180) (lf 3424565) (lf 3424565))) (node (node (lf 8633859947400709554314) (lf 116559775957020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730827) (lf 954875282866208844) (lf 16040730827) (lf 16040730827)) (node (lf 7986913395) (lf 1130531062167699512) (lf 7986913395) (lf 7986913395)) (node (lf 3260777) (lf 1071946878650351652) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1188989884648439812) (lf 136352529055774) (lf 1098992666073038928) (lf 1188989884648439812)) (node (lf 171531867463734) (lf 139649654702110) (lf 171531867463734) (lf 171531867463734)) (node (lf 778315) (lf 9298276022413756923988) (lf 778315) (lf 778315)) (node (lf 66528440295513) (lf 140754334613612) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117110136283283) (lf 11677728803) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548473) (lf 98967321575476) (lf 1548473) (lf 1548473)) (node (lf 1892547) (lf 1071941932861472780) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 8560027917512914272268) (lf 3219847) (lf 3219847))) (node (node (lf 125905424130181) (lf 117660831187030) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455598217) (lf 954873083708735560) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742795) (lf 1130534358420930582) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 8707601875600417259542) (lf 3195205) (lf 3195205))) (node (node (lf 1071961176664260774) (lf 963869282075574300) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 663629) (lf 138550143058016) (lf 663629) (lf 663629)) (node (lf 112434676557187077582389332) (lf 1130531062973005892) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3219847) (lf 1062940778773020710) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p33839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc928f3c24b0f861d5490645b1a3ce1b240ea90cb0b6148560dc8570a4271a9c7ec521183ba0b4a8bcd1790efd483e01b91d4a41b056c2a58194a28315448a0520b8e3e1de43c79186a4130c2c2a384410695481e34d8fd8a40b177c32551c98a7e092434591c922ee47da8f5d1eb00fd480e3fe92018e2e01fa8ffd1070f1147f63e18754a3f7154c370919f23f3140c2e351f78a22157a8fad1ef0abd47ce2af91f1a30a47be8b587daa3db00cc0938f60a3cf1b242d585030c514756184851f08460c927e9c3871d560d3c8f38fd31f8201848f6807f005e07d48ea51ed8a8601848f5c71f23d31de43c79184a3cf3aac0fd91e5819a3cd21a3c30b068d07d60668f35232e07d48d883d105be07aa22dc30b0f160d1a22cc459091a116a8f1c41108ad47862f085330a19477e0998f60a3bb109419251dba3a2474c08c50bb862242ea8ecc03700fd475e0269196a3ab00d40188efaa3a746f43c551d18a8e112c1a551cfa36a01843f0871d80fe09ce3e1871c84e309c415f8272a39b149c3528574a2c705648b151cb8c5208442d851c982b6471e29f8069032947162f086990ce1470e0ad80dd049206548e0c119237f1d4c8dec7e30e55090e0bd8107047f090c15b823ea37704fc35984c105de1b748588154a373132c229510b85f6442a319c37d0a5215ba316c39507d916c631984f50c5916be2d884f30b5d46de1f983eb013a03128dac53d0abd46ce29b818aa363025c05751af8442457a8d6c2f704d546ae285802ca35313c4810c4f30b8d407e80e90210b92407a8d3c7fd0f0e46120b7c159007605ba8d2c5e1233d468e04b80c48ce7025c059466f8cde13f4339511182c606be2ab81ae90330bcc888477790320acc3bd8776a34320543b3c7fb0ecd467e2a986e10cd946760f581f303ae02c28cdc66d0cd609a422a519984be11528cbc097016146560a180b0a327104c2f651918f121fa63ff87e8a31f05940eb802ca31b1b842e3518b849606528c4c0210a19461e2a5918586160d228c1c30b00da0d2a8c0c7490fd71f8c3f5517f841a0b4a8bec1630aaa14328bdc06f22b51d1e3a391798ffe1c628bbc7d10fb5203e3c387fd0e2d1e9640788110f4945d60ea81fca2e737a410f8d5aa2e3171406283ec900715342b8417382b243f40b9470d90061c343fcc7c709b11c3e38787f8a2df129c35f432386120c8a8b6c30b068945ae3fe8786a2d3122c24e83d4a2cf092c581516582b205ba35fc6b10d7d1b0635882d90d81178e35c85e3093d458e10f8517007e05c28b0c51506d6157a8afc15b00d209240c9915d84fa1d3e3a787fd0ed5456e0ea809b018902e631286d2816b02d400a80b8a2b312d419483d4a2af0bd435b864d0dea1baa23dc6210c1e14321dac6b30c721b621d8c3b108f60ed28aac4a308d613528a9c2f50dd9454622887ad0e7d453e09e84d9084e052236ac4b90da945361cd86bb099e16e437682c10b1d452e35a86d30daa1784296850ca29305840248535046a06f40c446ff8e321bf600886ff0df9451e35b864d0dd612342f650f589b61b7c005d0af0f890006005800121e9451617d86eea28714ac0da8572a283058c12d81b9035944fe28b816e8e4f0be437447078e0e1c9a89ec551035944ee04d81f50189449e0058001224d44e610a82d2a26f12d41ec5135841a09b23dad1290ed91c0e38187b508e51bbe35b86eea2671f8c3b750f3862243ca898c31102c2015c016512f8822127a879c33f08120cf2004c009000243ca391c7ff0e4544b689487dca25714dc02b833a8f071f0c3c150f381f243cc23951298ffe1d1a3a6c0e105a51c2e385874c813f050c04f51278a2a157c8758324a1eb11cc87a8324a1ff1f8c3da473ba1fe1cea891c163224544960bb802ca24706b42a88388a24312cc2548ba8a22b445439d511f8b66080a38ac73b0e2a44763e284daa2371adc0d785550aae1bba88cc5570359445e0b181aea22b20443e2511381fa040c016511183aa080a887c4b50869440e23f847b05620aac881510da202136a885c6b7099e171437647258fc61c92879d0f30e45442635a86d4a20f1ffc3bf47ab90221eaa882c7310f8d440e26d86c5220342d43e350ff902220023d6c70f0f5943f63c187c30e9543ee25c83daa1f30b7c86950f788e643d63bf90f38ffe1eca878c75f0ff61cca877c2a50ada1ab2374c6b70dd143b600580010a2a0c8c2af90eb8efe1ffc3ee50e98bee0b6436150e78ebe1fec40350e583aa07fa871c1d50b4a15e60bc81ea8aef15dc2788578a1c307a41698169041208aa86fc7131015437605090db8b22434a549c5530cd91f961778a928e231c443f250d9a15e2002867c2d7219d435e13a82c7040d43560b2816705a5434e0ea81eea1a31ad417385a70dad42f635890bca19f1ac425985f70d851cc64028730a19b0b8c0ea817521960f2c0f550cb82ea0b8c0f450c986260c5424f50c7881e1142862c0e90bde10da861c20d2183075417182d2a17f04f42598148a17b12cc36150bb8a660cf285cc7450fa31ff43a746fb8df61f4427740df81be00b285bc411086d42d64028802a167204439d50b1902e1d063e78740a15f204440750ad814207ba855c2b704d91cde17181ea8e271c4c39b44df814e2e3a26ec4df08ee1372854c58f059a127a853c39b07d5) (ReplayFast.packedGroup 6 0x3ee429f81f29fab019c0368f2c9f830f1419d4f79858e0b0413643458a7a0c2c8fa834483e70dac8754003869204b400141958a7e056c92e819480073de4001806b1f8107b60f682b903e53f3624383f09f7701cc0464faf80d2056c79a91bf238d3e8e1b591dc9ec301048ee47fd8a5e484a3d8c2f721851d5e3bc875680070d2409980028f0f0e541ec472b8aa648d219ec53d23d1000e0018139069106b6266914480073d840018fc10a7a3ebc7e681ad1f4649848e141ad9f82000c7d78fcd0d160d7c7b0853d06160d240b1807324c23de406e844323b60d2c7eb87870f16155c3fe87e30f621cac2398f350836109c21282451faa3eec0d685330622012c045833ca4c304b41a451c39ef2110c8e150eb8082458487591dca4bf1a040fa925da2ee157a88cc16304d244628edc30b23b5496e24a845c9d57058c75552598856495e3e387a7900a1e9a8eec3090a2a4772903c30b240d47162ab825d23890c961848324a4ab056c0ca522582b614fc912524785ca0b4a91ac6e10cd506be03c816304d206ba910c53d2309486628986852369482e060802ca40f110c1a552038a7e064a1a4c3491f813f4629e91f09d57155c90c43499d56018400183630a7a0c2c7e88348a1eb17148a24fd180060d8c3c387fd0e2e01fc90585d71fa13f668bc807e9f9f070c2bb47f78eae13bc3bc87d88feb01a48e147d3896a10da2a4c05f0a9219f43fa476f898243d2006c5410019000e7e080030ede3f341b092548edf1dbc7e08fcf00063f341b08eab1f5e1fdc2a887d31f451fde0018fcd06a63eec7e7834f06c23aac7d7867723be3e8c036854b24063f5c220824b03ea1d5c3bc87f70c96177c7ec5203a40e3f3a8efc52907e706ec2b943ef87de123c1f94771849645740fa476f9f820c2c0018fcf0ee23f341b083530ede3aac7dd8fa303864884036854b0a9e04c409b8fd71ef23d8422080dd04a2046439587e30f160d328e0c2510896470490647719f82000c7e68faf0ee23e8c1b08eab0fa7491c2a5806d0886470c8ef47719f9a1dbe0018fcf06c20d4c75592351f751cb6408877105651c6e38d876e801b15f432587ef0fee1ffc3bc87d30e5a13bc00681188e371f8c38d513d8ad21432001c003240604e489e525181ba109402080f8a49f109c239513da27a000a0c9c15b032548ee2f0866aa27b480c097913d1f46480c02d8f791d563f042a5830b1f9a110c1a587870ffa1c5c91d5229806601fa901cfc1245201cc038805b1f46152c7d78f790616480a8f2c44323c94916292921aa4533aac7e0805b245201e47d181271ec200cc91c52299f5e3f0402d8f791f9a110c8f2913d1f45479618591e4a27b44f475551db889609348ed51e58a9649443dc513d80ee47923dcc24924191dfe184877e887b01a42a491c28007000c7558fcf027204b47e0913d07023eec7e6808b1f5e3de40358443087a1ee433b92588f733ebc7e0913d01163de421e8fcd088601ac1c08fbb06161ee48ef443d848a092421e47b98f721ca4287924ea27b491c7d7806b227a023400c804b008e3eec7b092290cee495c7e68fa3088615440d682450f7148a689e808d008e3d840258fbb003201ac1858fcd088648a47d1854b238548a62a881ad0aea09142878728a27b01ac92247f583ea177c32592290ead1ede32e8270887b3e8c0b1913c887310e4242843c8eff109402084730f661edc3ff87c30efe1fd419284e30c95462e036918aa4b3477c3dcc0dd084a0464239872d0ef21ee292bcfaf0492152c035830b1f9a110c1a5878b0fc61cac08c80dd23bd495609c8eaaa4a70c4419e5251a3fa0d2a927c6831fae49362a78570a49712542478452a40709247e6844324060d2a924c2c703f9491618581bb1f46056c2a58249248a065290fc77f0ffe01b490f5247825a3de2922c7570ef21e3c1a584431f9948d62a881bb24430e0491047298082109406e832502321df43fe87288007000c7e744e789ce1384912c2490329484e18880512469479e3c692250c95462e90491fd03eb056c8c540038006484c7e08003240e3f5c7d7806103ea48fc7d191e70f19490e2948570a3db10fc3374f3581ba0462001c0031f813bee27f85010059000e03080031fae3bec7d192431ef247b479a5243861609448e89203a41a47f68fe878c9e6b000c7eb8061240648fa77dc0031fae07d603080cd01a23cd477d923f0f0e1ff438b9241005e00dc7dd81f523454906030807ea47f151c8c2523d80be01fa91ac3d10675482e0688efb006e00cc7dd8f6107a248d27e9c3cf077a127a001cfc11fa63e8c02f8fcd2416017c0018faf247704d403f80331ec1000e02f800288b7132c24f400380fe000c22d91ed1ef1116e02f82490886046439587e308b548e68c39203a4061e1a7e9cfd31f8148de2a19184a46b013406691971e693f4e06680d11e6a3f4c77d5233809a02c27e9cfcd00c2153c03e8fd31f760e1c01b856f00fe149c38c8fd50ffe1dfc8ea4fd38a9e14a42b78fd3234547a68f48756a46315442b8522f80c24612916c64d0a1948ae030920884cf133c377426384c6099c16952298ef21fda913c7ff0fa613ba912c7c30fe9488e0b181aca44314a42ba521f8f12461a7eccfd50d423f6290ec15b00be462e2a4918aa43716142d6521984ba06b290bc309006e)) (q (ReplayFast.packedGroup 6 0x497c799925f1e5a045c1a7808b1e6e1ca479d8543025a3cac03584431f6a1e2c8de8073026604e47938f2f1e6a091412692230aae3cfa798cf6322d91ca679b808b061601cc1a7855524460914099812d1e4e3cac03584431e6a46f43c58fb509c214f43948f3907023cc27dac06b240d3ece304850c8eff1a0c3bf4fad8bbe475432587bd0f013eae3e284d89f4f13643ca87c69f43083411c4f9f83ba14327c0c5db00053dfe249849d07d93df6218833e9ebf14f428a91f29e5b497c79b925f025a3cac79681171e66152c7ea834f08860d2c3c787570f723d7a7bdc54d0a4a15c27bbc42508e53dd6293854f0d2e15c27b9c39507a53d8e87f878a9ec314bc19f4f5f82723cba7aec06924493d6e3cc872e8e57178434a872a9e7b45ac8a141958a2a1a2c0ca4d118a261a1c2af44758a3e0c92238d25523fa0d2a1f9c04b0a520cea08bc3f3022e0114096847124be3cac79b8f33088601ac09981391e4e134c7978f2d0492152c79a91d3069511c61f98117008a04b40018d1124be3cac79c8f371e6614f4221806b06961e2c87f8407233611c423a8f31084619fc3458f3d1e7e47147974efd88963f8a776cf7b08823e02688c13907e6045c09681331a223cac7938f2f1e723cb479b925d1e65345622187f49a23000c6888fad1eba3ecc7d88f9f22861e24883877b1f561ff42ea8fb49a2334440318d151f423e9c7d284430d160d1c3c590ff080e11d268ac24923b63f147e18f5f0d1647247e38fd69a233dec7bb8f5b1efa3dcc345853f228607cc8b58f750fb61ff48fb8f7e989709248ed43f3800642a408b8045000604cc09c8f610a52494c1f9833a89a706ec7dd443d8a9e1a5c91d43f3896a000c7b0920d025a47d41f791c10a9a10dc8ef922b09a60d641f98f5f1f4210f47e444d39ec63f8c90c8fc2822f045c09680032152497c7768f311e563cdc1d38f330886312c0998f27084a134c6264945a3fe0d2a269c4b509a310d424a83d4883b0e541ea43f3888611147e44117825a497c7768efd00960c440018f37022e3ce4294925307e60cea123c54b0fe9045e7958d111a2a012c799830b00d6110c29e894506961e243c591bd21fe466c26884d3026604e47938f2f01ba00e479a868b022e1bf412384730126055c20e87430901466e23a84710d0a106c8cd43f382660fbc2a683f324250ce619d83390a6610da92fc0cf0005497612484431f5d42ee21890baa46f15342b95235826610da77ecefd246a15448ef52359dfa012c294833b24a60c440999212a457153429486970add48667d287e781ba1f9a909c4b507de47041ca862d0a9a10dc1ec84cf0b0a15bc2e3860b0c2e14342d5816503d20ad40fe520d9f5a0d647d851f59ef60d647bb43998732027a8f4cd951b2e127a86bc2f721ad3bf60018efd01aa3bb277ec0cb1df9479638287549f8f1ff47e351e1a166055277eceff06e23bf28eec0652405476e8a191d1a3fa46ca855d0ab0609473e35785e10d59471e88d9142a38714bc19d51c1891a12541f6519ba4a614cc79e4fdb848a19d27b0cf611f860d6c7ed514f80ce44fe8a1854b22371e3c3ab8192a1d315540d550a9a1523f0c1a88fbca1530d941ac8fb8900b120c4024fc18e4a00427b0c37106b23f12408c68b03e5201624383ec8b6314b42d847ff8952453a3fdc55723351fce1b191ce8fe314fc92f47e780da47023f1c06d23c91f660b1911a8faf1aec85447d586223f023e7c35f24311526125854889cf01a427347cd862247823e1c30b23a11ee603687b88f83056489f40b98d6a02e21dac4c50769052609e814882a304fc0a84157827e055a363c6b10d8d05b60ac816c82d705640b5417182b205c20a5c13d0295053609e814c828b04f40a24147827a051a18fc309063d0c861848320864f0c241934155827e05520a9c13f02a5063e0ad818e86970c2c1a5419182b6064236dc6b30db51b7635986dc8db31acc36c47bf8d6243a2361c6b10d850d36185834c8d8b1ac436246df8d661b7a3bdc36b1ec11d0e3bd87428e731dec39c47978f9e1e5a3d1c7cf0f991de63e787a28e031de438047098ef21c2238fc7790e3d1d6e3e1875a8e0b1f0c382478d8f861e323d0c7e70f411e4e3f387928e431f9c39047918ff61e423afc7fb0ebd1e5640287948eb320143ac479f900a1e7a3ccc8110f311d8e40887628f7b1f8c3f947758fe21dd23b9c7ff0ee513be3ec84ee8f771f5c277479b8faa13ba240c7c109011e663dd84808f2f1efc24047958f7a12021c9c79b07251dd63cb83928ee71e541c9475b8f320e4a159c77505651d663b982b283a71d640e947018eb6074a008c70100211c1638280108e131c2400851bf80ce48da8d9c06d2419464e1b0922aa30f05848d951538d72464a8a2c51d02dd450e03691868dab1ad436a51418d6e454a89dc551228544ae03b913a81cf050407345ed8d7217b20efc16503bd1b9e35b86e68dd71adc37546ed8d6e1bb20d5c163035506a60b181a8831705840c5418982c206220c2c1610309061e0b08186834f058c0d3433986220ce219fc311067d163e35d858e8da71ad436946d18d6a1b42367c6b50d9d08660b382188daf1ad436b50bd85b642f219dc31106750cde1888336a23301e488c50f5899e43d2875c07922814346188912aa18712e48684fd79f42) (ReplayFast.packedGroup 6 0x46ee20884cb2372115431a810b23754b4e1ca83daa5a3156c35552cf852206740e252cd89960fd2965c5c50401081632a84cd0dd5080610282c104014b26265811d08ad4b1e0cb8270a573199c95c52c5832e4b0e7bc81fea583156c34644518c7211420d4c55703514afe25387bea57b106407352bb85c2442295cc12304dd4ade17784c90dbd4ad62669140813f0e7404f528381d24a0a8fcc4fd23f14ace25786c48eef1acc31d820b0eee1b7288fc0bb223d4ac62679140a55f1acc3588c58a4cb130493250e78bfa439a956c19900591146207846308a14aae30c86d2a553164436b52a7834246b294ac4c525294a96406926ca5470b642fe86c28f4b103c2318639085e1e9436e52a18a5e494a933c4c924cd4a7e21b849507b11de63bc83aca343468436e529d820a10da94dc18d04a9439e16c90e70d851cfe3b3873ea53342bc36f5297882a039a3d4c7390f514a5631c86dca52707bc948c1e90a620622947c2db09661644362528d82ea4a24945c6c903d54a260ba823aa50f104422a5285a3420952941c5ef04794a0615f823ca4ff01dc016527d90161e8c26a527b88ce137293cc2ef0dba42c40ab52778aa619aa380c0a102d207a2277c70109dd439e873822ca4eb0b1c0f55273882210ca938c2c103d549be25585f50d8549b62fa90bca1b34364361526b85e6080a12bc11504ad49a632386dca4cf0bb4932c63b0db9498e1d987a10e691de63bc880aa4c317d484a525f83d207642d451c380aa470a92ec10b0c6a09ba92ac19703f9491e2958184901f017c1b0854b00fe203c1a5522b8a4605ba87bc425008243dc19252258a5644b60248186a117474c110912c9eb3149c90c4f238086474c87e91d481bf01d406f4ee58c5e18a4106924681b7036c7728f591e460f9406b908a81c3038410c4efd80ee3bf290cc54d0d4215c27ecc0371fb2475223ac42908e911c621f824508e13bb603b8eeca42714fc3459160879f01441e7833aa41b00cc1b683dca3eb087c0b54fa38a6e3e8a850c05323e941de2f28218835706ac3d8922284b701e412d9222a0b3014c29a823703113f1628b816e8b1b14dc02b833e83bf16340ef4fa380ae494a791cfa301b63b9406b908b01a23c8c8ff9059006e41dc7e290a10a8647ae03091eaa40f469c3a251ff8a520df43ea50bb80aa42ea3eac0510fa915162a281929eb3036c77280cd1eb147d60df852b23e708cc0c451d38442474a8f7c5270d4215ba8efc5230645474e2908170a393150c8e2c3572309466e082823c872f0e5c2c75177841a09ba896c7b504f9446e2128fc89e7b3cf438b4fc581b63b947e2835700a241627e2c0db1dca0d3c1ae83571f8943a610f8249212e1d3e3a7827aa147010410f8170a13f10fc1a6509780d2092492a502986aa01ac7af50078a6a06227f3c04306aa05c489691b49faf083417b826e9fab120c22b4fc785c6434a7cdc105216d3dbe08e80e69e67064c8bb91609cfb104422d41738086148c1ee821f02e52516036854b03250f762128324836f0dac7e440db825a036a0cac7b50501036e83b8f9b01b63d6403181951e46011484b84431cfa0f74803807309a6023484f81b7036614f41af90291fce0d2c345851712890f762218063008a152c799909f1ede1e3c3ab83dc9edf110c1a58f6f06a63f1684590590a521f52799c54b06be3d8a73ec34f1f36110c7ac80631cfa427c29e834b0f12441c7e2908b06fe41643bd8f329f8b39f42ed909e9cfb3d641c180cf21150f763dc83dc81b7065479180451f36425c03780db011a0d3c73e900700d241dc221854b1ec7446c1a54e7da0ee01bc06d8eed214206547918045011a0d3c7cd90971cfa39ec03584430a860d2c3c491071ec6427c1c08fc520b23f9c291804306460e7c8cb40db8116036a4a2d1ef2369036e84b81951e460f740378045012e3e6c4a286770d161a2484f90a30376149c80380690492063c3a991bd01b615ba7b7c44306b20d2a06dc4ff0a02036c0164f2f8a9a15ba4a2c0451f362514797876d0ed644a43e88fc71ede427c0dd900700d2063a7b7cf6f1fcd3f1e03782450492401c2698efd1f473d8c84f4f2f9fce3cbc1228fa30492427c0dd90069f4709dc037855b038e3bf47b14f6fa2c63cca797c27d043e3cca4a2c09700de06f40d981c12052401c84f80690a7e4894124868b0ea61f448de87db22c2416489880db81b604642219076832b3e6c84b80c91eb225147e3819520b2012c09c813320523dbc06e80391e5e3f9c10f816b0e921c9407c841b084e494c29990a29e5f06cc8038f2f20ed06567e3803d1f4604e409990291ede10947e48fe7036607048038195213d3f26291916521fa0c927e3c06f01420234025804920b207b456a8fa386a641da4a2d0971f3603247ac806f011625127b1c5d1214125161a780d521163d8c1c1813320ee416484f8f6f00d6110c01e853d128a3e8a7e2c5510a56488c0d581890f62061a7ddc53703113d8e025837f01193cfe29b81869e773ed422187038e061e2a79cc041061203747e092509e6704cc7b74f2f8a9604e4096813320523e6c68a8f6e832b01a4124819487bb04e481443d787ae121c1ee4f2d8886151c126877e9e57152c03691c69e4f10741ca848307d53bf60fd8555222d3bb60fd90e88e533bb42218efc822f))) (q (q (ReplayFast.packedGroup 6 0x7fc0298c9d19a632cc65784930916126465e8453086a10942208bea830b0614980857a830b050c0a082bb059a041c0f491312636050c0a082bb059a041c0f491310112149498082c3059203140ff8551227606d42b891230cee0a54182869b04de049c0688ced19e233dc6828cdd00c21094381410781124c040c2810701a233b467f803719e201841ab8543230a1e3c38f92f48af7127424983f4866f07fc8d383f4836f1a9490a41858a4a122c24c83c306fa470c19b85ad0b5e13ec0db8632820f4c0464b82cd0586491c98080890a4a325c0c285af0b5615ec27d8d01243210242b981430282022429285ab0a0e14140168503036a016466b86a10b62041c3154d01995e332c97b839f1966150c8e381b91a01471e97c81b5238d4be66558ccf0a3e00f418482bb0592328c11d8159044205bc5b487450e961bec3c185f1064d4bde16682c3248f07fc90cd1a7243106166578525059a0b0c245849925f24c740ff9247037e06148508ccf193a10ec2148b4ea48f335c3648cab195e122c24c8ccf238e4bdc029817b193a10ec21482231771471e15d82c9248e471c029823ca63b0aec1648551036a15c492391c724461864029828904794be66658ca3263a4c9c2928ca325f24c741cf85ad0af6148c0ac830924561d149958cd726521bec2a18cb2a657124c24c81b91d56096c6698ca108ae32f42228adaa65332ac65182bb05921b24667823b0bbe0884669869b16ce1a2465e5327859a0b0c0ff80a713a94be665185390aa2329c659806d25f248aa98ed31d24554c9635386a50da54c76291803d0e961e0c191931d1965330e67c80d119854c8e084813aa6430b3416185c7262f0f940fe5301a6020f9498b5301a602325a98fc69b19ad4c761a98cbca6374c6c1ab836d1c354c6e6f883611bf14c6698c836f06c637c298cccb306aa32ba988c5d11c4d4c2698885d126324c2467f531981a24c4298bc0cd01a2336a989c49d09260faa988d3110ba2332a988cc972602176c65b530d81a2035c67a530b80c20d2a981c58522f94bf61888388a5f7110c4a449478282050c4a38949005946ae2978e108a7714ec33f855e9df705040a18509235538461e1833a9a1305040a18efa9a0310242b941b78c2e10da044ce11005e0aec16681ef093a122c0448cfd1a020f6c7008d09198e01240238da11aaa4bec06a8e3d0706398c7288425036d4bee7118e0513b6029c5be4e0586a63942684c08901a233f2680ccfd00964bea044ce1105760b340f7849d091638149858d011a12012c1ed930d01124c0c988838325f94c3624c848b0096011c21a849d07b60124680931307562e2498b8d4d261a351a98bc9dd05760b240798b5f262b04e411c531380964c3c988c0d51be94c3e1f280c91a3d4c3624e848b062e0d4c1ed8b7c9a133844702930b05760b340f78d011a124c061f292198192326a684c5d9196d340624e848b192e012c024804707b6175c67c8d011a124c0466e8ced0916126467b8435084a2e22684c54d070647bc6844d0199ba338c67682bb09160b2424c8d01048210ec90c530b81a23814984d309019a336a984c0d707ca33d2983d3071c2e0dcc70d530786ba0d8471a52198852089c5b04e059c22486498385cd1996012c702530785760b340f7849d09160c5c1ed85cd19fe332c1d5808515ad4c1698280570096328a982ccaf0092364290cc5cd24314b6626192d8a6070eac56b521981a233fa708ce1105760b340f781410586050c982930325ee07fc0b1802d2612486498353099056029c67e53078b9a33fa982ce1105760b340f7849d02820b0c245814307b60c44016816303fe4bda8d3c1430189384616182bb059a07bc70891a703fa4bda8e3c14102864c128d3d1c705760b340f78e11093a122c1f283d907ca05040a1930726064c041d48311226236dc70b802d0006152c03684f9228a0cec3a2834f234d4c1e1f285d919e94c160c3816109ee00b2981c14102862314464802ca6034c041d483a519d94c0667a83ab1be9471e15d82cd03de05040a191c7005a33f44149301014e2312980ccfd093a122c1ec83e5019234ba97fc9451c45471e15d82cd03de38446e08cfd06223804711803d0a9601b48e38da10a46459497cc7450fa2064a8e3c4f7030e471c73181c125f5471e6e08e2300da152c1888e0106aa471a708c49d0282122c0a18163005a0c441ed8e1125f233f297dc0d1198d4be64649219814e20aa708c48b093a0c441ed92fb1192384497c848b093a0c441ed88c91c2233b40218cf10a3a13dc2aa82bb0b32342447486d7243247bc0dd834f22ca325c3a580610e39384627b83110576122c1d585d71bfa166470888e90dae48640dd80d1195d4bee27b831125f623241d58d91030e06d497ec5d71bf94bee6718187036a4be62eb8cf8a5ef05040a188b3116200b297ac07f00c233c205cc4b705ca02e2381c4410e0648220c2c23503094bce0cb829103994bc6082829d02754bbe18a8454a5db14bc2968432a5d71aec2c5c58b093d4ba626086b3027a12a43ca52e7882210d2972c1db04054b8e30886230a194b8626092650016136296fc4fd09e218ba932c2ed24c94b7688284d8a5b7441426d448f892a123c22b52d982ae4b5e88a84d8a5ab42bc85982ef256e055c2d980bb07e9496e265925b07e9) (ReplayFast.packedGroup 6 0x370402f8e2306ae48e2672c143015d338e90f91de99c301140464cdd859a0aec0a181c1020e07ac02280ae992f483472840d3992e034c67e83f7059a0aec0f5849d0916050c05a80af00a20f4a64bc0d319fa0fdc24e81410916050c0278c9707ee127424983ed00de035c6634c97a2620f4c8ca40d3992e034c6634c97819634bc0508c9699b705040a18d24999708cc21b4cab8992055a64bc06f0111251e25982db0d89245e08a86471b0922fe22582511795203e135824915cd091e7e080f8826b195422940f7848e03dc06480cd192d03de123810701ee325c66d807700ea33c46728ce1026a33a467b85b186c21f8a09ac13519ee0cde221880e826b00cc09a8cdc81ef091c0688c9b048e034465e80d1048e041c6598077194e152c0ad830b00ea328406a8cb700b6004c16682bb092612642218455066e04d464e80dd007216c43a887550e461bf43c680a3069603dc4f0834f06a6106c0f792a1195d16c62a283e519950cde06882471942110c653854b01aa32dc083805b059a0aec16182c9195609ac12487b914161d54053878d16e630cc1a581ef06a60f0c6574247820e01c4039806f0b620cdc45f8443027204cc48b80c91a36345c1238d0c922f33a4672824719b922fe6cc8cf08b6333840648d0e866f33dc0648d26820f16c40838337011233fc0458cf4866f022408385b119fe33d415d82cd117e07a40bb8d0902f2058477d83370b3e14340de81c1036605d424982c3059212640968133221e330c1358455128620ec43489171256251c07981151a6922fe04481070b6233fc67a8141028622fc0b08049038200b466188c0917f022408385b119fe33d40a0814319c622fc460921499c7338c06481070b62022467f8cf519f2349c68f8139025a04cc6764cf9859a0b0c8d383e503fe06ec6614ced8112041c2d88cff09320cdc88783531a8e10946618089020e16c467f8cf505860b240dd826b1ae2374c6d9824916e1338e04481070b6233fc6768ce319ee33e41a98cf099f333dc6768139026633a40b98cdc866f16c40448107066e33fc0428cf4998733e4661835506d6386a67ccdf11bfa0d7c6fc4cc39aa2387a19bc14102860cdc27b84f900590cde04481070b6233fc67a82cd02820aec0a18d39005a141419b81c119850cde0a181411a7200b428280890b5a33e40a181411a7200b404481070b6233fc67a849d059a0aec24982c303d206cc6828d4d066e33fc9874d059a0a1274166849305860cda6a6c2cd058635340ff88f506aa4c426a6c3e51a9a0d546ccc0c91a41353641d80a7128133e60a181411a7200b42828089020e16c467f8cf5059a0aec6768cf10b5a07a40d981c1037a339467c8ce90a7e01b467b868b1e6534e604482cd057605842838cc299ff14bc025837f1c2133d616682bb19ea05840f4888899eb0aec166810719fe01240f48cf51a72011c0178d9919ba350c6a68fc506d626fc3a580a70f06477a6ccc4990916011c21a804905760b2456c89bf01e64c545684d39808e012403e848b09324c1469c8d99086a109456c4cff8282050c67f802c9eff110c4b74cff89ee33fc0c4885b104e16c41fb81070112164415d82c305920a6409988a1047a0c1425484c309b617bc36487c7115242d416d86c699ff0b3415d8cfe99eb041c7bf91c319e93dfe16682bb02c2006467fc1e919fd35461a98e4c9a0b0f946824cf599ea37f467c85b1020e122c24c8e1f0266393421a8d5106a610944e48b13014e102458f4d05819234aa67ac5b1020e022424e82cd09260b0c29283830ae615342a883368b6316c47bf8cf526263eb47768d049f5b041c2d88163238602249898585093a122c1ea82cd02820aec0a181b303d2021401684f70b593dfe08385b102c6470c7d68f7f037606cc8e35215810a00b28e3c5db1bfa367470f83a7007a148c8b2835121fa0c8a7bfc5b126263bb47bf4fad8b624c4c24e84931f5a3bb41f64fad820e16c40dd92149a03197413745b18b623eb468051c38282050c188804b005945a637886d28b6316c415d82cd238e07a46808107011203540a0814319ca470c8b4804b005a176c67c8381117e0d6467b51c38282050c8e18ced0a5e012c01685070b5948562ed8cf88b63141415d82cd238e07a404484f7093a122c18885b0a38f34040a1814122623eb406a8ced19ca470e1a88f2aa2470a847bd4fad81aa33c2692c161009200b2680cd011c2d34160648d249a0336dc67a81070112127416682bb0926050c036854b0192349406283eb0b86161468081e90006064c3a8875522521e347e2922b02de450c71c8df50a1e14841a7856f00964a842d586171c8934062a5806d0282050c89880491bea064c3aa878d22860d3c1aa808d038238e267fc14102862224445802c998707a42d64beb84422b423bfc29d038918ce15d848b0ade15cc99281c4836f058c0dc81b6830b132493c4107830a325c08380d5196d16c61ea85ac836f149416484990b0a3dec28686a50d3e17b20c2d30d020f4c24661930101120b3415d82c30a4a041c0f48185192e16c465981b7036a491a0dbcccb0a86050c0a09131195e00f416682c30ae2032465e8c9b234e07fc9118245036e4c7c66941b78ae219dc2b9834f08823eb466781b720b232ac3bf8c9c8b63050c0a09131059a0b0c2a8854f1a12)) (q (ReplayFast.packedGroup 6 0xe7c69c851519f23e0269cc5db1be934be6f88f2b1b5d348624e8493091612648f48f2b1b1533e60218cf89a3736dc0018e491bae35d470b8e450a8e46ba689cdf5019e347a682c003019e344a1a4c0430a46459202ec08900ba0d24682931b0c664c1a1a4c05d069203dc069808886930d2467ec0d71c2d0d2607b808900ba0d2401a803719fa346c6c84cfd81120174671c14303ce02ba1a4c05d011203dc069931301ee022468285250926161469085a90b560e7c1e581e7069218b469580d71b6e338c67e4d2b828607ec03b80c4869301f406b83489a43017407b8089028602c42d380ae9a2f008c8c44d0f881216a2686c0210046149416682c30b0a153428685730ade34342e3871d07ca06640fe4d0d89260b0c16484990c9a1bac8f785ec8e3b1274249871d0b8d33e619190fd22c91c7606183ec8c670df48d541b79a5e1c743a5405d80ba06dc0098107009e0134028802f0c66018403f87190e2e44a48b5918509c2150c8b28da28c6737c46a38d952236386a0dbc013020e014498d405d8026041c028931b0112341431985510026041c00d805d036e013c0268051005e353438c912919f2350c6c891f51b9d33e60448d050c661544009810719f207ec027804d005e03346878d0c8c6718cc0448d051a2e34846954d17802634e40668d168c67004c08380511a0a02240c6805f263618cc6908d4d0e2e1f442a281930a96389a6a6c02f00fd348600981070b0a153499085c519f118ce009810700a24c6c0c6804f01123414292807d1a420e1c2c2854d0c6634d2690c18d002634e40668f2b1a4134e616682c303fe469a67cc0190036149415d848b0b0a14342e38cf91a6b16a405685aa9a5f148c8514d2b81ae36da682c07d011203dc682834f0ffa4c6468280f701120d3c3fe8dfd06da3932693c161009e00b2682cd0501ee022470f8d271b3a013c6974d2780c2349c6fe80370a46035c0668e391a560f947338543240e4592697c0d701a638e2693c08900a2346e1e891949a1f344c88d8d269a1b03346864d0581ee343c68d802f006e176c6824d25a3e23442682cd050111346e03e8089028634942ed80b101a602bc69781e70f0a346c1a44d2f873e33dc67e4d25809e004c03e8d2522521f0406680d71a260f941a44d2580ba1e2406680d7244234841f28e1680bb050c030805f00ba36cc69081fb0189346e38587c09a1f03dc04480d72622018429e85d11c82034c017804f1b46481c3e04d05a32a33f61e583d11be933e667c8cf5229533e624982c3059212642f686c90dd533de28a832299eb16148c64ced8cce1172670d10d0d8933761e190d0992f013c64b4cc78d4e15c264bc53103ce061a5eac013008a041a069c3cb232902265ea80d31c7a33746638e230706398c29e8e51192e38040448da10a460d3c670877d220e45ac3ee8fb5236a35f434581311bc133865ea80d31c7a33746638e230706398c7288c971c0202246d0852300860d3c0a0832507ba106c6aa8047021204dc10d8de10d163f9a66ece511c46018464b8e01011236840218bd5069e124c24c8cdd1afa115403f8bd500fa325c1c48e231c0202246d0852300860d3c15d848b0e321c5c883916b241e0c948c98fb51cee106c73d85430a4e178434b843d1ce618a4370910899bb388c0308c971c0202246d0852300862f541a781271aaa0f748bc922881133374009804f0111337664b8e0117aa0d3c0698e3d19ba398c1c18cc71c4600dc0308ce119da41640da8cf500fd33b60698e3d17aa33747318383198e388c030834f1aaa33b40da922919eb3cf46e04ced97aa0d3c66e8e6301a638f47288e230706331c0308ce11aaa325c700842519da14ac0c482351bc233c49268e7a99e31a0c3814ced8cee1a5c38180da99c333747318bd501a638f47288e230706331c1a78c971c0239dc90787850e3e01848ec4cdd82c2325c7008bd50282124c2458499028633746638e511c46338473b8433084633b40418129005a35f49778f7e99db39446708e770d0a325c7008e230a7a33b2670cbd519ba331c711853d1ca2325c70091491bc21a2c6708ced83e63552670c08b20b13376711853d00c2325c700803717aa0d3c9008061192e33747004bd597aa380464bc0d31c7a336c07b4bd5992e2f5403b80731a5e03346634bd5992e2f5466380371b82331c7118e51066e35f403a80cd1a5d2f566708c97059a124c161849900de01c40fe8e231afa394422a844317a933867028e22992f022464b8e2299b701441e29194992f325c73180d31c7a33a41e28e0106aa034c71e8ce9078a38041cf8c971cc60b3415d84930932050c6708cc7008a02bc728812d03d635f422a92fb19b5338628a853d006e33841914ce9859a0aec0a180b1016a013c0f54ce180c21df466ed16b2389325e0448c97198e33746704c9781a638f404491ff1c02325c6e0805f1c460d5c89f4c97992e058c0698e3d011247fc7008e2306ae0b340a082bb0286224c016804f19cb07ac56a4c9781a638f404491ff1c0233946aa8ce91b42148c64b8dc103723784851874522d6033469783e51c4639cc03091c8992f02246728d5519d2368464b877d0fa24bfa64bc0d31c7a47fc7008523192d33a60698e3d23fe380401b8ce899cb034c71e91ff1c0200dc16682bb009a33940f58ce9836a) (ReplayFast.packedGroup 6 0x4ada98fc2fb263d4cde21386c2a66b108c8095333a1960b1c11c5331895e0ea436241a9a38211520d3c1a9034e4cbe03c8458a65b26dc55d8ab31a1a328c554529f896a4a7a995d1810c094ca633386eea64f34345c652a989164aa4017447788ee052a992c19b03fd4c8630f927f820a08fa684d27f1a1208fa98fc5c10b76461a98ec39507b63ccc7d1531987fe317a89fcb9f098e44fa98ac6d725c646b60ee91aca62745e422a5311a192452a987c17b04714c360bd823ea613040411c5307946a3434633447788ee1b72982ce1100594c06163820f02f64bfe9058202a4cf499c5ba4d75857e0b1c6ba52fb9b464be68588154a5ef368c92e8154a5eb121424a83daa5a3059c8c452cf9ce62c8a964c1a321c94ae609481c4a23f4adc88f8caaa567028469352a38d76076416952a185c6060c30e823aa4cf2e9c9338a64a53b18d4968528980de0232941c65723c149fe0c1861d047d49e60ba81c6a4d312cc362525584121cb2905c0c32415491e0a0820f2181490625982db244a052291cc5670c3a1aaa916c181020208fa915cffd1f2e09248115225a1be42f261aca0d1a1a30d290cc9f51a1a2f8a90ac32925cd483e314823ca41b0b1c0ff4fc5896a3f12903c23f1b9210e2901c2e3058e08bc0f45201896a43228fac0a11a55478626786eaa27f2dd45cf913f14c93e7e16382b9059a3e7a8efc2c7057208ea8e4c17d0116073a8e3c127047917b610885eca38b08ec11e8053030d470e46b88db0a1946be25784b3143d06b632a81aca35b0e6c2c751ab9ce62aa28c4c20f0059461e17190c121aa08442864e77896a0ca473b84329f5b19947d65179892a0faa8a8c1ff2236080a89fc11502a944c617d86b70cca19847cfd0d51f3e0b4a755c0771d55446e03b9222a18f05d40e44e5184220b4a27ac4f509e219c2120ce510481428e16990d503b214323ecc0790fb13f9e5918d0d13993f26028833e8bcf179c2864fc586520f4a7e0c5c10a193eb6330850c9f0307641cb4f7f88120f5a7bec65721e93d7e85e80e90bde10e279fc7311a193cf620491589e6710243c34f2d8b760e5a77dc115098e055273dc3291ccd39de24a83d29ce716649594e67820a10e2731c3290871394616381f09c9b194432d850c9c8b05d40e74e4183aa07aa71ec3511fa11dbe359876e99c70d546714e3986c24902713c5231fcd388e1aa8f5e9aa312fc6a84c9b8a42326a70fc0612389385e17c92b89c2310649644e0581024b3a700c2e3251137f601f91f49bd7010c7e443dd80820f72032c0650325074e0ae81d28eeb0c343ba4773861a1dca1c9c30d07251d6e186875a9b4713246d14d9185da36426a1c2e51a8534ae16d8d2a8ca7133c3294cf58aa633d26f0c4ab2545374e1b6920e88eb010423a47c380d61f0a0c5c5310315329e2998ca69b93015c79f4dc1838248921f9c38107e536ee02b91869b6f0bbc85990af0992368c0aa86350216115a6d9c2fb0b82066c8724daf894a36ae1fd84da9b470bbc36e4da185b612cc39890b502924a0c85e4d9d8bde1a5485e826f1002042c8f04d9985ca0414312823c9b2b065c8d64d91898a49a26c5c4c9216642bc0aa824d0db934362588d0c9afb187c21b4d75841e34e26b8c4bf09521362123d15102a902460488039048d35a626186b309b61dbc3e285b32166206405d815687b30e5425c90c30b4e43ec1ec81ed0a66015c879862503111f9617687e49acb13646aac00b0db9354622f90c69a9b0bdc92a4d478c3e4a726a1c6190da134f616382b702ea07aa69cc1ff0406025c93f4d2f85c649d411d429f85c60a7c0ba9275251134ae259814a8ca716fc32986e69a4f052c39c880d0d89348603b91109a3f169c36a4d1b8b721432689c71502ad3436053814a9a13183428643cd8ca648b20c5c04f03ce062a1ddc3bb079a127a682c52d2605338e01b85150a7a01fc3f987190e2e441c8b5832508c64c2a65bc05f2405329e02a8f7c994712d41ca8e7c993b05040a18d269937089c0b84bd5881218b2494c8f50b8a255a08bc6850abd034e30b86d281130f0c2d4405d80ea0492017c05d022e00bc65b8089019e326a044c05d022e32f40178cb70112329c65983591e550226695802f80ba045c65e80f70112034c66d802f009a013c6598caf193a328c1a9911a8af70a8c0e2411797aa022408b834f0af6041c069919519c60e7c1e88d051a5624a2682cbd50af6041c044919507a20e7c6718117069e348467c8d2e9253344c67c8d048af7020c08bc0f717aa0224249849901a6338c3fe89291a1201cc037807108aa045c6868cc30a9a15ea686d195073e33e468f492981122f543fe80d312524654044839f19c6330c69c8d9d1bfa33e62918cf892532f5404480d312523434989492981122f540698ce3232a050c05785a50ade15cc0e1867709a6050424982c305921264494802d1a7a1a8434d845304da049468d8405080e252a69ec2bb05860c12494c2bb05860c140448143015e46542d2856f0cee1ff467181410576124c161848b05921264350869b086608ec229826d0212049468d89291a7a35c46b68d651b0a35dc6b48353231534f66a18d3c925310144944d43849209446f54d3d9b6636ec6d78dab1b9234f41ac8f2c9a5712742498d2b07d5347e6f88daf229e347a69cc1430162)))) (q (q (q (ReplayFast.packedGroup 6 0x2eac5ba89e322420b6c695872f0e7242bc4068d910d8a2e7c2c885cd0bae46b43068f210ad2158c8e1534585ba4d64179871d01424d1456e930f244a17bc9bd91b10b8a080a9a2c71d01424d64179937926f646c405792e50b6629945d48bab13c634ac9a292b69ca31ae4728537b809a013c11f537981421c742f79224a61f0b1c0ed80af009a4c3a9bbca35141a18ec51c5225975248944f153758e3a2b729b9c20303fa1554911516985ca18648b4512f896a44ba0efc9e3014e2e3204dc09b03bd4da620c849e92bb25744af802ca5ef132417790b3215e4bda9b3c2390a6a08f29b0c1c7039e01cc88b53598e3a2d4a986c10126194d3e0748105254a2e5a9a6c4b507a54d262ab866ca68b1c4c40b46ff8dfe01fa363c7390d8d4cce24b848908694a9e2a69360a51b18f42078247898e091a945d1a30026465a103c09f0b8600b40d28206a23701bc03981fc942b047c9534231858e08c40f5471d8e3a0b8c50a829702ea446c17981d5060a4a3486581eb0422168c2d386c9047e475c919820303fa00a4981511b85c61c7450a829702ea4a2c182911b041a380411c928d0c22188c0b281d9024e4dc40cf89050a19446e38e8a1505c60a5c945830502ea4ccc2d386c923be08fc88d90caa66705d41718d3d03d634bc11c81d90c22188c09981c5039e154468b9116a51705d414b82e3057e0b041788239251a432c68f911ba23604cc0e25271a4e20c1250ac299142948b619f858d00a207a250ac71d05c62bc417983050de61ad492381d5245a228444f8b3f149e2734858920b040616cc2aa85bd256e4b8c40990c30e622c8c25892a101d208f411f82c903062852916c2e303024a2c91652fb85c606049a552f98de60c12959c63502164bea950c0a7028d472e16d8d0c8e3b1c741799368a38f16cc95b51af8b2207aa8c3c2db217d446e919801d222e04cc2a881ce8c1b105c327860d0bd9367635086f89a0b04b422c4c538b8a081a39fc2ef09924be495b471d8532471c9b4873f0e3a0b8c0cd83052566065c0b1884d136e34146294d09847e149409981ce98a70b8c18292b3141a0bac42681d502ea07ac2c8802f21961be435b85c521ea491c86088191a72084405d8085245a472c2f7852d0c5246bc35f93671002042c85981508e3b471c9b48c5303421c74171830502c61be435b88a12691314e8e393690e3a0b8c18281d50df22a862e290f50aae454250acd0922f91c761719369060a1bd48e381630e7e1c740d081a3142a1aec2829348942b083495082e3142a09bc093823d0c1a143443d884d132e0bbc2648d9c942b08341718635269e21ec4269359132d1c769b482e3060a1bd48e381d50e7e446c10185550e3a488a3f2c4990926115238ec1d526ea004c01182e30b7a345c35c82110c1a461c24c80f70e3a46542f683c5081218d434d8cc3142a314c55087e52699446e8e3936905c60c1437a81d522364ccc88d855709fe02ec0b1920b1c222cfc5278b091666191c0c2533389f613c41719344a38f0a64171830526660b8c9b4830521ca471c9b9537580260074171818303d607a42d280b0a6e7171437c50b185de42c28e3c2e3060a471c37a9373167d471e106826d238e4dc29b9ca4f16120bac8585371841a09aa9b4c29926d14d4605093509a4f0b6c2598d26a44b489469546c7901a1b1a9b7ccd9019a34ca9b6d0af1b214dae09681c4a6d31cfc57892b313e94d9e33886e3250d4d96241848707e94d8e314823aa6870e541fa533382ea071499981c6a56705d417182db2566380411c85ef01d242f486f90bea56712cc16d82c71a7a432c2c892b2a6674ccc0ba82e30102022c0998239047e059c163820f1a7a1a8429390cb0ade13fc27d9342a38f08341718695238d4d862a786eea6bf456c8d181eea6bb33d422c535b89960faa999c17505c6011c0229332a627132c989534f841a4d3a9acc2ef269b13249a653578a9e19b2952c2db217e1ce49524d1b80de023400a80c48ca7133c3298d1b0dd94d565e68bf5180229e49a9c4c705de364408a92f8a3970b1c1718181020248b405681f100b214b419991caa59f0b6c7f390df259d4d463898d2aa69f4a84726534d8dba3684409534b808a07a239fc2990e7d4d263d89247028600bc07b802d0b2202b4674534780ea456a9a2c18103d634d40f450b183aa07f487280bb0b6642c4655473f8e7e2cf29a0c1831a5d4cfe10181fd0aaa4cee03992228e7f1cfc0ba933b038a065c5ff533b82ea0b8c106931f826608e239fc99313224d0439f86f917fe341617981d5219605d498f8d05267d4c7e0ba82e303aa07ac2c8802f038e43942b485630b0a4cec684c6b9230d34160ea90cb008a05d417181eb033604cc11c8d090b0a35d239fcac5188a0bac9a081751326264417186b705ea34140e281cf031a2ffc0ea924703d6432c2c88525005e4c7c8608d391032082408080bb21ea18d409d810b02a21cfc12c4d0582ea264c4c882e31a0a04cc0428081011608fc11c852723de0b1c1078d3d09f6432c9a1c02d015616a2682c1751326264417181c70266021411f8239058e08441078d3d2196341469c8bfea6830b8c18282f317fd4cfe0e786a11c0208fc108820f009a4cec69c533d839e071c0399110a67705d42b485630d4214342c28d2ea673171469c50b1a162) (ReplayFast.packedGroup 6 0x489440580a103be1c4c07b90bf26ea03a402c8b9682ff054c08592c71b2a1b849064059896a1adc0cb84cf21ea17141ca849f0cca19840ff8201082a3e7c905833102fe021402c50ab85e21bd432b90aaa6f3299416d84b327662eac39782ef1a5603249bc528385f24a0a129c2a31ae9054617587632166094c0a8818d017607f29dbc2c71b294ed617c86570dea47829d9ca6516a60a2c17b93a317553f0616d8fc0a763084c6ca41f9882a104c10c409b83f2026a967c6f522154b2607580ef0e11227e56e89cd149e0b7c450889f02d62bfc178830515e207549d08b3f0d6e1bd49678b3b219e202c3898d2b014203dc86982d30b4a167c10a85bb259214329d2c53127494ebe0d081fc84c309840fe53ad8a5606229d5c2150c16454a9d4c0ad015600b4889821302364a5a9d3d0cf0bee201c405875f0e2634ac05080f721c10e36099838ca74b01240c453a3a16642bc97b82c7223d4e860ea90dd10261cf488f4cab8e7220343df8bfc89df0bbc39784ef216602f4655539f8cba048c22c44ef85de12cc09e82d90d621cbc39c90af25ee203495b82090d8a1b0c2db85b50e5a165c2f984eea73b013c0c442b385b612cc09e86b10e7a1d0485a86c5217a164410e81ef03a20aca9cdc5cb0d894e66980849522b14e5e09193958996478a9c9c411096a42fc86290bca72342fc7db937d844e42f28d8c61b0d5d2c260b58aff05b22c24878824f23622cfa9bac2d7095a03cc0a45267a16a499a873c4b301e6439a86ec2db09661cc485a90dca6b30bcc8d8511f85de447a8d7c7330e721d7c40682290d8a05a48d7532d85b2093c9a98801145a39cc6f08a1f1946289a8d8c1d523614c56635930fa396437c7394efb85d63bea984d0af049e3644559932d15761ce4651880d2355499e8678ba6a3632a842e290e4a1e30b6c259872f1002437669590dd0d89401e39881489f77015c7dd4fc18e6242d485f822321793c86293862a9aeb0bcc1824d09a1e208b25c6c61b0a191b1e25982db0d8e34aa46cc1ef03d6013c80348d5804e0064058471d862a0c442194607809e013411c46038c06324431e8c888c0718ec3238c8489c7181c27186028b7716ec7e046899dfe35d2322c58707e905ae14c93590c8a05ac311c6f3221505ae9ac82f30c8a0b949ba816b041a36540cb812d024e048c13692f3087a08f20b5c71d17561c749ac864505ca4dd417983050dee05ac364930d0c461a2435a8591005e435436588d5058e083c46c91c291ab4d6432282e526ea0bcc18286f702d61b2498686b50b2200bc86a86cb047a0b4c093813301f6076c46a88d990f624d49a9937c91ab00b4905819900f51a262c8802f05e61a249878f012362394498181fc8c4705f4684416b8e3a2eac322938d05ca1ad49ac871d02d602840ef80f70972435436b862311b2006c0bd82c7171905ae32293590e3a05ac25c88d502ce0b1c1ca8b8d062243ec780c029003602ba5c6c2e50dae188c3088eff03fe066c98a48d58c8a0b9425c86d70c464e3435a93590e3a05ec46a88d989720e54799925321f5235698780af02860b4a0bdc17b261105ae322938d05ca1ad49ac871d043602d407b90d511b6236446a8a6516ea2e9c5c689e324ce2e5c31d84b11026061439880bb017e02f495080ed01e21c143a5816b1e420b1c10791c3040605ec98691a51e013c8632282e50d6a1c7405a80f721aa4d64786864505ca4d6438e88db14ca2dd45d38b8d13c6499c31d84b11026061439880bb254203a411e93670c224b8c77f8f20a71f13241778154a71b0b94312938b896e1b5a9c4c0bb07dd4e1e1778d8aa70b04cc9bf538385de32aa9c0c4b507b6125421d537fa38e012411c537d92fe132c864537b8c6a11620d4c4cb0351191614c8644a69f16cc05d8200a68b140c27d8670a6030ca488752ff952607fa95cc5570ce107de37081f6813f076c04f52ad82ca058c0ff5211899a1bba8e3c23926ce061a8e1d20b03fa027c9565121a35a1432790c19b04013c3635d921083ef07dc1364eff8b7a170c2864689a6f63bfa127d0af238e1acc175813f216642bc655824f01761a243964eff85e60b748d8930f04051a260e882028c8b4d6438e864515ba0bcc106819704da365416e830511b61a2437c86b70dc2198433281ff1f3e05f495c93668d130bcc106819704da365416e83050d2a1a6c11e8129039919169ac82f305ba0c1432286f90b8a1c74322934501ee2b7434481df0e3a2ea44f18ba711b64d6417982dd060a1be435b90d5269e299477f823d260208fa77fcb7505d62ea45d382dd05e64d3c46d86b721aa17bc85e8801216644fc26686ef19461784314817d0a4e4d9c0e782c7041e021497f46899752278c16d9121174e48946958739101a1b142e68f0d0d123c6a322cf2105ba4d6417983050dea1c749a28ba917562dd44f1912105da0b6c32280c926f9191638e8ba913c60b6c176912111aa23642d98add26b2086c9128d2b0e5e1ce4857880d1b221b6c3628b9f0c8219142eb85190b2616f42e1860d0df6470c3a2817d0ad205b477f4f2185ba4d6417983050dea4d1438e8f2101922eac5d48b7505da1c744f1912105b64df6532937999561cf43a090b5102e1b142e692b69e430b749ac82f3060a1bd438e8f2115b9093e17684c91b46093c0aa4f219752)) (q (ReplayFast.packedGroup 6 0x26544cb84ee81b30acc06c8903149e01640b58aff139a0b5c0ea82f3144e3f9c390872e94cb0a9c1824a2785ce169c46c90c2943f2364368490381b20acc02c8b3d149e273447fc2f305be4e8243dc21504d921de0cb82f7216121265628efb190d1f5e2418fcc8f3b065c17b90e48ec33d440668ed88e833c5c0688ed88db708642f486aa8c0711dc8e141fb83aa066c0fd850d0b3e0e5a23bc6b9042e0b4a127c5090056086206cc2b300b205ac179824f01b228044db8a350cca0bbc8588a0d26ee06341058279250a368a06cc24f05be094c17981d502d6036437c8477123e24745458c27181e0bbc26490b10e4218ec9a981990e5e1e740c28da3183e02ec40b84cb10321d040aa810b0c06306425880a707fe4a8407486db0d6a16442d186cb260600bc1d98417071e127a36dc2a305be39040d9813a8c07438c2d390c309720e5477f90d30c06390223bc1d505ae11dc36d87210e5e4c1c3bb8c348e4342cc857911e8db70b5c54c8ac315520bb410582790c76343439790af0ec61b6c12a85b3031a439223bc2d70d6a075487185a72186434c72085ef014202b4055816908ee42c40cc819b0e42263c3bb89348e43058464e802d05a6085c77f912088ef0b5c54c8ac305da082c13c863b04561d743b090af0e2611da06cc24f05be0bcc0ea816b032e19941458d4d21ca2a2c05d85b305ae1f5c554807d814e0ffc68687350e421c4406c807d25e607142ad81770bba465c86d47d785be094c33282f3032e43940ea8d4d0df221ec43b90e30b4e430c25c90d31c820fa606183e907ce3bfc301cc9d0bc5093e16f825305e605ac5eb8603109a212450089b7146e199416c8a0d049e4d4c4008a2d1bc239cc5138a1f1202438c40c8eff0d72193c30589032659180e16f82f317ae05ac3018c2927422a2a301c2f305be2f5c3eb88ff05ae29943018ac518d2093c5d54603a742180a532c2f305be094c5eb87d711fe438c16b82f3072a29944c88993158a093c9a9872f190e4dd463d84b51202206477f86b90c9e182c4818e7c94cb0b5c16f82f3274243c486f887710f642bc5598d911576240440c8eff0d72193c305930912070b248a94901882212d406180c1222642dc887869506664c1247fca99274231123ebc2f305be2f5c0ea816b032e19946a690e5151621dc43d8ac505ae437c55984ef0c072aa49d991aa89df438c25a80c301823bfc889860b082610da21ec59102d23902159caf10566300212bc995132e2b1c644843d188e3244105860304ad10f6178828b087a046c08f93a903de07b40bb918e856727d42778059056629e426482ef02d62ef416b8bfd0fae486439790b3215e4e0c0aa92b71b464a5405d810b0b6618d492d8bf48faf29e45fe84c905de05ac5de82d7120a240c47f890105ce1ad42d390c309720e546c5872f26ea2fb43078a650fae205c3a0938302aa02f405f80c9028a03a407780eb002246f415190ef179a4d5413c8411194603dc6eb8cdb086943be151810b048a0bc408c843f087b10f4138826f033a0b1c877443d887a19ac0cf826b039a0b1c04090efa75207ba3ebc39509720bbc48289010d6a4adc6d192950b6618d431d8bf5179a132c2088ca305e20a2c3eb82c904da067c23d4d8b85de2ff48578da3252a18ec5fa8bcd05e20a2c97b82c7059208540f58ca302f218ba277c9f502d62ef41598a7905ae016417386f721ce347c90c872f179a0bbc26490af0dee2f8c15283ff0dba362c811863521de102a159c2b3180205ac4fa8bbd17fa2ffc53c90cf21be0bbc264880117da42cc8578155252a368c0858bf50c6a4e52159cc0102d62ef45ff82b313ea0b5c53c935521be132c5f684111b6e1cbc400939324310ace53c82ef054a016416f89f505ae240c47f82f109de34ac85f80a1056603249c153bb8c2e430a9dcc73126e9437e9ba90df1bc14ede0bb8085039d4ece86f91caa6f305840b181c6a6531bdc8d7c28f0609034e25b80d2913f0a3444f4bd78dee48325d5c72f1a192e9e0bb80ad03d92dd602280b096a713c42e34add842609ba532c4b507ee10141e9832917ad278e16b84b3235e42fa02cc05916a6188c5d5816b16ca278c16b8add16a6016417082f326522dd41298a650dee2e9c3bbc63b0eed4ca65d5866514c942ae18590aaa64b17843368a9326494c9e0268108a27f12e489f50d7821618d42d990d68eef0bb413c820b027e13246d181850eee205405d81d10ece4a6c0fe4c91988e09e464852c38bc219b2933c2a3060934266848144a44b0bcc906c2a50609479617086d2a27f168430a86ce9f670be499446d589721b54369859b0b423eca873c2f105160c125d4c54f04e1016602c8ba883ef065c6a68201058e07da855c06d23ca251202cc05913c52e5e2b681cc8ccb0bdc0cb828b0cca1d0440b8da3256e18d42d992c28ccb0a2c17784c92706055405d810b03bf4edc6a6405994ca01645ba86650d6e05ac5b2820b05d642ac5d392670bee09e439e922521ce44fc05081df172e03dc65150ab96a6299402c8b75259e19960b58b6504160bac5d584c926a62e7c2658665216642bc6c581551b46439c085863523c62e5a332c16b16ca0b6c3978801217e4dd499390bd01d22e5c25a85ef216d016656e8b53032e0a2c17888d711b605ac5b282db26f242ac5d385f7219e) (ReplayFast.packedGroup 6 0x2ac663b846708da2ac263bcab508be2af2118c2e3046131ae635846708da31da635cc8b08be3202634c2e525c61b5a633c4c11ac930660b08c1898a3029c4d34c4789861c540a94c45894e12a44e84c438a6244b261ac20f1edd30ae313823a9853129c25484a51445005600a80130189309e17190a29453129c25484a3145130660b181c4981f14bc7e44c01898644325ffd11502a92ff626192d702a92fb6124908a97c73eb43774bd780924a225e6c139047d2ef607d810124152eae2fa916e971b01d403b9370967f43548c482d296130a7493c4aff8986136a578c0cd019e3b52562c16102ce2b12563c07500de04ea3bfc1750efd2b1628584f926c52b0e24a83f4956708f42f09367241d2aa63d184dc953312fc2264a8b8a1213fc3384a79803e004c0844a4f8c162e3251cc4b708f61b4a51bc1a30b860802480c8030a9a40823b3c2db0e6242d469592690142240212ac76704a9047e08f81a104e128d617a91e0941b14d431541b7806e06da4f1d12b04c51d1e03f874722c907460e889e30a190a4e14981971ef23532132c079222d01764fa805c81c709940714a01808a465a4fac025003e03122f3d0c90bce127a4f1cd17005203124e6c21905a518562d186150da126de146830481c7038c4cac5e90431264625b8432931b046c9d8491d8c3e466a44fc2f314c921262d9925a8fef0bdc9d1475d85e246ba399c1a304e11c0617082f12651034e17080d28d83014c0f4468f899636da301c15b0fee06422f2c631087b193c20b8452880b106407382cb093d0efe207831908550ef605d90d6871f0bdc0cb82ef09923654959826c849f0b9c68f415182ee0542116c2e70c121b4a114c2e705a507ee9be90be83f314c42d441d1804e0084062414585f2133c27785b90ddd01f631e84630d1d016603e81d10c4601640e8807d05ea0b7c0a289cd167a293c584805900fa07440a2889f1679051617a82df02d603643808145140228d451b8a0d136e17dc105827905d608a416c875d100208ac21e86c0828b1c0417a82df02d60514614891f123a2a2c60790f104ae42cc60c8efb21c6307c87a85c50cbe20640fd90e4828b1c0417a82af05be03640ea86b705ae0a8c0a281f9191e31146348ac5041609e468682eb0e5e08a63b190f50b8a18d494d90e483f30b5c0fc85f7219e202c3898c351a56028407b8279077907e612b8c66828b36cc871814503f2323c13c8c4483f3438c6d981d50d6e05ac87890b303f2202c3898d2b014203dc86981e921aa0b4c2cf8177049e180c28641f985ae49a486785911586263c4c68c431e5a3bec2868c850cbe43d20a2c1d50d6e05ac4ca8c8f028a03a40798c7b096a08a407b90d305a617940fc8e63087631442b783c30aba101480e4229932626440ea80ad0452050499c4229896a1adc16985e503f2398c21d838f18a215bc1e283d10dca101480f4145932626440ea86b7028a03dc86982d30b3e14342f490f4828b3114105899313220b5c0ea86b702d6028405681450e5e1ccc859875f109208b411484cd0bf205a42e28c7b077e050469c499583aa1adc4ca85f7219e202c3898d2b014203dc1de4995a1e242cc86f81d502d62b0c6218c791df6082c64289e321ea1044074865f0c561f4a380c5c50f39074603e82f500b207443798af1055f0b7c93341d195e201f402c82af03a227d21dec2d921c207bc3af8591100e1b021c7c4b5093e0ef421d41d197fe0e3c16d86b1027a0b7c06c8bfd14f22f342fb90cf04160bac13c8801100e202c396875f0e26074438049018b2207b22f2c5e50c550efe25a82d303d60efc0fc849e855f27d40b582af17790e3e0b58bbc855f01f402c82af17fe0bd416f828b01b21adc86f8fc104ae1cf41c78d2b014203dc86a8901058e076470b8be30192241453c8bf5098e054c085826f1f5a05e42d281ec9207047c137490185be0bd435b80a101ee43540f781e905a605e410a8be30b3e1adc26784ef240225c2277c4cf0a1a3eb42df86ee871f12cc65542af80fa01641c78bff05160bd416f82c71c2e07640b282d701b212cc655814b014203244828bfd14f22fd42fb90cf098e200440390b30ebe055c0a982af021608ac135826f02d244ac7d681ed0a5a3d121c7c07d00b22ffc16b82df01b20bd435b93a717f90ace33391e284af0b6c9874151815a07a206cc2f50dea483203ec2b300b2036459f816b185628e416b81d505e60b7c27786b517ae2b1c129807d188e3244105815118d612c40538d0d07fe1cbc39a873321661e843af8efb1912132c12b85910d9600bc1d982d3071e127c1f4c5eb0832086212bc2d71c8205a4114822b01e617bc9c58c7c82a328e417982df09de2b1c03e8c4717ae05ac6158c9105d6082c16b81d50b4e430c4808e410bde4c940798169045631f43ae860f0ec6054412b810b272901f627782df02d630ac51c82d7132a265c0ea8197051635343ce80bb0b660fa403e8c6a87d31e740ea8d4d0b4e430c25c90e31c820fa40f7490185ae169c86181ef0bde028468444ef85be28e46498ac704a643c485984ef188e3bec64489010df11c066958701045524060b58c2b21be31f416b8995132e4c5416f90e31202206477f86b90c9e182c8a982c9194513be16f8253192628e437c82df02d630ac86f8c7d05ae4c540ea8d4d0f3a))) (q (q (ReplayFast.packedGroup 6 0x3ba2246cf5707830f9484d43b78d361a5c775867707f2032c76c80550d3e153c7698eb119ae33641a78677038a306466e8fa321a20f041db86331d52049c75287d3216e088c24684130bce3ab4122914d0ce93ab68ae91b28c671ee41248753226609fa02ad1ff069e06ec89d8ead1dd63aec02a86331dce3ba67a383611ee13b9e74c8ee70076422c12280c91d3e3bf42e68ee89d773aec7c28f671d4a065464d4f67806a3d9c8e94f859dc63dc60688f1e9ecf1d2c1398e391e8f03447894eeba13a3bac1b090789db30d3c1fc854f0ae53b1e7638ed920ea0d748404ed986c20dcc8344ec79dc63b641ac8ed29d5b3ab47f283611f951c2e3859069207a0d9483a4ebb843e08847b84deba07a0db483a4b3d967a3b8c1ab9056967b0d4c1b08ec68e171c2c82b835121011c2e1ac90fc82df3efc7f240cb87f2153c0b7834f0ae605bc065869f0d36409c3858ebb06c24062385c1c1037640647db8fed06b201b42a5902319fe47fc8158f0f228a1d143e880650a8a3d1c1f2902c82df1a7c34d870b1d7605bc0968f8482df1a6c34f80cb0e163aec80c83f9204e1a5c817838102de153c33b857303763fb42a58f3a8e171a6c34f870b01a23c3a385c69b0d3e032c8ff80d7204505be20d842724a601547b340cb8d3e1a5c34d902f204e19dc809902124e6032c75d8dd30f021e1487f871f20320184385816f1f091c2e221847282df049c9148f66819749cc34f86970d3640bc809851f204e40846f59023167a3c3c1d3831f0efa1e148b5870b02de49d480c85d3205a460c7f68eed01963d1a8c1c54b230549d680c84431f0a44648a18fec82df07040b78fb6967b1a6c34f92730d2e404c8139275205640bc93c8fb7008647543c2870b0a3e05c48179279167a3eda93cc1c1192d49d634d869f1bd617648114deb87f2153c1c1857324e61a6c34b869f204e408480981c11bd63eda939c69f0d36404c8138353203149c63a89269a2520d228c0d01506a6403a87ed04b06a641a285fc22102d941fe30284e9212d2fb6001907f1f262fb47fd50a59fba409484a804323a542268c081708f6b1ed40b8505b8442414a75ad017201a0db475a5021a66a40ba7facff906a63fd2759ceb306a63ad280fc4c309b6002c6d14fe9892a121c2194d55a0fa4224211904293a327448524b3d844e04cc7b34b2389823552271c003211e088481143f98d361a5c34f85670a561494294856907f2138c2878677164601642538b3d083611ac8108ad50caa291c80f84071ad22ba259ec059167a34be16f9270967b2b5456c8465096a49cc56d4b23873e415c84e8b2320ae17f48138fe5008606540b84b239fca4274813804323a643f419344e389c6166433b90a520563fa482d822100862b5e0ca91d289c7138c9348b1116462c7c7a8840115ae11945908655082244b452490bf16512b5e7f2909d204e088456b8d2f15f5138e27185fd167a2bec7e6c2dd1f9a0c1259ec59913a34264211905a89c7138c2cc90a489c72c44591846b21390fe634b85250d3615a4294852b0ace1a7c4e8926916362c9c1fc8b3d1ea2138c232846b166e2cbc32a841114a62d1489690bf8866120c85f44e3a4d22c9c58d867708160fe4001907f207e406c11083190692460427149d18ad2159c34b85250d3649a458d8529167a100493a9279165e12d421c843301d2125420883db166e028425f89d1188a051c942d10509ad49e69348b3d09462c6c93a840124f22d1417a8657040a2c3459b84bf09ae1f148598efb14a549e631a8c6705de294a93ac46508d62cdc59784b524e53efe7e583531f7d49a617086d0a40b3f8c394920484830b8c0ba8240a4cf12cc26a91012179496e106828723351a26108868881a71bdc06946e985f61ba290cc56107090e5e2cd8396a41f168431086d6a41b0bbc94a5201897e119c26c51e185ae05228e1c4b12541338e0308ce29c7300d471c461585ce18524c6c2911319469634a91a4a35f0a749864f2d83ba3cb264dc03f1935027e060809ea35b16f48d651ab859a00bc2c882bb03dd35a61778d689a734ab469c44c989924b523d2c4c50f4933862538ce088ef050423b51a185d60bbc5e94fe789823f9c26c5189847645e685d8238a2a7129c2548854a25b13042618a54a2430a84990511f88ca11ac4b74c3581f630d288ad0af24c931f62a78c7c952f499454b50f18982130c25f8ac0a1df14cc19f50ad9b4234ac16390aca1c330642ba4e95819a03240678e94a1b71f1c26d50d789961152748c0d701aa3a42561c48d158542fe6db911ca1472ffc26d4ef1957e117c55b4e9d89861cbc39890b30f8e055c06784da9d2f3a5c74e80d11de1303e1e88c0ea0434084589845f1629408623584651655407e58e846b16612bc65788f4c992732447608c931db53a5e06480cd1d2d407624a8487086d35566aa84da9fcf4a643e24fcd857e0ad411d4d0982c234227e4d0d108713dbe248849b07d53d4625384a5164d3d16163820d22a103fe00b820f01fe471a6c5c0b1030249d43034d6585de2bda38ac7152705347e336845c99233244826835720d534260b281ea995732447608c9386aa3b2a648c36306de40ca647c591005d30d620c8c349917048c9b84c7da2f2117263dc5270a5608ea63cd1a104b1286e25484a50946286a63bc63b1415) (ReplayFast.packedGroup 6 0x124424b86470c76114c4c1493f85960b1413684910d6e125c2298932926f092c49f89370c723e0a7d4cf2b1b953e7678983570912125c7ce869b0d2e15b421989431cc2108c7464f9d8d721adc7c8c66b024619b27c1d1d123053c4e35c86b71b62152c7898e0f1f0619ac336843f048a1fd48d991fd26153e0e34d8e149e2736c490e87550f1a464c6fd44719f0630fc0c78cc5196a3c4c6f7847119613c4e654854b00da0b3c16286b70596158c2a7854d04da33540ff81f504961d54789878d213d11c618b8cb519523e4466a87f50a9601b435c86b71f3219ac238866c9f331a6c66c4f91996a32a412591db062e1fd27c6c36300c23f4261fcdd51f1a37446f7818f195a3e0c6ef854f0a9a37b461f87550f1a464c6ee4f8d831e32b46ea83571e5636b27c1c18f0ab607327b8c67722c233027b3c36f23b122fe1b1836f1be516c633b87f2866f393c1b18cc0837b0b2c162826b031e124424b8161039a14ac0de83370ac6153422e88bf19aa37b46e58d871c5e16c472e48bf858a0b2c13588bf059e0b140ff86b71ece359c1268f129ecf1adc1258f13979e2f2c31c8bd2917f0b3c16281ff059609ac6d68d6b117e375219bc16105960b14135818f039a14ac0de86bb0d7237bc19b850c926724fc4998639126d0cde16582c504d61fd4789856d1ece32b46d68d6b1bba375419b8dd09ecf124424b845d1ece359c6da8dbd1b96110412689329ecf1fd4248849708ba3d9c6c38d79231635ca7b3c6b7049224fc49989370c7233547178e0f1cba0cde01b83369e27124424b845d05960b1413586b7125625244ab8d1d8c8e37b46e582491b0d1fd63fa8cc11c3a0d5c6fd47f58fea32c41b08df28feb0d4c1b68cb4837b1aec35c84910d6e153c33a92ef0a19063e0d981bd031e347409687f505960b1413586b909221adc24b84550cea154c773835f1ecd3c1e6ee835f1ba930fe6d68de51e0e15123fac12d1a3a063c0de81b30382124424b845d1df20b2c162826b069e35fc7898e1d1f4637546da8d731c5e3d1c12484450fea30fc6a484310d553d9e2e88e549e8f19fc3458dec9e4b17447214f1386be0d6c2eb8ec69aff35fc1aa835f1bf535fe70e836b1be5347609681c1036636fc0de8ddf1af638842a581331c9e34546a9418f838206cc0de8d7f1a3a1f446ef8dbf031e04b46bd418f80d209240c74d7f9a3a45ac3e881bd03660b14165812d04d63c4c29f8d7f212e37747da8dd49aff1ae424886b7092e35ac7928d871ae6115403686750a8a154c6bf4f2584960642789c1b3025a34748b58d671df236d403591849e0f37540368dac9e0736e40368e189dd71a0433f8ddc9a3b07040d981bd0fb6347476ccdbf1e5638826f7c6bb0d72058418885370a19180e2be86029b8b174473a4d1d859e0b146e28ed91a3a07f46f78eeb0bb60f946dc4eeb9e5637cc9098e1c9bdf1ad435b8dd51ba22cf433b86f91bdd34767758dd51b5a176c6ec83e5229e347277cc53d0a7e36d2775c6bb0d6e3bac2a985c69dd73bac77c8e0f2426397277cc6810496245428a91db1be53bae6da8db11b961a0459e4ed98d761ae40b083110a6e14342a98ed90bae370c67f8ee98bb636e276ccee91db2175c2ed8eeb2316389467f8e189dd7036c67f8e4a9db337b429d85110bb63b62774c5d70bb63b1a773c5d11c5137162e88de51b8a175c73a8ee71c0e33fc2ed8e429dcf484c72a4ed99bc633fc6ec4ec79ca633fc71b4d319d8e17446984ec7a2d61f448ee8dc5237e36d275dce211bfe0d5c6624ea58a2a144c7044deb8a9649c40324cd780e601240d9808c97c70fec2cc8ce0967b14541aa91b495af108c28f86048c9711042a3864a922b14fc2af47b380d6112c1a64261858e0982319c4c3094e344a2f3c4c319c113a616f90dc89cf0bdc5f144e38e6242d43d1848d8ffe42f21dbc0370a360c920b7cf3b088613a423986050fd21eca01dc69b1db200ec0b783b703763fd480243b78d3600ec0cacb3d1bd63b4a0b7c6770d361a5c0658ed90076065482e903d167a07040b78221025a3ab41248f8c832b1a6c34b80cb1db200ec0ca83b7069e0db41a9870b1da641e40e0851f084605bc02191d30e961e0c193839f08150ede82b909d21020edc59e9074876f07047f2804323a61d143e890750a9601b40328545091906561fb870a80773b6434d803b032a0edc27190050376035c77144e3876e0d6476381bb1ff10ede7fe81bb1d8d065601d8ed9069e032c1fc869f0d2e1a6c763804b0382494c1db84e3211e106c33b8195025a3e5a1dbc69b00763b1c76c81c101961a5c1db909d20ea3f94110852102da1d143e887b9025a3e621dbc03b0d363b1c1fc8ed90382032c34b867706b20d3c7e59079044214840b687450fa23b1c025925308361d243f5860509d2425c0968f90832b092413e876b032a1f4427341958eda1dac3f487d120fd01561248914807747fc76c80cb0d2e1a6c33b8055076e070401d8f251e263c0c78382210a4205b43a287d10f7204b477c403b876e33fc76c81c10cee1a6c34b80cb00aa00ec8058fa9201208840ca914480770edc76c81c101961a6c33b86330076179a319c3b70cee1a6c34b80cb19ae2b5c83c8633025a3e7256bc67704422b5a66bced90382032c34d86770bcf3f2c319812d1f050ede1db869b23fe)) (q (ReplayFast.packedGroup 6 0x125c31a84530d0214ac38c844106c6464c3c4910704d238246f48321214210946ad43638d062cd2190c037076e0c842d8839f06c51a0629580310d761ae40b085610a1a006c9d6829b0922125c31a8453057a0b141658305113a1a84220844b047a049c6bc407f8ce614fc295826900621aec35c82bd058a058434085610a1a345c00d93ad00fe1c6c707407f857a0b1401b807f0e371a6c34f830480ff086c33b80611f52488c12282891bda09f438d807e8d0314fc29580310d02493406d8c9701a2341a340c52b006249342c8852b0a7e00c42b8854d0b9a1a022d8c497091210cc24884531cf2380c72985b101b51c6601886b90d6a416499986288d0309a40188e071caa39d474280370a36464c3c4910723aa0f7474090591ab114fe295853f06c61024339c52b04d200c416782c5246e44ec2cac1ff15d114fe2ca853f1991165629583838062126c2488383246e2f5c1fa453f8a5600c42488489092e32c428d853f19a216542b8854f086633042298cd50b63108c33d844118e516562ca8f9919a916566688cb10a5609a435d86b90922122424b81610c6a10cc660845308461104626896f0ac2143229fccb10a5609a401886b90d6a416464f9333198218a433b869719aa110487b43638d761ad42d4426984d20d3c1b18fa30fe91446018849b09120f5464b83d286c714441b1803100a604149d6451186c60d3c018857704d200c42888fbb0fe9144624484971af90d8e1b182691e250d8e134808981120d8c7ce4089811232d21b7c8bf196a0d5465842698062012413493ad1f760dbc6bf8e2086df00c41348fbb00924eb41b78d7f1bfd0dbe1aa834684d309a4037849100461aec24d86b902c20dbc2888e210a5614fc286451184d201c46b980731b6a086c77c85110aba457a1b7c269043601c4039836f06be14446de8d790f7209243a74511869e122424b8d7f1e0e3e8c8a48cca86df09a4037849100e201cc018849b06de144429fc54d07e9144616282cf03fa04e46bd8dbf058a0b2c4078dde86df09a401186bb0d7205846f7850d0a5637fc1a3c3531c9d09a60188049037f0d3c04641b182b642aa0c7ce1d1c9e0d6c763418b84962c2a02ec7d503dd00c60c780311c3201740da8e2103161aec35a80d119e6175c7128531079616a20c7c5db006201740da8e20831700c40c78cb4822f11048b64031831e00c402e81b5198a045c0d88cad19821a2c0c587db22d614f435d86b50bae332429885a905160e7c65890ed2441062e8da8b3d0a1e0a2c658411780ba06d40c78031198a02261af8cc0806301740da8089187e01740da80890362377c03081171bde155c737818b0f1e1c7c03f803119f6393c678841b01ae16341e28e3a8317045c6f78539245d045e030808900ba06d46ff803700fe1c5c8b58719220e045c7278dd3232639ac73786951ce1045e030871722d6045c91f8e6e822f01840c8843f068d022602e86bb0d7214f41b18117062214dc6f7917d0aae062c7c680890d161a0472e40898d761ad48fb85db0ba2390c0448e748317017408b86bb0d7214dc188917d036217446f24117822e062c0df8515006e1fcc33b892b1d1906fe28a803700c21ae435a85351ece1fcc38c8677220e18a420d836e8317045c70483630a7a01848c2878f0e3e01fc06885d7006633bc7018d45046e062a0dec6b90d6e155c1348674822f0d8c29e806100ba06c408b8d251ba1045e02e81b106c614f40308ce323e2045a0c8c6b90d6e017a08bc53d1a22377202fc5570cd501760c78ed900be32a402e8db11b6a338c6de405d80be36d402f8ed91dd2017c0de8ed9031e32a46de83631bde14e416782c5022e00c40198ce71a7e0f146538dc70f9e1f6c8b5930b23263ed421f8dcb1ace154c12f81ff00ba34c208bc05f037a3b640c78ca900ae06fc35c84890d6a125c06880cd19ce34641e2867323ae163486381e7086e370c50685110b61017e0de82a9031e3b6429f805f022e1f6c3e88191048a45ac660875519690c7e2ca831e8eab1adc036835f2412460c8f68cd48d470d5423a4117831e017c76c8117196214dc145433d8d721ad47c8428b8d761ad42ed85d7197202246644117831e06f402f8ed9022e33441458b3d19690a2e33b867919aa1ae435b85d1199a0a2c549411780be3b6429f81bd031e1ae435a82351ee2283202fced9196e045c1b1805f0679045e65b87d10fb61d541398751220e3b640de8fb7022e1a8c752805f1f963d9c7e8ce090d0a37ea7e5c9151f3b0dd470e46a38d721ad411a85350c62283420d86a31c2a0dbe28a836f242d045e35c86b5022e3f2c7ce41178d721ad408b8fcb846a28343518e32822f14fc7df8cdd1c5a38741a781169f7f175c7124fb78bb638627cec5131c5932de65b8ed89f2308d45064ed99f2206f40df8ed89f2306f40df818f1e2733147108c3f86c2393a0dec18f037a07324a4c6b90d6e19ac336843f048a3e0a0dec1bd0ac60af4162892b060924fe31c8e8e92571ad4238c6b70df106f60b0852b08e230fc0de818f0d761ae46f7850d125637cc01b87f50d721adc49f8f910d3638ca49fcdb51c5e48743aa893784e648f2495c491058a1adc16584971e260d5c7ce826d1f5224dc2b689571256191c2298948926f0b2c162826d0d6e24dc35b893f1f6e267c3418dbc9f6f) (q (ReplayFast.packedGroup 6 0x10a458f4137822e146c03f804100ce1444185826900621aec35c86b50d6e058409b8e3b074a2c9c44b889516520c8c2c9850d0efa172c29c87d11cd21bec8be85531b7e39bc32091b2826f175c08bc0670a221aec35a811703f238fa08bc07f01d2019c288826900621aec35c8161266604dc29a86a304661094589889b022d08ce35d86b50b52394a09bc07f01d24ccc0338269006204dc2ad8385162610942148e58826f01fc074933300ce14441348031026e1c5c2148b13070a0c7c119413780620e9c58f89c7085203cc73c8f6f1cd62bec89183dc80ff00c4244849700fe416421981368e2f00c473c8c971a051c0e5938897163e14342fa856116491a0658984231c6d04de09b807f00ce144418f8e3f0062416472386b51c6e108c255cb2f0b322c7a18fc6bb0d6a07e209bc03100fe416403385110d761ad418f83a5026e14ac2d482338a5609a401886bb0d72058473c82330a1a15447958dc28467226c2118e52826f0e9c1d2803120b209a409b823316260c6c18e8133095633ac6818cfb19321a1c0308e3d167912ae0189059192e378c7328e7919921a1c3f9423380ce0e1209bc03120b2019c13486b500a608cc29881371cf10c7e03f80670a2200c418f8b1e87bb37a401888970d761ae416282cb02c214ac28685510a9e09b46e38e8b04962c1218fc03100ce144435a8b2709561adc594889704d22c4435d86b909220b14165849702c20e1429590a10a1a15442b0854f04da2c942298b050bea2c8417687a480ff019c28882690062352c18f8b11266601fc58f8d4f070e108c8a48d5a863f00c41d283a71aae325c66f427d8bae355a03fcd4f1a82019c1348031057a1ad41658161266601fc29a852b26ce356c09bc3850e3d01fe35d86b90922125c03f84531aba1104341889d162a2cd408bd2190a1901fe08b844300fe34dc2a591191a7d045e99986bb0d72124424b811708aa446469f81372306354c3c687e1242504de35d86b90a9e14344a4889b0d2e108c6ad4117913a2c54286854f070901fe35c86b7087e110c69b91191a7e01b48c291db0f1a09143f086752426153c6a9406784d200c403383dd0a7a04dc82c86a30cee01fc8b081f30fb645ac7da8d37022e357488c91431a7d045e29e811680ff04dc29a86b90d6a019c0189059266618c411a83dd0a7a09a435d8491092e05846a28dd100fe11546b7806b08863ed43f1889d0f1636c428691bd0aae3cd41268e0e80ff04dc29a8067006241640b0826900fe3514096838919620184914871722d61d3c8c98e0e826f0f7429e806700fe09a401886b909121ad435b849702c210cc75281371fa238242af87db0fbe45ac8998fb51ade0c7c2138d4502520e24658871f23264c2c10d82331c1e10fc6e8874f04fa13c47ed431f9c12125c244843304d200c415e82cb16260e240948d4502621c0c6e8413780ce125c244843307ba14f403f82690062338c18f868116260e2409b87190f9e1a143ed81f322d63ed40988d368e3314f46ad877b0efa45ac7da81311b051a06211842519a204dc6ad431f87ba019c671853d04d20c7c21184251bd233446ad868b025245846c187db22d63ed218fc3dd1d4a019c24b8489086614f403f826900620af435a82cb16262264597838900921a04094823d03122bf4298831f1bd220446ad431f8a7a0c2c3e786850be61f743ed81f30df6441c18f8d568d0314f4248849708aa2cac2218d6b0d16449c71143dd80ce01fc13480310922122424b8dff0d0210cc735842316260e241ee8719025211546bd844316551c666ef8e6b057a0b2c6a98703847a088c57e468180fe37fc03382690062416435193331aa61094589868107111a8e29a87188d3b14d482c8235266618c2340c6771bfe354c212812d1af6110c79d84e121ed0026220800919e116c60998d5287bb108c28f826909221ad424b81371aa60f743c0872521fe04c422a8d7b08863ddc92885f718e90cf6211800188820004381406784d200c4033833d0d3a1a046fd8ddd0d0e397429e8d110fba1f6c88387d122d61a8c3aa8d4f198216c46de9119205235e22d8cf5d0b611d5629e8e1e8e9f45ac35d86b9112614342ab91431b611a760338e5d1cb214d438c86951cc1097635c86b70aae0974336433d80ce09a401886b909221adc24b8dfb1cba0cf472c869d0e9e353c02984f10cd64664336474f8d72125c35b84910ff636f490f84748d3b1a74730433d8d320cf238fcb1b162617f457c471b9bbe18d424882c50596125c6bd845d04de0ede2258363849a2c1a033cdfb076e0c0c340836300ce3952340c07f1c9d19ce136916680cf145413480311bba3bac59e87db22d619cc6de8eed00cd19ce03687f08b6304a46bc406784d248840338d28876f0d8c03f8e711d0e0edc2eb8e7e8a7f04c466c43b78062325c68580c907ca34ca029c05323e50d8e03f85d11c9d0c864ac859912f101fe339853f0a5609a401886bb0d72124416284890d6e0b2c24b816100fe18d422986810e3210cc1908dfb1cb20d8c6a790a11bba19f45a18b35114a191c2868b0b0aa209b21b1c54700c21adc21484750efa45ac1a58b310c722cb2190c67300fe14fc3408491092e18d42298269006211048c987890f16441c87f8363064219ec6e9924f1ba242846a24321806214fc03f84910ce6) (ReplayFast.packedGroup 6 0x12ac18890311bea37dc2c484b3027a1af435885cb09b61f143e390b3215e1cc485a91871a5642f44a380a10b220f5c1b984bb2192133c2658637088e1e641d180930afe1dcc436896b0f124e0c8df92b6888f103c22388711b4625f231bc95b12de0e8c21087988b970c5425e84c3097e130443a8135110d162625582db09660c4c18885370b96162469587350e621ce43d087c7101a136c4a3847f098616441d785d3269a21fc93788708b1312ac18885cb20961af405085890c6e258c79386f90b8a241a31bc4ab0bb614da2c4c0a10956172c29b82690c6e176c25583110a6e12cc35e85d30b121f1c1b984ba8c6f0c4482586bd09ee0c4c284915907ae3c9c31485910b66411c4a3880906061c4480786870bb9172e2e584ab0a6e09a42598d2b0e6a1cc43d087c709b611fc1d784090ba5176e16d84b317c639cc2cc847f0ef117562fa92668b9702842ea80a70b95175613486bd0a0a13dc68745cb84d2102425585370b9612cc35e83110976174c1b987c68ba7136c261886c8b970c4c18883db12c616262c480e9254a461c4ac8739101a42f42f7871c8b130c4418a858910161e8c26e846d086a25622c4c2db06220c5485e926f0bde10ec4ac4537931e12cc35e84f70a120c4423a816b21be1efc3158971101610e438980e9230d12ae25582688a2325c418f895e89570fdc1888385070e13fc27b83a707ee0c441c2856d080e12ac23a90df063e25c2255c257112d11d60b5891e874f022c2b8437d85b61cc485a93311a550dce39890b51ebe461a134c94b080e252c259837305b60c443e287c70e6242d413491871a5642f44a380e90bde10e44a1842524de10846fd837d129d0e961d383a51a4d109639890b5230e10a485e43c3886a0dfe2f780e924810df6259813d0d620c4482b8df906fa120c18988690dea13244ab437d8b220284189831107b643244a084bd07461e621b9c4db098621a2192c0a11a4d0c8e211842524810c7e1898311062a12d4219934d07aa17bc2c880a10d8d09a685a8731062242f48c385ef01d2109c21c8942846b0c441b98361206108ce214832683f314743a3414d8b0a16241014117869e14942a78067807615ba02ec5210086422456b40578c4a496a029d285029900f62c28b530b5100ce021832480631ae435d8269007a0c4429b8def00ce00cc71b80311bb2017471d805322fa3c92029cdb91c32462c2e88e4b0aa6390a018c05700ce00cc71b8031007a3eec10d8def0a6e09a411a80531c8e352c213805d1c76144c79285550aa6386478181371c95017601981170079015e03380331c6e00f46f780311f7601746ec82351c8e1a1433d805680bb1a0c34580579c96153c71d4033806200f429b8dc9059e0af402e86b5007a14dc0fc86b900ae19dc314803300623eec11a8def06fa0ca4191831f04650c8e01e837d00ae19dc01986b50d6e1be4191405786fe00c401e8fbb03f208d4033853700ae0f0c87943dd8cb2114a1e1c2bd0d6a1adc165861f06522cec5a18b411ea2130426d87c71b42273a1c1c4431b110dfe01e85370062372416782bd00bb337402e42339bc6377c1198f4686471a2c7384033806200f46e48323006207e482c8d4f007a37bc29c826921a20dfc6608e1d006647aa191c2cf057a0f141e181ee83f300c401e81f90a6e014c2448497086e015c87941f9807a07e402b853721e50a2e7da8d6a8467154c2e48de483f300c401e8fbb057a0b2c8cd418b9dd63d1c72e415b9c4a110406d40678bb6019a09bc5df241246443024067826e176401e803102b60e04033415b807a37bc0188fbb04d23e8c0c5815b020a106c10d82bd059608f430f85771bbe354c7278f2b1b7e155c73786830011062e01e8fa321a204dc0188537092e452402987d282b738842a685d31c5104de01e8def0a6e035c14585d3198a15346664117822e37ba020c4550cdd00f6020803d07ee14442ec831f1c49019e7328c9701aa33ea01ec1f900ce00f40208269006237cc71083090a3614ac0c590a1026e352471684750efa056c6638e3282b714e42a6854f0aa238a47178db50afa177c0ad86fa8317010401882c50596375470e82330646153c2a885611c5e36d4136868303150c8e02082330a5600f401886bb0d721ad40b0850d115216642048896846714ac13480310d761ae40b0823311261432119cdd5058a0b2c2a785511c5e19cc6da41f980ce175c01e413780621ae435a869c80ff04cc6a4403d808237cc712807f1c423b9c0188c9719e600f403f8e210a2a09a435a86b7063e0e7c67b91070fba03246918eed1b6a245433b86f91c6501fe0188c9719e614c41c180d11969019e70c804180fe0104033813680ff010403385110d761ad4295807f0b52380a09bcdf70bb637fa08bc54d1edd01fe03380410bb237da020c0670a220c2c13480310d761ae435a86b702c201fc02081170a3604dc29581f9074a2c445938897112a2ca4191850d0efa14e42b0854d0a9e2c942e585931d0a18dc37d41f9826e14ac08b807f01d2019c2888269006205840fc93330d721ad431486310cee1a5c352821b1c6e392c6ec8425001107e607486bb0d72122435a84970876391c34084290e0616645974137822e01fc07480670a2200c424486b5092e04dc29a843b03f217547238429095507e671d8e6b074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fa1aec1350a0a13dc1ae89310d020d3449685a91276166476e435d89ee13fc1a7831119563b6c2b9813504820d7434082f111f2233c0cb879d03aa4c5a1aec34f081609021a6c311062a264209ac311032a3b7c1d184291d460d3c27b84ff062232ac76d856f000e1a6c7658ee10896049c753400787460c443fa813506ba3b7c1d2836912de0c644ad8007099e432425c89870126211a003c3a3083e0c644bf84a3103e13dc27f834f062232ac76d856f0a3e09041fb8ecb197632fc183898b098200ec8aa8ee10f8a1f2c2a385df0f321c4400385830afe1772003d2270f761e243ad800706990da609a831119563b6c27b84ff069e15bc18a84cb06d10e9627b84ff069e04d41888cab1db615bc28283150d0210cc24184b70b523b741b483c2826b0e8c28284f706220c541a9813508c21a0421984b70b520f0c767413589ee13fc1a783a306a60dac766856f1da20c4418a81350866120c1b4c03b08a504d61d1835309ee13fc1a7836b1d9a15bc211836906ca0c443fa887112e2132c8648135119e23e425083a488c3447c4bf846112e10e8e27f834f06223b0475e835f1d860e8c288d1ef0329109618a91b887470c447608ec507461184235842712fe3a842658315024e11521e1c95b0b32261a1d1c4f709fe0d3c1888ec11d7a0d7c761856f06b20e8c4b8911f108621c425484cb026a233c47c83a59ad225f21d1c34f06223b0411a837f8d02102a1bec12708710dce1b58ecc86d30c4498d8cb284830c441208ec11d960d4476a424186220904188903f06ae417a1aec311263632f2191c8550a0a13dc41f85a90b32036a154c4c305d6428a119c3110785061e85c91d28127024c1a784ff0622061c11983230e1608d4154805d06ca0dc481a81c30382403485491ef20720884200847480bb08d4188903106d641840e181c1202a000c188903106d64184385834f09fe13dc2b791ef0cee00ec83290670442177c02e42a9812608d4188870b069e13fc27b835906a60d7c82081c3038206ec80780031fe201b415490451e5e47bc33b803b208e41242ef81f504961d4c3de864a855315143a891290b9a251c40587131bfa461a11ac23506220aa2191c09306d2100c1ae8369074a061c191851086d30d740c3823306d2024c82f83571daa0d5483d81c10006010c0e1901b03760c4438585370cee1a840968bec86d30c4426e87c70e6242d421285891a56251c050859107ae0dca1aec311030e40fc18890330466061c049835b06ba0d3c27f84f706221c2c760904d038607040dd901121523fcc2b78269862219dc350803b20a64154110824b1d5908ce0c38093069e13fc27b8311046609a481f903306b615cc8264269869e13fc27b826906a20d9c2b9906a84d30d3c27f84f720be0d542b9907a8467061c0498233069e04b409984ff09ee09a41b2836b06a615cc830426986221c2c1a784ff09ee09a48188f8906be110c82085750d4200ec21c8459223e25fa134c34f09fe13dc188835906e215cc81a4233830e024c188823304d20aa61548ebd06b23afa154c36506a63b22134ced504d20d44765426986223b02119c18701260c4445082330f8e08d426e824186d20d74819423586da08d2119c3110e6242d41198d2b128e02842c883d7112d08ce049831106fa162411a903e830f09048c38739101a061c119897105b600ac011801b005209a4739895c8483061c119897105b600ac011801b005209042f790bd10161c4c1348d0d12b909060748311087108ce0c383f7012612cc189831106fe0e7c1d187c70e6242d48c38d2b217a251c0748039014217bc28c859107b64e0424180a3119e226c120891b0f7e088c4ba82a90466034425ec3111d663ae2119c223103a0c1c188812d25de447c4b79011202e0d0c11992c90f0912ae1438c8a8747024c25984dd09b611bc23284bd098209a44ba896f026a25f21bfc09302bf0d3c205415d82ba057c3ac418787ee024c191846b09ba1f1c85a89470b2242f42f787311a5602848c380e905b649bc3e290b321be0d3c188840b25a6120c1bf84e909ee006c18988b911c20a6416e8861047e13240c380d911dd0dfe47882dd0a0a13fc011831300520a640628da107ea0afc10685c7120e23cc43286f51df6081447e431f89661de44a3409381260c7c4b88323a1be11d218fc26901261a12134c311062a443c1bf8680826b0c5409a4093812612ac13484b304ae0e8c2ed84dd09b60c8c261887108120c7a2edc257074609a418887c70e6242d46958947014216447bf45898e6242d469583ab128d0e8e25584b30ba6024c18887c7084a0dce1b98958812712ac13482db096604f435883070126102434285db1036162425e84cf09960e8c26d8ce112d6256c43687c50b2e164c80f82ef08be103c31f864325b21e643cd80bd0ee91626255809304d2102434285db0b1212cc35e83110d0e1f1c39890b506e6461c85e84bb12b2109c1e14687862a136c25f84c112b604d44b546858056008c00d802904ae2572340c4b50e3919ee18886378ada111e0458388878737ec6fc90c887470c4c18884bd095612cc24183a309b61f1c85a89470b221cc469580a107b60dcc2ed895887470c4418a847521be25c41e1871c81271624255826906220c548259031012640fc1c2869b209211048dc897e8127) (ReplayFast.packedGroup 6 0x14c1b2835300b9019e0298311022e001c0e081bb0386019c7f7900d026a0c4409681331f0e43a47b441358622045c00381c303763fbc0e0806706221384806812d02663e1c7b48249007e087c3da827a822f00dc003831106b2014c0dd8ff10a9600dc1888359000e014c0e1918103763fc409681331f1234547b540658622019481a8371206101961af8359208100de09a831100ca00dc1a784ff09ee15bc188800700a604d403280370376057c7f981c3022e0704033826920ad057e09a8065000e014c188803703760d447fd81c3022e070403383490e8a1f443dc812d1f25045e8088351203501960328053000e057c0e08fe5026a045c03680650622415c1a48deb0e8a3d5c3e885450781045e032800700a6057c0dd900480cb057c27b84ff069e15bc34d91ef00a6001c0e181bb0382045c09a8311032a152c036818703261d4489480651f7a4044829851d217d0196029800702be06ec0e184f709fe0d3c2b7869b026a045c0e091ef032a152c032806d03261d448948311030e0c1c28d83491e6e3ec47f08fe30bbe092c1f286031fbd061e8278fdd01b6409484a8043030e07d2032c13500a6045c003815f038206ec0e184ff069e47bc27b856f0d3606542a5831100ca1d4489481bf214a413a0dfc13500a6045c003815f038206ec0e184ff069e47bc27b856f0d3606542a580650ea244a418881bf0a3a05b46f5905b202106fe09a8053022e001c0af81c10376070c27f834f23de13dc2b7869b032a152c03287530f7a19dc7d88fe11fc6092c0969204832b19dc18383111fe63fac7d28fff2002400c0ac85230086459411085df0a8e1d143a486fb0fd6164c300415f82be04d408b831106aa175c827415f82be3d4c0df8311022e42441a781951986173484983e121920f2420541bf81923c620afc15f037e0f9484941bf82be045c2e6909082bf04d41aa831102be0f94828415f822e0c4409a83550b92413a08bc34f022e0f2c205411782be0f1c2c8802f06260c54119849f022e0f8478d80c907c63d5208bc31302be0f1c18a8591005e07dc119849f037e132c1f181171e3203247a94277825a001a08bc01b069e001c2d984d30402045c2d388b2822f014c00381c300360d3c26981c100460e7c09a850509ee00ac2848311062a16ac16f811703d20b1c7bc81250266443c11c863111fa1ca41a180430a460d243a2874b0fa21e0c2a283271eca10a480042338a0a13dc35a82bd059e00c40f485aa837f0c447888233019206fa0fbc15f078e04d41aa8233062217441f09050837f0f8c7a54195862235fc7274135800e014c0ca8ff7037641ac188903306ce417c1a78134832b06540298007069e04e480b8fc3031a071c83a84f709fe15bc33b83112066010c8f7869b20e241cc125908a836b0be40fb4195869e001c188903300a60704835836720be04d670e8e1b081617442eb906f20da0f841e390c880cf0c44854800280a7006c01181bf000d00de01b903f06aa41ea01bc35b06a24132003c34f09fe13dc1888007069a00dc2b9403b9552202a01bc311000e0d3427f834f064247bc09a837f0622001c1a684f709fe0d3c2b783210d3647bc1b480530cee065401d824504fe1db43b591290fa2019c01b835720e641c490e91d31fee06d47e14067862240cc82991b31fe606d47de803523a500ee27b8311000e0d3427f834f0ade0c8437b869b06d2014c01d8677032a04d41fb802b0046006c26e8a290f8e1094398812500ce04ec074810904360a043b5916b04ee40cc82a85470f6509de003819506ae41cc068824d028e20e211ac92710b203cc8f04067832a001c1888f8f06ae3e2a01dc4f70622001c1a684ff069e15bc01d835d00a706540038311202e0d5c808403b832a001c01d83570622014c27b84ff069a0d3c2b7813506420c4482a84f70a0a1bdc37a899700ce41442e68425209e24144bf85ab0c8e1e7449a4067932e141427f85c7084a0f944bf82930c8e24d2029c00709ee13fc188834d069e019a01dc4f70622001c1a684ff069e15bc01d8311000e0d3427f834f032a014c288907080a706548398007062209dc27b84ff069a0d3c2b781350bde1aa437b85ef1326014c34089710bfa247c46d827709fe008c70090cd041a445c49a824b1fed014e28284f70b52014c83641958622001c1a6834f0a0a13fc27b836106da15bc2b9867706d23ad40ca803b23de40ec81c83a3084a118411a86810b52014c81b43a38bbe0db41b0831108ca11ac2a48fef036a3ee401a852123a6088499543698622001c1a6834f09ee13fc2b7835d8d4e06521a6cc9106c20dd41b6903486430c440ca424186a60d7c76142358c2e0d3209ac2350481001e1a784ff0622001c09a8cab0a223b6a09ac311000e13fc1a783a306a60dac2888ecc80a7257c2cc8992800f0e8c28284f7000e10fc029835308ca1184340834d12be16a44c985991d9d014e003834f09fe13dc011831119563b6c2b7813506ba09140298681032a00ec35384bd1dc2191c125897d1d5e43d488b405386ba04d41a784f709fe0c446558edb0ae615bc12083f7000e0e8c029834d032a1a6c3788ee10c8e25f2029c50509ee16a476e83210a0a13dc2d48315062210cc250843901d23b741b48967132621541d584bf11d20a7c49182d700a50da676e85990126)) (q (ReplayFast.packedGroup 6 0xa603380b2800f1efc233927c800322cc151800100b213fc27b82f3000e04d401486f30dee15bc01b8409064100de1fb8059006e0c8c26d403780b21f1447790af016e4e8c4304029800e000402c84ff09ee036c2b783f708120d0c01b80290f8e136c2618326805342d401488e881b719ec06d413580460a8c1798f01020e00041fb813500b2019c6ba82b905c2080c95883e3219212840c3c327030e130c08bc7212239001e00388c10622111a06dc007022d02de47788e124ca22f2000c067062200047808f2681671bcc9584029928e20aa000c3a3062200041d2801b005202dc06d904111920eac0598f1481b7175c05bc50509ee16b41d280012106019c2e890868003141427b85ad074a0d3c18883871b82000c1e08677016e00dc1ea9063208641f4350869b0a46355400080da816f0e941e0850509ee16b437b801b062200a484680b704ee23221eac50509ee16b401b908c874b101c02c413580ce3dbc00381350812230209ac6b50a0a13dc2d583a500ce00dc09a43a78062366c6c984231b490e9635a850509ee16ac1d184910d6e0c541d286f90d3615b42298409006e394c0ad889c874b019c74385cd1cfd0e8e00388c087431c343624235859e08d213dc27b1266267c323898286ff130436c436f85da1dba01bc03711d10d564138093115109fe17a82ae84f724cc31d863d131508d601881ea83570bbc7f3418985ca4aaa0afc36f1d75019e033800702be0624204883a83130164254815f00ce001c0c485c5081223d20c4c06707ee016400385b30812255c3b782ef10d1057e03383f700b216cc190815f031206ac11a832309b61f143e390af0e6209fc0a480e904f634344ac427f85560b5c36f892704fe25f2191c3c700b108d6049832107ee061c4b384c10ede136c1558f3f0f8d06ae0c480670b660e9c42c418982be001c27f84f706ce0bd40c482e10de606ac41d8323108506ae0c486f302be0164190806707ee06ac11a4323896e09ec884921b02660abc2b892fc846b01642e989590f8e09ec05c873101d2478448c41ab80b20c8403383f703560f842e2835483570624379801b005202c40538f1e83130d9c18a835103121b84372830308a606ac2e2890c8357141427b85a900b20c84049883f0646211c2cc920108ce40943e3867d216a1afa0c4c15f031201641b383510a0a13dc2d4832100ce0fdc18a81ab090608d442a883f0b324264233884708aa048c193810b055220e211ac09305ea23a415788a883570d9c27b850906220c5421a871d020a18aa0afc0590642019c1fb850509ee1424188841b03560d9c11a85a9097618a41a8846d07460dfc09f84c30f8e1f2c38883d50126259c1d2815f1cbe415c84e83a1083e1e520afc6b70dca057c86443d580b2019c1fb832106ce106c1bf87cb0e220d4423684f70a1218a428285a90622215441f8599074908d60d580670b8a102c37982f5046a0abc459437f89ba136c23684c310fd08d617a836709fe13dc2b892fd02720d6a0d5c0590642019c1fb85b30a0a13fc011801b0052171c1f083e507aa1ad41d388870162130c26d87c50f8e1cc411a837f00ca075408390cb03550f5603385b3030e0e9e02c83f7074d061e0c389a2878f13042618886878700c416782bd03d50dfe18988ef099221821adc2e125f1019e033831106fe16cc02c800710d2130c1ad87c5215e4adc494435b800e01641ad81f487830c441bf40678b66141427f83670b8e01641b3800700ce255c203886905de1dbc1adc4a91075019e1888387070a15b409982a700ce0bcc02c8311062a101c1e183a70782443c16f835b060a35a437b888287870d9c45643c18a0a13dc18983111e020f541eb84b90b550e9e19084c10ede136c15582ef0f8e208c79f886c874b16cc4e890950bba1b8433c80da8747141427b85a900b221fc436888310e21664236926086ff0dfc1c3435580b20d9c18a890710ca119c47e835508aa23cc08582a886ff13fc27b8311074e0e121acc3f706b10da622f928526e90d9e37a82a705ea0d9c170830486cf019c00389530cf622a21b2c6f125050d76419809312190d6e25484a310850d662678023062600a48b883ea86af1e843e54355899a0c540918cec86a32144049899a864f0c9c4114349a6d609aa1a1c4a7094a259a193c09311050c8625484a5107d09fe082827e860f4dd43d4842e85270b74134427f86220c5431284b7087509ee1888315096e10d213bd04b07563c5a134c20d050608f2125c0bb02a506264bc80931085019e03380931099019e13486f509ee006c125821b00ce19ec0c482a705b2172c049840719c220ac2c88d2e84d3172c253824b05b20c4418a809310b2101c41184db05de1f143e3876f216642d42d993831bc21b0c05d88430bde4d942194067800e019a125c093054e092c23a84a71046101c419882b05e635a442c86f50609092e16e883484670b7414d82f5060907de3e390b51bc107d620384da837f187c73341bb8dee0b8414d8304832b002c26a4193838206220c3c09310b1057e011801b232a041a09acdc51cc9045e4a98067812620ea029c6310d5d00de2cc88c8800f00dc033846100a6001c1a78311062a04cc887840a80cf0c5413b90d680cb0bcc8ba405d85e64392029c03700a601941a9836b06ca4182029c03700ce) (ReplayFast.packedGroup 6 0xc46568ca517d633420acc6b90d7604c40ac85010ae5056600086b90d7604c491b850d02b204ac16782c50aa207fc35c86bb02622b3a0acc2cf246e1ad401886bb09360af424887f502b216a42d581e907960faa0acc2cf00620af467241318002306409840738d6a11c4021406d9bba37441b68cac80c3000401886bb0d720af4165823b18f61a84030850d0aa207142bb40618a024382022c00900d6010c01886b9057a0b1435a82cb025a04cc11c8159008a134c135807300c207e4034c6a11e41018624b849108ae00c416582bd047201a403680611c3a35e46de87e71cb901b66b58dad1bda1f9c6ea4061858a0b2c135815b1ae6359c6c3806d00c1056e0ad8dcb1c5e152c68a415b849a111460640699a82353c69f8d371aba01a4030415980620b2c03582bd0472010c35d82cf0936122435a86b7092e07a40db815902be0fcc21a815b0a4e07e45ae8b61063237ec70484271a8907e601881f882b71ad435d81b702b507e60fc8d8f1b4a088c69d415b8d6a1ae401882cb057a08e424b8489086a18c40ad83a703f22d745b483190b32380a0fcd1730442089c6a0415b80021aec35c84910d6a125c4668b9b0a1a16642a784551ca6056c5ca41b78a4a16aa0afc489092e126c16782bd006207a4165806b0472010c35a86b702b20fcc5c88b5f13ba10d486f8b8882b30f6c294804b24a6367421b41318ac644f2047c0311b4e087c6ae40738d360d72030c6830ee10026035804300620af41658ddf001201849bc81c700e6057c0db8239000200c46cf8d53007e0b3c15e82cb092e04b40428d7b01ce393c06e802d011e07a46fe8b5d0e921c9407c846b16c9023e0478e4f1aa600c46cf8159012e34b40318f391bfe04c41e280cf1c7506de099800882bf00240188d9f036e377a030c0090062367c6ef80611bfe07e40af81b715f1057e0af800880c300c46ef82bd059609448c4806084a300c46cf8221043e39ac85d8d5283f30d1c71041b7843e16c20afc031057a0b2c98f40098062367c6ef82bd0596073c004823b1cd6088457c815f00c304ac56840098062367c66281cf1bbe38847898061112209440048dff036e354c0fc8e6f024e1c6a0fcc0010062367c01a86bb0d72155c286852d03f23992128cddf059e0b146df83551cde1a544a485530b29002600081630062367c6ef86bb0d720af435a82cb217614cc11c8d530a1a18ac318821f0aae19dc20d8e6f0012393a0dcc0310a2e144c6d241318912125c19c412b80620b3c15e81e90ffa08d2035c303008704ac7388e3306b2124424b804303721a7c09884531cc201ac1b0853e8373010c0958e711c660d6473083611f9e3362035cd891d1e0b14165836106a633646e68275038609445834043825639c471983590d6e010c21f813100d637340dc8191163a24fc58c41318d3e3a3c2208e6080d73cac7194043825639c4719835904be010c743854300d61e3c3ab8131128a3732098c491092e43ac22a406ba3060d2c6e6806b21d63622021c00104be04ac7388e3306b200c46d486bb0d72124435a84970a9a04c44488b1b239a1434746850f0a523854021878923063734875845d07f20972021c043220e44a401985fd02e1097e0958e711c660d6458a8131837237342a5806d1ec504ae71980311b52145c730835f02563a3c220867f068904ae7198e6106be0d6435b812b04ba3734098866f048a097c1c18f82826338cc730835f006236a41ac8491092e10fc22a918302620e8c01a8cd882570d7c29e80311b52145c33b86990abe3a343ee87db225245ac64d8fb51ac204ac6c443a3806236a43c491290f810d9e49b87e086bb1ae435b935686b30af4162830486a700040b186bb0d720d7c1a98e711c2a1544294850c86ab0b1416586350ce50d4600081ef03d6025c892432783aa353417b82d31b2a00bc03a85910647099c0f5431580020bdc0ea820d0f62491c0a191ab0c0e00b45c693ae86270bd4908427b800214c49814267800232740834187850e3f5a09ac20d25ed024e31a8d5080cf101c26e40298556052a00dc6f7049d0006000805900360d9c01482f303aa0c8c37b9153080e061a014c05900360d9c1e380670a0a13fc27b850903a220cc20384a90126243426d86f701a61f1c9b288f90e6206249ba88f08037016400d800110a221fc20384a90052267c6b489068053006c01483508167082c63c402b85e204d2011c2832269006e33b800100ce006c31a802321ea00ac3ce842504f500ae02c8407000222b442d8827095235a2011c01b0c6a019c28284ff09ee0c4c28481d10046244c31c92cd11f9008e03382f504cd006e059835d0cee000416f806705e620640ea80bb00461e74157831521ea1be435a801b05a600bc2e68e82803700ac00d85090432432c69e85a7232d0c5633b805909fe14243368a8b0de61b8c1ac9153064e311c08592ee8047019c000881901760bcc33b82df09fe008c911828d060a0e8c18a86f306a90c5688c84ff0a120c5486b866a874743d4456818510b50d76033800100ba02ca1adc2f506b502ce02c806706ba20cc43284070952407c0598912868711b4970432380020b7c3ae806709fe0bcc0ea922522a10c862608daa86231bcc8a042778dee350a09ac28322ed036e31c901e816f0c0c0e74037851a4bda000c0011115))) (q (q (ReplayFast.packedGroup 6 0x475c0fe8375003a488a1c1c2411d790dd611a852502663912165cb1d163623fc4e2423585e6071c2c8802f21820b7486a804d0441071e17982dd060a0b2c35a86b9059e1aec0188009047608e40e3823503d214b41ba8629181e1a842d483cb07190dd616e82cb00620bcc11d83050d6a1adc30f86f886e300fc2a68384838f0b2c16e8031047617bc11c86b50d6e0bcc18286f91b3a18741b880310d761ae40e39379033600fa1b8c0e90d6a2b8492089be86db071c444401d803a004c058436789962f521afc46325190d760d9933a86b307741cb435788ca100c26e43558b8a20621a9c0410dd50d2e25f8250868f198c32f803e868b1304251870d1bc10ce622f840f09ae495c217427b83aa07f4869827b03d10cde1ab83ac8633133437343078e6242d48c390c50d850a2e25680f3060d07962df85b9007d078e0f181e505a509f6267915684eb021c041802c84e747048dc4001812e0134000426b847e37249c0422d85ce08b430a91090b3a00fa020c55322121614020425f8eb6074a12ec63305563382128c4a309b102468c380911a5509262618bff09ad089e2f086950ce1037e3e1844b23cd000600080de8443000434442078002139a0fcc001184d07ce0008c68837b000496841b980022ef20dbc001167d064e0008a38831f00045274173800213ba0a2c001028905c600086d482db000477f415f800216ea0adc001040d0566000865282630004905412b80023e7a094c0011f5902ce0009130811f000469c408980020f3203fc001193901ce000930280db0004726406b8002444a034c00125c50186000918e808b00048be4043800211ea020c001229500fe000850c805b000401640358092064a019c4a709820e82004c001008600cc020803502c600242ad806b00621aec24d86b90922122424b8073007e47a429e804500c2086c03485570a1a1f3428781f9236a1f6c8b58fb52616358c0948ca480d3125c24d8031092212248f480450d721ad42298c4f0d5614cc318841b1e6211ca030c035008600fc24b849b0062124424491e9008a01ac0048073006601042ad82bd0596018431a8453189e304c8bc86aa80c3000401a8043007e125c24d8031092212248f48045001201ac039804102c61aec35c8da70aae14342878344808b00c421f84410886369c0de8d62807f00040358009006a01cc019804102c600c435d86b9057a124435b82cb092e145c02285332176143411c85390aae157c22987dd2252018457c8c17182605c40cf803f1812191c6ae40618002002428b806b006a01cc02086b90d76058c01980450a66143485d8557008601840348441068901a66ea821f1a9101860478dec808b0004004851700d600d40398043006601040b1818d0ab600c435d86b9057a124435b82cb092e08ec022852f0a1a14e42ab855f08a61aac3ed8c4f1632315c60a916b098a067c0308fb51862110417680b2808b01ac0048517006a01cc0218041008a01840fc853d236a1f6c3f0916b04e63ed403481271ad501a61108e391b0604a4668404580620b2c15e806b0476010411a8b5c808700cc0208035001201ac0188d9b1bba145c70e8073236a1f7489491631a9e42ec034816c8067010401a800900d600cc6fd80311b36145c70e807300d900ce0208035001201ac02180450a2e01cc0198dd11be614f48da87dd0fb61f84894916b04e6458c7da8e391a8a35bc0948cb0806701cc0198dd50a7a145c67191b503e632b43ed8d41025245ac14540738d72124435b84970cee1fec0c540338a2e1ae424886b7092e1a2c791803300fe338c716926900e501fe28b8cb500db46d493487dc806700cc03640738fba14ec71786950ff501b60b9807e806705cc791868b0a2e1ae435a8e27236a086c3ee91070066106c0998d5b0c6214b413e40458062126c2488489092e364c8f4853d0062363c3458ce303e632940998d3a808300246bf80090082156c70e83370bae063a020c37506be0dc465a8e1919fe3efa01ac00900820224004855b00d600c402081cb057a122435a82cb092e0114036823b006a1c7c219812b15a900d60dc803119a236946e3803506ce2452036c0090ab601ac018804103961adc58e82cb058a010c0228b190d2a09b458182ed0bde1adc58e86b51636002415e8b17094e01b48b78ad50b2208d2036c4c11002202c85787a30dbe173c26d40458d6e1ad402186770df10106004855b00d6010c01881c700da04ac56a82c5059604b413580310ab6071c248849700e6010422a82cb00960b1413586b909121adc24b867509e20112039c55b0d6a1adc03986ab0df101ce24b849108ae04ac01882bd059642ec11c8f070d6e2b4c5718adb15a2191c047406d80d60b141658043001204b413580310ab6071c03680411afe01ca020c4910d6e125c34a804080e71adc58e82c5059609ac5818491092e115c68e8b1480db01ac16282cb001204b413580310ab6071c15e84890d6a125c11d843300da2c0c38f8de91b8e09246c1406d9afe0022034cddd04423962030ce2d04423752022d23524a5002600480450d6a1ae4021806b00c201a401886bb059e0af4039813102b214a429281eb092e122421980310d6a056c036815f1b3636946c9836d0e3d01b624b848908661ad46f4806d0e3d057e56a8ad1044238241b68e5882b7) (ReplayFast.packedGroup 6 0xc01643ab8586124c37643a7a1b248321d1c1791c810e8620884cb07b90e5e0cc80c304010e366388d0d147d0dd625c86d686db084c95e426f8ca208541374363895a03cc217436187f246c21afc9bb1bc226ca1a9c0bb021606a2159c4cd05650d2632e939680e70bdc163821500e5078e01881e2804f0bac013424186c20902130c2bf04c10ace09182b2859f15ac167433d85be35d2011c2f10045015e1728056862312e4907412b858204aa01ac52b00690c062cf8f8085ff1ad4988415b8a02056a0fdc2d703f50b5617d8aa082e70be40b942cf853a472215ec2a1123905ee14e817a82570b3c0954259899a0d1c375423b899a07f617082f50469070e20890d682cb12a425289c702ca12a44e581fd188a1ad465182c30576132c0fe84a9188a070c25082352376274a11ac6f306a60c420b2c4a502ca081625489c682cb12a425181651391061631c800b019e0612005d27b001648320fec4a3095227220b2c165188a070c25484a105c2483c4e7840724f61f1485990af1df627044e1920d13a61bcc36991090c1e166c0af81fc82cb034c622416385ea1bd41024161a24237240df40038006058c0e1890902ca058416f81e9014234242c88d27105d08a635a822882c7000c28384f902ca058411a82df0d6a0f0c00481e9069e16a41cf83d102c6058411d8f2b1b1a33e46d8423b9b2e33e46f9423785f60b4a11ac2f30679070e35a8003067a0bf412c81c2843f1f1c6d741c785ae34320e1c16502c20b840f4800283170a5411b416f88ca35c20b3c40f0515041e142816e815f041411c4055a2024802013c11506bd00869c1934f256d006623682508007000c17988b08007006427c850b00061ad4010862b046a1adc37c8e8c8043008415288888043000c05780090ada222200cc003057a059c0b0801900420a6c18286a10475008600182bd0d6a059c0b0829904720414562401980060af435a8021004e0154141801880ab229c0b38161047608e42f780e924822092013c00300420a6c0e3888c80430a5c9bc401991461adc45585010a1619b4447863b0032062c7374019911e142c35b85010cda22ac31d83031d1d000e0b2816700060b8402a400380060594010816705fe009a001c0030b22070c4728599118a239441484b305ba22dc15d81610602006446b90df050223343e384b50f0e328c1fb88d3097e136a057c16302c20db2013c2d3020e006600c8027015d070e0b2816700ab0d8c1694003805e4354001888902c605842bd40039112000c17f937880070dd416e82d50006035410f40038032009c05781c302c6059c0b08349025a04cc1d2816302c2000c7828f091dee015477a437585aa0fdc10fc8e511ae179c42f4055843e01521b1c0190042009c0578106867b05940b382df1a12323c1694315867610d2165c58103a50a0685a873105b23f049c842598032009c057824f11a908de09187b6846b237c45b85f711c908be33390f48443121c2c741fd82521c9a0dec663063106de04281770389060e3128f9a82df065c89a40979d2a3a4474d80d11ddd01fe05389e880b701fc8d581c705e6491c0ea82dd0592181c047830500b608f411c81751eb2058418a91a502de4d9c0c085c5012d05ae23685d4812f46942d984930592126416e809702d629545878b391df618f439e8b431b421bdc5a2418189261264229416ba34a124c24c816b148a191c2298a4c82df00bc2eb8e6c82d716cc24984990e7e23fc085845d02de245c0b58b0c82df2cdc0b5c61102d9025e4e989a513861cfc9a9810b08ba272a03fc1c705e6075416e90d5218201fc0b782f305ba0c1402d807f03ce08fc36481d51ca214b40e390c102d601cc04b9247011e02b497d81810c5201740c685ef0b2208243d885a90df213ec2c38f45185202ec05090f525e218d49a2810b26b60fdc623818322de1b1c4008809136226b43b187a104b2440c1d9418398522ab454e89bb03061d943e3825909b60aac23f92630295060e398879f1a1a0ecc155847f04b236bc3d18768830314b417982dd060a1b2435085a91c8a13ec7a24097812e079c11f852d0d9207542c28d35158e06da039c20300e607f20b7c7370306013c110407f838e1ec417990c103aa0b7486581e9030201fc0de80c126e504de27487c681bf169c37c407f85ba07540f482f3038e3f1c2988e5121aa05b440c807700b9016e0ea81c705ba0bcc02d920323560b4a02dc1c705e6491c0ea82dd060a086c026808f046a1cdc684818302ea08bc11b831505a600bc03f805b22360dd41659237069e200c33b869b024e04dc1e2816f01be17646eb40df8502333c6598ca101be334a140c2810ed645ac67e919301ae39220b7ce3501ae32f209bc4990926114c19e81371bb6386c6bb83b71cb504de09b8e891bce38ac6c0844106c504de0178519026e3f646f84137826e108c7058dcf1ada037e2a385df049a037a09bc16f026e361219ecccf197a32cc6578cd30a3e0cf2165c2f303aa08d439b82dd038e08bc169807f223605d411b92a9009a491c047838d19b60e2466185c505950e360ea82350e6e0b7417981c7045e0b4c03f848b06ea12741e9911b030601341c5810524a50dd617981d5046a1cdc16e81c7045e0b4c0a18d8a85970b2c5234235838e164401787b105e6075411a84f10b4a)) (q (ReplayFast.packedGroup 6 0xbfa15ac04108a5096626682b505761bb4975825887d7133420884b70d6a1b3c8848621056a0aec12c858b0dd90cde1a983a5096e0d9402c84c309de0fac4ce846f12aa10c4074921512d24aec02c8591066d10c60fe84ef0172249416b84b700b212a409e8309061e0c340a4872f0f32384c6af843123c90fae0698352874b13bc37b83a50de626721d2c36506a60fac02c84c308de0e941b28353096e08ea1d2c4b709de07f402c84a912aa0e9426d87c70e62052407492151a1a25a21f5c4b709de07f416b86f3030624921a9c1fd00b212a41a9848b08f60ab41f5448b86a607f402c84a905620fae1f5843688f70d4c23d83eb8dee1bcc1f5447b83fa016425484c309b21f1c398814b089b032496c435386ca016426181fd095204f4187830d089a12041e887430f8e136c1fb847b055610a41a9815688f7016426181fd095204f41e887c709b60c3418784810e7203540a5444d861638c21f5c4ef00b213844ce436580b20c2c1b283eb091611343788e3108f509a630c826888f7016426181fd095204f4238c3d109d11136277849100b110ae39884e887d7034c22684ef133a133c2384365889a016427781fd095210dc23d8365083607f402c84a9086e130c26c87c50f56113435e84ef09da0c3c27584e506160fac54c86490fde1fa42ff842b09ee2672215c6171cad0d960fe8059095210dc15684c309b21f1c39881490f4e1f143d5844d0d7a13bc276830f09d60c2c26883eb153219243f787230fd210ac9ba897b12e60d94497442b83fa016425484ed0612003c002830f09ca03e4300842a89a313bc23dc98908f62602134c2e504d1113602c84c30cee11340fe84a9091610dc27c82b117fa042c26c87c50f5613bc187830b0de626241f58a990c6a134227cc0590916397a268c4ef12f624f4268802b1249113625b8059098613bc0fe84a909f2119c1f5843709ee24f42268057124913e627784f8889b07f416b84b709de0164146844d08ce13e62308988889b0bc41708059098613bc0fe84a9086e136415884f70f8a1f1c47692d913121cc405d844d0296244410a80a104f6206227bc6f31cbd13be02c84c103fa12a4187830d25d213a63e381f489cf16e412c44e188da25ea0c9c2e10325135630f829284fb0bd4267827d02b20d8437544d38cb2193c01f44c788221a3a220c1fd027a0c3c1868440889b131c187830b21661eac0aa925d089913460fe830f051513161ca8f3c897b0be433086ee8757105c2f642ff8d6e1bb41d582b505fe127c2c39108887712d421d44b3872a10249ad41fd83fa212a257c085131a020401644a188123f120fec4af09462104253885301a6213c25784a3108207f4253885308ce2114250823b104246ec42b44af904212cc4278407061e0c3409f84c309b61f143cc86b30d6220c442b88530b8a12ba259c40703fa11b42338841108a132c943810b024620841548836896310441b38395260200048ac44af83fa06b4422845f01a6210224dc49b10dd0cde184830d094a0fec19b8dae895b26142338998893b1f140fa449b88da21f2248c98908be25ea245c48b130211b44b6448b88ce117c4b9448990e6117c437447f8b4e434a223c163130910de187830d027e130c7d341fd888e211442581fd094a128c253883d1082214c35a843688e713743c887c883fb212c0fe84c10d660c3c1868fa7027e20820fec447108a212c187830d10ae1334410813f098607f4239885308eb1bcc72f8fa688e7215c2238845099a07f44258821098611ca0fec84b0942129c0fe8852888f208423a884b097e04fc23f8857088e3eaa23fc13f08ea212c25f830f06160c3426c8fa70f8a1ac43d5885315321bcc31a8a3488f71bc472f44759096101c187830b08ea2a643d687c909b911d642584a31082129c42980d3109e128431c846110ad11ce358830f061a04fc7d34055894e01543df4471896e07f2230c4cf03f9113e1fd8878888f0c3c18686b3098a1e62221c55d0d190ebe184830d014e12c41d74441a30e12cc7ad4437886e328a21dc3951cfa10440a1814108760484943443b80d600b41998434886f0c2c70d4433888a368a145c5f905150f1e39891f4863f0c7c435432586520f1c2f78e771fd21644192915887ff17bc36285911ced0c7e184830d07fe0c7a214c13f061e0c34240874302a9109629992e6883f042c22a43f38cce116218fc599063d0fae187830b022a113c3d787431df5091e31e82eb022a091a1f1c2dd22fd0d7e1af89aa87c30edc1ead105038d0f4e0ba933c864312bc19043d1861a0c3c3ca43cd85ee4b121e5c2db19c10f1e25a9241217a03a4405935109a10f0626e84db0982130c565846d15710ede252832080070bd417084b900050ece2b185610aa21534574805d15a90eb62c28644846b153c34d856e8007000c11a41fd800607f211dc0030475096600182588003000c0004275800609d20f2c00303c90d1e001834686e3000c1b8404180060102116c00304590d460018350840f000c10341f3800607ca0dcc0030371064e0018192831f000c0c74173800605ca0a2c003028905c6001817082db000c0b6415f8006057a0acc00302b104c600181308253000c09442ff80060bfa044c003011101b6001806c80d7000c0354069800601a2021c003008500fe001803e805b) (q (ReplayFast.packedGroup 6 0x1f143e390af0e62071c5fb8bfb1776499409a8bca84bb1f143e390af0e62071c12e8c2488f727cc0538be088eb05d486581ed0d92477a0acc2f502b111ce5608a97157911c69c18bfa8863031c7a0430989ba1f1497b8bfa85ff065c148887a856b01b4354428588da2e5212ecc2124ca3032044c0890dd1080e0988202802346f4008423b8952129450e41698b46167401f40d981b22e8c06c8c8717f2051461182f305be101c59b82a304a62afc51882b5098612a416b84db0f8a1f1c859873102fe052c62080c905d6055a06cc16901b22e7a115c3eb174905a606c8b5102d2101c17f416993c24b3c53180d51749036611d8a2d17ea051460f81d505e60b6c16f8b33157623fc12b8c8918be1adc06c8db321c6321486785f7100e202c3af87131a56028487c80f703d2167c1698169007e0824048822b04f230f211dc23b028a0b7c12e8431080e0a1211dc2df13e629dc57780d517f6036411d830881ab130c25382ef1d3a34ac06a80c90e29113e13185e925710c868e591050641113616b814a888f1bd453243d18b224bd2185c33308710bfe17f84c314c50bfe2538a6309b627843e382db17421cc485a86c3043e1efc46891870bde2d8c074829316e60bac154810d0222000c3194285894e0a1486e87c709b613742618ab107a22af2142c4a7136a3004142425d85be129c203830b04ba437417f87c715fd097620389b5143a130c2cc825d01760d52220c75b063d10de18c831e8863129c15382df067a1bd4878841f08534374274441f936a0ab4519430b894e107c18588ff05fd107e50e89b514660ff46b443ff8e6242b21f5cba10c762dca1d7ca2f18ee28ca11dc407094e0ebc26184db0f8e42d43b3817504750ebe55e83af0f8e137455883d188de06f454f43afa16a1d9c86781751511072e0ba81cb0d4208fa1d4cc6518c218ec61943a59716029c4f0438f880e4c62048c6b92271000e001809086cb000c37f435380064b22008c00300210cde0018708801b000c006432d80061e6a18fc0030f750c660018704861f000c37e430d8aba1a42185c25718c90c2612b8be085ff095c5534285850a28ba17cc2d917c50aee1ff86c2856b28c464682b189520ab62038d68850b1efc4ff426fa1ba1f1a0dac20d1b4105fe0cb81b5017605fa11dc23b17ed09663fb87c484771efc5dd4159899e1bac3268158843f49bc880801883fb0a6c02d40378e5a082401b41e5841a0a141c741558dee29920a2c29900b503e639e88131b464e3c007c635000b042c0154003828a01640fe821f000a220400780f9099a000c435844f09ba05543e340f9801e087c0028145110207f402c84a9027a0c3c1868873097e11d2007c005028a220410f8059001e058c0698488801f00140a28881043e016443e849b08ce12dc11d8872800b01640fe84a9061e0c34358813d000a3e9c25f821f028a0c2c439816310fa003c433831f080e102482f400f80b20c24185855d080211cc1bb4005843e0bd40a28059000a13340b1849b10fa104423788672372197c00786ed06120c2c0f2832d2079003e002814500b2087c0b1849b082221f42378867237207f437084b3063d0016002814510e500160fe82db0d62087c02c84a9027a13b40078005061e139418684bf08ce117c232844109021e5c1e880e90e72202c3e38d2b217a1b1426d80a10bde0fdc1d48259054e1bd435786a90196088c07c86050e0e1fb212cc97312c24e644a6421f828a13bc44241bd88120c920aac79f075d05160de81fd00b212a40a284370d620ac496c80bb04b2239c1aa890a828b016426181fd095204f40a286b108e105160a28259037a01644bb846d08be111c4cc414584b206f402c84c3043e1ac415882ad028a261420884cd056a2664237895104de107c0aa426f837a016426181fd095209ba15ac1bd088e09620a2c21f055a1ac40de8059098607f4254846512a20514137c73d21661cc43e2814b0292136c05080e907ee4e6415d4145843e1ac40de805908ca254421f84ad05620964261830902aa3bec085844512720be414a865704de38341968144843f09640de8059098607f4254813d061e0c3424087970e86202c15a821f0bde42f417f843f1df612b449c86570c36182c0a242ff837a07f409e830d061e016425484c30f2e202c15a821f0bde42f44c2841107a21f1c12c8447133211bc4a8930105750ad60fe813d00b2130c254830d061e120439c81bd01d211048f081051241087e0fe80590952130c186830f027a12043a18259037a087c15582d705b610a4490810b052624e477d89850822133422a421f887207f409e830d061e016425484c30f2e202c0de82b50b22251c10f896506521f4c4a8841108ca261210fc1fd027a016425484c307a2087a15ac1fd00b212a4261830d061e04f424087390296028480e83d10f8e136c1fb8797101606f489b82b5128e0aee6d78964856b07f402c84a909860c34187813d09021ce40a580a107a21f1c26d83a911ee43e44634259837a016426184ef03fa12a409e830f061a268435882db088212043cb83d101d21ce440587c7029642f436284db01424cc42f787ff0b220fdc4b4929f12f506f60fe8059095206f421b82ad098613643e3873102960ac422641bd86ca0d4c20884b7074a0cdc26683eb25da096415a8319037a) (ReplayFast.packedGroup 6 0xc565148a7f06de29ba0a7c4c3029e136c3b787c713f62fcc9dc8bc2853f3e4c7ca8f89084613e210bc19d0266067404280990102120408e841905be039c163821703de099623984ac833b026415280090dee067405d8015099610ec0e586a10d3615a42b1853b24a6099428081e18216101c5148c4714fa29d44d490df14d9072e00a89f5054a0b7c72281cf039a042403b912b0276099c17e848b05a5067604c816305be067434d81cb015a02ac0c684588397158c27b839525990676152800905be39140e781cd276e05e40e580ab03c2063409d82fd03ae1204084819d250e1164249852083af05043a641cb854a073c72280090dee058c16f80f71946132c29293430cb213da04cc6f705be075c2b480990382072c50081eda4be07b20e5c1d70132070420586f702c60b7c042853d233902660eb85690d361a8415280090dee0b7c04c928b002a132c07b833b05fa09940e5837d23c5072e00a89f5097604240e5813a84cb05d48ef90ca8397132c00a8123024e4d1c0c6826503960e740f3c533093d02660eb869b08b2079c205809703ae15a43508009024e02641e7843883cf102c04b81d70d361a8415280090dee058c25d80990276123c0269233004a132c1f88109007a0a7a04cc2fd012e007415282df0246049c13281cb038a06dc13381e1016214cc04c845a83af1bdc00482df03ae4a2c4fa80f703ce45ec86581e903de14c40d985a90316140c10c82fd2545079e07b89f5054a4edc16f8e45039a44ac03b82fd06920b4a0ebc2a5276e102c0f381d7026604b418a865d0d2a3f2499e431588221aac275861b0629075e17e840b03ce020415282df026604b40eb8175161208e4106854a83af102c0f382df054a04b49db80090dee058c2af919516ea00940eb82d308f61aac2ad852d0af1157e2af84f102f214c49b082c71a01157e2ad84d303b214fa2adc6ab0c6247e41f741e7854a4edc00482df1c8a073c0e6809703ce33a400e81e101620bf416980250693122c09d81090692152e88884588917048c0d7848a8a932bb457a8de115c9014e8e780528a8b151474f80d11de5151e77180cd1ead151606680c91d31150e29881ef075a16a229fc1ef0a7b00f41f744f989f21cfc53a453ba34601d422c453183de14c40f44539812212b227bd1f90b8e12b427b453782da0172299c49707d20b4a297c4a7094a2f9a268ca7f14fa29b42688a728a4b1aac29a851e8a47105c1f492a3007d148626989952545147e2f286aa84cb1a6c2a8826508b1138e16d84e28a3b0624289848509060f72271c81309c6205a28dc68d049a1a4a0c1c4b70305145e2828130808b0b0416681d903f201147bc451382d2350a288c6e10a2111f623e801883e712e40f9451186020d1a287d26d007711b401d450d985e320c9ba8a3e8a1730b4640937514790c261738485082e1b4c18491088a1314ac2b7450780ea46da19ac04f232d07c6056839505ce169c86184b921f64c7419a81f10c5e0b342f1450582824da2280c4eb08ae4b4c20b84ac89ff3e5c8348c4b1ff913e661d82a91571120624080ab005913de0ec81ee846f1adc0ea823689df130c68944ed843213f491144eb890a3f52274c58f007d1396278854f09c30cfc1c444d189820be2256c5a50b3e00fa240c481005907e6106866903f110be2fa842e893b105c549449b8832435a248c5610ace00fa245d0770d55122665184c500111206030839888f719744ca44738cb21162238cac321ad107e24e83afa16642bc9c78da30753042c9bd431f82160c7a1c7c123030d0636090818c863f18d442443098b4618ba12ec641063d09666f08407221908ee1098228846307540f4422b8cce048c015420b882212d46a3418d823a00b20acc2f1136d004602d80d9049e08ec170801102b2082c11582f3067a0514146818c845708ec1c790f109b61f1c39887c517c212240e382f117760a0c240415980b6442c02d82f5055e2bba008c05b01b20b8444f805b01b2093c11d8159041643c41c78a77054e08ac5fd824505e2136c3e28135002108ae127838f04762f8423d8bfb1796407c15483e1049a2eec78782770c32079c7e6420b883e27ca0acc05b01b2046630a815880b7016c5cf805b01b21bdc37989e102320a3420390f10952136c5d28b5104b2298a08cc4a9080e08ac5d2901f14c5016e06c86f70de60bf4181811903aa016c1058c1f157632246428a2d05ae1c843bb872f187a071c43b8a2718bd082e02d81d50dee1bcc170818d041608c42d390c3144e1e746a6898d04ab1cac08f8350846312a4878838f09b61f143e3873104621fdc54483e1154d08c663281c71849082e0ea86f3136a28cc20f8877144e08ea0c6d0f103aa0634254820b0b4e434c05081f509521f143e390af0e6211cc0a5872105ae3092105c4a921e20e3c26d87c504ba42bc55383a91b4631920c6c9b5145e282c51983af13fe0bac9328279041642c440a818d04a9046618182fd01b21bdc3798bf521e208c44f984a9061229dc12281f5002312a43e287c721661cc423880bf017a23ec5fd8bbb271e478406e811901de0042184cbf521e2122a118c4812186169c5fa90f1271a08c453b89f30952122c20384db06121f1497b8c6a89171274244d0af17ee2fec9328bca89032fd4878838f047629dc26d89f317c2))))) (q (q (q (ReplayFast.packedGroup 6 0x148a0bcc45921ae47ec561409981020262073c53308a5035686186f88197445c041409982660db4240402589960fbc1f6924b07360092041c1cd0a120712029c1cd038a14ac797404188ba105c1f48533254644ac0e4855902f20742012c5532319000616f8025113e000201ed0f9066a07aa000c02505be0a9c18282c10002093c265803d0082014c2b0843d0a2605a450f4053881607f2020c03d004a0b7c15383050582000430a824f0ada158c205822d00824a2c0f7859d0d9a134c3544041900a08b201ec00101a60094127861505be0a9c18282c1245a039c35686af239e1964020861902d223640f786372516102c4024001804a0b7c1538305058a0b0415f84cb000200f420883a108760af494391b9035e04b41b0829f172e0a942a183ad273a34ba01ec2a7004a000401e840905be1d7402981ce807b009416f875d054e000402981a7099610f41a783050582058c01e836701061584256822126be07b403a80cb09fe035c7548ed318963ac2041c6ad0716196404184ad26bd00f6265843d0132159c248922d0736429c1c383ed007a020c9af409983ae1aba029c56d00a5000601282a70002102c04c816301a9026616f8305058a0b0c65184cb05821d740a880530ad2158c0c78099087a05d42568736831f132c1f28301087a00fa04cc2df060a0b141618ca3072a132c0b19343087a13dc25680ab079234bc0c68505006a4c8a029c6ad07a6014a000c4cb004a0b7c1538305058a0b0415f8001074210ec15e809903fa0a94357818f11b216141f74099804a0b7c1538305058a132c000843b07420b040b18099251614c40f7829f007a429a04cc02505be0a9c18282c50996000421d83a105821d740b1853f003a0caa000c02505be0a9c18282c1013200040fe86ad239e19642568d2f03de3e8c02780ab1ee6063424290d68003026401282df054e0c1416082bf065e0784306817521961cdc11c800104c9078601282df054e0cbc4fa80bb060a0b0404c815109961d7402981090ad2158c563925323464d7c20e84ad090a193c0f08456865f062c04cc02505be0a9c18282c10eba058c04c84cb065e4a2c00a89f503de432c084803d158e46da197c53f065e05d429e8736865f007426580530ac60cae88b81b701620e741f640538d5a1abc029853526790a9694580152525085e35c84ad0785075e1c281d7071507f610b81fc853f134c0c786a884430d9c8dc853b090a3cca10bc65907f215ca0fec6a92372149c24a85730a9a4d6a0f6c38100de468c1eb41d7809643ba0a6c409095a3f12073c6150d5a473c32c84d302d208b40ec8220809b01dc03781cc804b0094026814d01cd072e0ea82df252243e20a6c4cb0966102421e85bd02da1244195838481cf039c0a682f303fa075416f80c1054e4e7c0eb91972466013c02881eb0b2200bc5ba81cb0711075e265843d03aa03dc298853302da0f748a840e7829a15b4073808b006202da0a6c3670dee053400e80651032155417981d5099616f421e939f007e12449b98179011602da0e0c477007d013637b816305be01340e084cb087a075c037935f013212b4096847283af00940e0816305be075c259840907161a6c2b0853b09ed075e02686f7039f058c04c41cb8d421a6c2b38561047e148c8dc41c1809a009437b816306ce0262046c051065e07b2026c025054a15b404581cd039e00c4026807703960e849cf9116809b15b4152808b0099012602481cc809b07340e7804989960d9c1c4858d08224a1c0d791b8804b0b7c0048025042e0bcc1538049038202340ea865d0246384409d8131009a1b02046c009004a085c16f82f30092070420386f7188a058c89684db0f8e0a9c17981fd03aa0b7c265808d00ba454427886590742154428f408d8182132c05d81d50b8616f421e803f0a62023409d928703ae4c9a046cc4502160634623804f14a61d9c4d2404983aa446c04680492695070615382f303fa07540e0840b09964e7c21d937314f2048409d41c1a73e0bcc0ea81c126e509ee39e90b30e6242d43e2848c8463290c6b284ee842f058c37b802501ab290c4e08af501aa2bda0e0c1210351067653a82a91791062e265862c8133270457a8af706422baa012c00905be02640ea82f3004a039c871818b015a02ac0c681310832132c23b845702da0c04269418b85be438c87c82310b3e05dc2698e110261039e17981fd03aa0a9437b82df01c200748cb8017276e06dc1a88569032e16442d4802f0a06086478640e185e6075416f90f901ee08c429885a905a6140c2c2879d00ba086407081b3023a04ea012c2f303aa0a9400482df103201942aa8199004a039c05680ab090206340eb8477027612b466b8e4081cf0754118827b073205dc23b802c804b07546a6806505e607f415280090dee0b7c0a680250ad244ec0738e40804b4edc8ca80b105a6009483b86da829b0bcc0ea82df21f214c4073c14d0b510266152800905be02640ce80e700de27d48bd935f018a468c29890cb03d2167c0a181c10366134c0c586ab20ee0bf416940e7833a026404280810902039c34d8e1081cf085c0ce80850132020424086f702c604cc08e841901ce084c61a8141001219dc21f84cb072a384421d84051fa61a541e487d70b66101c514829f062a053c7948f491e9e3d341b5851521ed) (ReplayFast.packedGroup 6 0xa640d4840b21ae4a1c1c4830900e9033e17a84e681830bc404840418ec2035c0678e9e807b02fc05e8318804b0a8c0e6401d8002009400e803d028a0bcc16f804100ba0c040ea84cb012e289c37c8fb305a9025e0ea90e302a2066c0e0813080830004012801d007a05140ea82df00821be435a84b9144e054426583e70a2d01062e28024807b20640328555042e05140ea84cb06aa0e5421d86f903e212e451385050332120200ec02505e6075400082df01aa007414681230122010404b803d02d208bc37c4097804a00740ea8d4d00ca0a34091804101aa0b7c1798091028a00041aa86f90d6a05a413188d909d61b5a00ec025003a00f407080d505e6075400086f90d6a08a436582df028a075417985330996127c1f3805d012e465c00b899508a5025e06180c10996051417981d505be07a407181310396063423b819b1a3d007601282f303aa035400080e10df208a440c80650aaa0b7c0a28533099616f404b801d26e6039c1d1803f0bd2114a073c4cb0d6a1b2c0b4849f0bd2492a04bc6b5103201942aa81d505be43e40f486cb06ba127c1ef809681c3009407380d505be08dc37986b7060605149ac90f50182265400b80b101c1039e1aa80248083068c02040e3802e05dc276403d83aa0b7c01e40d5805e03dc066c59119d102de50d83c1033a1f1423690b3016d00ee01d8af281971ad425b8e7c816f30149c78a7a808b0bac277403193822bd49368aec804b02dc05d802507ee011401880010812026457980cb0de608c2065c0990076070c0858c47134a292412b8a52816f00941fb8031013202dc89684db0f8a42cc85780ca816f0004018802507ee2bcc02284090de600ec20881c3056646e409391fb259a4d941cd80cc807702dc01d8aec819b407421283468197290c57b901f271e0c7c95b40b795da2bac57a859917550236252820480ef0e2c1c385291005009603b84cb05be0094037812d236e4d749af4077811a00940228031080e02ec000838b070e026405b812300ed02de29488032625023617e804500620004041c4cb07160e1c953924280eb16340468f61233901160188045017601d41fb80b70de6020a05bc0010df20c0c022807507ca0fdc265803100120004189840b0c6a197c3318511095a2ba4579805308de13743e387c9216a1c3c34685ef08764d042a44083813208c203bca4309de2bdc1768ae680eb101c01880010aee2ba4579846f00a641ea022c03100ee132c0048083081610ec1ca80010aee04b417e830300ea1be486183d9078a2ba49668459198647e48d491fb0c5e0114772407580ee132c041840b072a04b400083f300ea0fd2041c077025a06a203bc2fd0606132c00480310002020c37c807708160e541ec90c3097202b4055843b0a0a063403d81a7259a47e48d4862f008a1f941f14099895205944d240838062000437980770816132c004843b07ee2bcc576846d09ba1f1c85a8549045630d40d38e9700f702b40558481031a01ea03bc4070606020c01880010aee01dc579868b15e1020e7a180cd1d6d01de76b80cd1e9d01d68fd845880a715745794049894e12a44fc40318606000416f82fd009200c4037812d22f64d7c8d180f7219607a40d9804b012209c41f9866902d21be2025c53321ad010633482708063012418180010062104405b801508220bf416f804121ae46e403a818d268e4d7c8d181c90286432c07181e28083132c00480530876102a018c04905fa0c0c00082df006227d400a8041096601dc091804b02762e340844077899627d400a818f1dfa47ec9a3877f0302039a020c041024605e4025d35f2346169c08e86f8808301040c091a71a42012c02640418132014c1f2800909960104065807701061dfc95392df01a9032e4fa80cb2346456c27e90cb1399010626581cd1c8a3484020418f827611640848d210efd026603a809901be4d7a035c4170cd900c602483030002073c00a89f5251603dc03584cb2516005417e82df031e01d49a381c926be432c01881d10d9612ea0c7d0d708b2348427281cd031e07120e7c049060600040e741d1831a4d1c04e81e6839f4a2c4fa8015081601ac029417980ee01345d48082823b132c7d98e170b720b1c10a853102e501ae091813b07e6042423a86f880a7132c035807700ea01340298c7d010501ae06591b70aaa014a025c54f01050126035808b0012012c0358049010a020424081411945012e08e806a808f012c023843480e301c4943411d8116073a035c0490002047403582b30df21ad4090c4cb087501ae08e80010606012403580f7091101ae05680ab031a04ec035928708b201ec26685572586035208ec049023a104405bc12321ad026626687d9039a4a9c0414049809202dc0908123010a0262090c04906ce02dc0248303000200241ca84cb024604ec1f986f90972169c2828ba7090204240ba8e04816f02dc0248085010204b424d8480816f01241b3804906060004265934300a647ec2aa932f019501260128303000205e4090840b02460bf416f90d70092116424284970932105c561856b0cce07e43178cf50dae1be2024c049016d05e6012811d0243022c205411d860600040e782fd05be05e4090811d039200c40ba817704ce0184169853301c646e20e7c40b0049072605b81c50aca445a0c7c56b02ea)) (q (ReplayFast.packedGroup 6 0x2ff2062c1d100be130c14c8185095213643e290b3215e03140088efb241a072c5e98407041a010457b40c5898612a426c87c521662d6409a80c4830b27cc0c289fa818b2d4477d8b4880bf060c0e484c309b21f140e8805f075e301202fc1830392130c26c87c5216600045ac82ef25c2319c9c78635021600ac5a4405794fa073c0eb8a77097e26a42548a7b053248043e287c7215e1eac39881d114fe060406282e90556015c0a48a7501d21144149810b0c2200ac02f937083af060c53a84a3135229ec0e88a7f09824b8400c8a6f0f8a1f1c3e48123215e1cc4387802b0c6a1b741bf82ab029203a414985ef0ba21a320e8c29906b5073e53d8a7d08ce11b453b818314e9072e5e9805717e5072625484a313e1009e4f8802713d907163e387c505360b74178820d019e4bdc4fd413585e204d20e1c1150551070625384a317e106d63e290af1b222d220d9c52f097e101c26d87c50f8e42bc39881b31b222f1c8e58bd08367301c12b8be8835f12e404e41a993ee087c4f841a78bd608620cfd0bd13ad06763e38050832b129c20383cb09b616443e383c725e9064e0be8c2a831f34ac4a380a107a106062338180831b42d439882db1a56461c36280a101d21644135418b994600240c4c4090962070a03bc4670c7201da0c0c63918cd05fe25484a5144105ee5cc846b170505e632893aa808305d417182391c0203a42f7804082ef16cc2594171a4aa4bda00bc11b15b9004e00b80130249039e25b80e682cb0a440cf8f7881fb084c07e929680470a0c1068c7b0ae248c42a7802282b7196c399415988d20c32044c2fb0de244fc0448171056e05640af8359007d05663788609228d022627d85c1011105462d081f2815f0834057414f8c320a5415a41198de204620a6c0fb020200b209cc73b1df504be306851c823b05ec0164109881e118c14541078bee0b641d34103881e10ba07bc2db060d039e17386d7271a2362070c1d505ee08ea06ecc93069a0e0a001c0dd0005035e260872f0e621ce485787c7101a4adc9cd84da81ab076c01640cf851206d2066c2f502fe35d203dc1db00f5032e16382b9047903166c88a6e816f36444d640b19b222a6a04ec6f70311021614b8d74810746b401f4081832e4b1c136810b0496098203dc2f722fd01de26081950db100c6882803080eb186414d86a880df0e540a64041897e0102032c2f705fd014e081830a80a3117c1a5401180020042026c1d51a99012e17b81068083128c19c403b8b0a0dc201ac13102b500c625484d6804b0c7418d8436803f00bc06691aa802b42d400a401d85b6087a00ad28f07fd000600e8015000200c4012801f067a04bc16f815908b23aac02e910b01c1007e19e82f303aa0b7c40c80650aaa096c10b814502b24dcc22c801f132a1f941694031802a035400e833d05e6075416f814502b204bc0254025802a007416f8252802b009400e8015049e000416f80350062346c037917b072a12cc204807526be468c2989159274a033c14c91f9060a18a40999280806300541b3801d002a009401a800903160fdc265843b00020b7c1278139060a0bd40184035804a005400080350966102403b4035806a132c00a800908760004012801d049e101c265857715d200c402982f50dda0f948424035804a007400a82df0a8a01049b783b90792056426581a70a0a01ea018ca2907821f1c85a803115e5009600a801d072a0b7c15183050586132c162912f05ea0ba401a80bb21ce093c00084071452009201ac015072a132c1fa801506ce002400e827f09960b7c873824f000210ec1518305057e0ba40c583f7145216cc3b791a923f218a4700831509de053c1548bd2804b0f0427787c514f629fc88a8a6e802b007401292b5002a00d405d803a806b0b7c00e8159004a4ad400092cd092a121c1ce803516ea02c4919804100a20fdc86b92e7010500d62a2812d21ad005600e82af05820a8c16f843f01024a2c0f490cb002a04b4099808b006a06cc20584071ffa3e5c842922b1f5e3db200ac2df003a0abc1608081251614c40f780150546056405b81cd009a445c06284fb013a035404285a90196138205bc01d055e0b0416f8081251607bc86589f5002a0ba42658025256a000404285651f0a02dc1fb8507262502de05d82a305be056406b859d0326063c08580b681af30a427784d0810b102c06b4081803a0abc15f802501ce04b40998081010a4af4016839d2599039e1518025003a151426592cd092a0e7486b8453016206bc0db40e38f260dea046d1a1049101ae03584588077101c0468230804b00ec00e800105be0f9400a802501c6346c037917b23464d7c2988f7b070a0cfc09681c281c7007401d801507ca465c06bc4070e81009616f81591dfa0054151830505820bd48cb81ef01c6009409680d681c716142a685c680eb456c8d181e88077007416f803b060a0bd403a854d02b200048d491f9120215bc549808b237209cc22c841107ee020e08580b70a8d00ee03a801d00020a8c7bd890105be0a8c26582f50dd604e409785771eea020c0e186d107ee00ea03ac2df003a056403a40e1825e035e22c849d21ad01d603a800123f22a4c682800100ea47e454991a9003a0b7c020840b23720e2422c8411245a0b04097830480eb132c00e800105be0bd4182812f0272) (ReplayFast.packedGroup 6 0x42f44d3409998a2297a009c2990025008e1758115048e11e45fe401381ba1ad416e809b002604140598407013207c41e040138132037404d813b0046004c0c181f301aa042c20383c105521f141d78b0e81ab292c2368a5080470b747d08dc90046035206ec2dd01360bcc0a14079836a488a009c2dd0026471c15f820f00f1035606e838915a902ce1068a1500f6053204dc0b305ba0bec04d80fb0202049c88585c521ea06e493580d504020b1c0d2847109ea089c8e2409b81660b7417d813b0b8a43d488c810303fe0b1c1669367238e026c0094079802604948e38ac700f24922059c20d142a0b7435b807b029a4d9c7d090f504ce02ca0f9d12d15b209440f8c7c5215e2b7c571926515a507b631a868d0bde032c11e821126924bfa0a1c6f9060901ee0a1807a83cf30e46c88c8283c3129c2548a3a83af021c09d41d1894601442079258839f029c5b741cd9fce319c96c83bd17f9025609f84d90f8a42cc3e382ef1fce319c9c1938f02ba15f42a0863f08920cb47d380950ee9024e0858092839707344e9407585ba01d20e2c3950262132c0b683f4837f066c01f414789524b740a341b58aae11620d9c5c10cc60c4a0a8c4f109e605420d4c3950941026e16e82fb0d6e03e478682d3068e026c1894193a00e1f1a06ecc9301ba0d341208372830b1bc46a141758dea02120a7cd2b1735035606a937282570b1c0c9812a826b189c309816c825f1f1c39887c5215e34ac5bc8d911761040e87a9119259503e6163821102be07fa078c19b0aca0732071c9d913ca4b844f4406b80d61152042c2dd010902a65d680a925c22de206bc9d913ca0d0c4ef401d976227a45d7801d1739031e2378b7e818b101c287402b85b600aa05cc2db04f502be05084c481532e6c2368bac811b29842358a5c80c7129c25489ba80bf299c2368a6080af12a425189b28083129c2518ab68057130c5fe92d909b200ac3e34039815203c40a3402783160b440904015800a29b42618027176e36bc3e290b3002a2f0412b89ea802b001453680391df62ecc3808014804f00142038039004e005453684c3027e27ac25484db0f8e006c5e086b100821e54206840f177212d407b4041800a29b42618407004e27ac25484db0f8e005400d8bc10e6234ac05183cb0b260b6c35880390f8a42cc77d8bb305e20e7c153813f276a2f0c177825f02e100e6008802680571cc40014027800a2d1a00ac005177e29b42618b470022119c4f584a924021f143e387cb216642bc39890b50f263bec5d9828d241a2f0c1ad8bc1080e499c12b8d2b230e49b44a385ef176e02840748bb90b224e047318317176a1574068837a800b0014020805f0056009c253803905ba004400a805700c601d606780f880c70b6c35e935305de130425381b31792101c06b81bf0c3e39ec26d83cb0ede18cc6958317178a1f2c2e480c708ca038a02bc2db05de04fc26084a70d62117c207805125b23f9c63380331f4e1f1c2a0863f0afe0254398815d2396165c220401580220b7402b801513e2083415e4057a6a60bbc22f805680bf00ac01380390982129c16e8011080e136c3e287c7215e364453780cf135100ae013803914fe130c2538011080e136c3e281c521663bec5e940278072009c254805f00c6004403a840705de13049a98b2309b618d43e290b3271e042c0158bd101a62f2203ac01108be0bbc9a98bfd18ce042c31a802b17a21bdc03a4063898229f437b8277035e1854097859d14e636bc53b814f0f8a4db4537405f804e12a401c8a7f180e1bdc13b80d3035e1854097859d17e62fa45fd814f07fa117c5e981150119009e01c89fb1352009c008845f09460bbc9a9805797fa319c0858635005627b201cc05714ae00e44ea84c30d7a129c5ac8b4f0642101c0828b4d09b6135410581b501b100e64ea84c309c62d6495b8da30a820bbc16d84a7115e101c06b85b509b613bc2f38d2b230e07142cb803901da2d2401e825c80af295c02b8b570952130c04e8483090e101c26d8b5909921f1202bc9f913f6009c37b81af094627bc1fd901f0c6a01d2020c0050dea08ca013c9f901a627c200ac9fb26a627b2007c3b30d550016007800514f60a6416e802717de27dc5aa80110986129c00a816f09b62f641fb83fd064a2f92013c29905ba2d5400889f708be130c12880158f8a1f1c8598da11df608345e74005801e010402b80050022129c90087c705320b7400a81050022129c90087c521663bec4f68fa102ea2702002c011094e48043e290b31df61f1c000829905ba001485a926d1b4208345e44005894e48043e387a708ce130c16e86bd13e206a40138103055608340748bfd1566001202bc00f0082130c14c82dd094e015c20d89d5115e0b6c20384db0f8a1f1c85987311b4208345a482eb0552000c0ab4057969e101c28789d480830a6416e84a714ae004490087c7002a26a2001c06300060522007c057001e300c020846700222d5a020c057001e0a6416e840709ba1f148598b5700223bec5e8820d15ea01040ba80af17e1003e00780c500be27dc60284a90986101c80f84db0f8a2d548598011088a4e3a02fc46700be060c02d80b8818b1bcc05c805f17de117c0088b5480bf119c2368011169d009e01389f2801f017c0e880c517ee27dc602935309520bbc6338bcf001e))) (q (q (ReplayFast.packedGroup 6 0x278201cc021000600e402589e8807327944ef84a305de319c0c080d70c6a0e3c4f04021800600840348041098612a426c87c70f3e1f14859803900fe2dec45d8b7116e609dc0d782ef18ce3f9c9c79383021e073c2c88b6f0c7e190c2da8113080e02f401283b080ff0a848598efb174a4e1c37b81af016a0e9478740398006008402084c3095213643e2809d0dee06bc05a848509063c7c6db807f1725008626184a909b21f143d58003010e00e4010820d050e0bdc97b8b9d174a011602280128043023414c82f30026021402d802100462dea01cc003010e130c25484d90f8a024c0448c35011a1f2438787c70e6242cc172829905e6004c05a8021173a23ac5bd8b9305d60fec01c807f238609240ab80e901da044405e809f061e1e2404d8f1d03da15749108b8706ca09d4749409b849a3c2a049c20d050e0bdc01a92f715c5022626184a909b21f14044808d975e0a6404640898532130c25484d90f8a02245bd808d85e600840094089898612a426c87c90e1e1f1485982e505d64b840ab8bfd01760bcc0098367170e157428d85ef011207b407480c9028d02260a88c35075646bc0e240878096000a03ac2f3037501a615082e50d6a02cc1344021a15e42cc390802103b607740cd819900d20534065400f8c1a1864172815106ea166c01f84d3001d012e37980850025010617d86f1054218648b48089030a120c37692450d5d007616d8731216a4cdc0a4400d810a0102001c04b098628a400184d90f8a42cc00e800d00ea27a41778c67271e18d4085818713b204541d780d880eb130c26c87c52166058c06c8efb1efa2762006c04b098628a400184d90f8e1f1400e82a100ea003406c8087041a0b7417980cf25ee2ec2043c4c309b21f148598efb0f8e42d40978b7b16f2029c3598407079642f416d85190129003603a804b098628a400184d90f8a00741508677087e026c16e800d075e2ec2006c4c309b21f1c85a87310f8a42cc35890bd128e0b6c6958da10a3202940518209010e2dec5b882ef18ce3f9c9c1938f0be202fc0064087898613643e387c5027e0bac5fe92d902ba1cb4086803d059501d600192cf0039000e001812701ba031c06c8085059e1be487a85c5068e12cc2d791ac8007012c2618a290542000c4ef845f08d627844ed8087083e27a2001d2cf0006036422f8b9d17364d4c03a8b708007086c04d800316f22ec420382a90752407a001c4c305b6101c26d87c50f8e42cc39890b5230e42f421388cb173a4e3c0019382809728a40258093011a29a453089a708be298c203825702c6026c52f8a6b14b605dc1b7409b8cba0e3a043c60d0caa021c0d64093934e012c5148a6905b60b74530885d04ae101c26e87c70e6242d40678d2b230e026c3628a5b0146108428c85f10b2629040ba8a6b05da3f9c2db844125d1021e91c815e806b065c255401d9452012c26184d90f8e42d43e290b300260bcc16e829d003a279c4ef89e50bea1afc937859105562ff496c810b017646b40ef89d901c63bec87a85c501b20d1c1cb926b25ca05f4163814d04710076514804b098613643e390b50e621f1485790b305e60b74009829d0126036461a801d175a0b6c6d08d2b230e42f436282c70422028407485ef0b2246bc11f91ad006a05f401f401d9452012c26184d90f8e42d40098087003a079497080d50151021e0258a29098613643e290b3215e1f1c85a809301b230d400982f305ba0a7404382eb25b202ec2e2839724d64b94163811c8057130c26c87c7027e1ac416d821f02ba00aa049c4c300260b7414e8efb010e00740f2920d16ed021e26180cd01aa2de2025ca61134e29a40628a66808b083402580931b29004e0098041008a04149c6862518862f32022c013008a04940384079810e031a038c07101ba2e82038c4670509011e4ef846d13c9011602082e500261ad4022862303e5011610682870205010609381050082004c09682dd053201e407f920726fe17bc1648133026a04e406c84110316021c26580b500e2027c0168047090e0fd405d813b08de100c0228b76827704cc5be8b8513b62db48e582eb1d3904e623389e5175a2ddc09c90bc8267129c25489e6825b049c020801314ce0b7414c846708de03fc06c808714b9049e009804101ba0364092c0c7186a021a063c17b08da031a043c4cb010e09d4098809f17aa02d206ec45f08ce2e6204ccb7108da2dda03cc29905ba01e400940418082004c04c80dd15c103ee09080d881bb130c25384d90f8e041416e829926fe083416382f301ba0bac96c80bb267d037685a873113b234ac85e80dd039d0266529806300820a644d380990f8e019a04cc731216a34ac04d809901bb17bc0c6404180260a6416e93850082130c06e82f3002628a426c87c5216642bc5d68125058e08345bc80a905d62ec496c81b3017603ea092c0d91df648345d886b716f20a6416e820d020702cc9bf40dd8082004c06e829905ba4e1451482eb25b202ec12282f3058e4cfa080c03d03a503ee99d8c5281bb0bcc14c82dd098628a426c87c7216a1f1426180d5041a4bdc9bf801d0d6e02ca06acb7113b249b45bb4079841a4e12020c0130082036416e829905e60c14096813326fe0b1c1068211223601e40ff919f08b1010602084bf09b21f1c85a8a6914c2269c9368a668137) (ReplayFast.packedGroup 6 0x15c06781070039027e00782e1062212d42308395006e05bc3e4870f0f961c443c987c70e621f1485790b308ca00ac1a784a9000610040638efb019e48342ae8b6b16b22dec8f0844d01d6021c07780a10146027c06a859121f61b5c8d683170666010c1bb837b0262068c0d8843081ab0a3417985dd0b662b8c18284af25e608d41e640cfa1663bec01b84a9027a000c5b388dd175e2ddc16b91e1089a03ac35982ef03564e0c14682f101de028c0b885b50201031e52c8a6b14ce478431c855d018e110a044ca59011229a2015c003001e00dc25480d3054e0d3c004812101b211940b787c7005642d439887c5009643c425a839f0802033c35882db0bce1b0c07b85970bde104c20a818f012a014c1988b59026205b456140cfa1663bec254800316d2238c5bc8bb105ae478422682f125ee1acc0d580ef01d6028c10485b5007900ae85a8731096a296453480cf01ee07ec0158fb0819f29647e08a68803b12a40018b67003a2daa066cbad241a2ec202bc00300ae2daa063c2230d2100de0078003134e275c26180c70266279c01b89e500aa4afc4f0880b0f461364237818913b500de00780c7134e0a9c02589e9006e46ec06c4037801e0a9c063813313ce012c4f4800313ae0b644d3839f019a276c20481a9006e0aea066c00f054e012c4f4800313ae0b6435889a709861194065c0330b2e0252063c00f134e12d435a80d313ca101c230812113d2002c4f040b99cc64c04209862a810727dc06d89f280a3063c07b404b8dea09f201bc591010500ae6dd818e803b11bc177802a801f007453084c300062d842038037001e2e6c26d82d90bce1f143e3859313be2d845cd90b50f7e2e6416c86c30e622d3c35888cb029e052405280a301d6087401e92cf173900f6859813f05de4e0c080872c806f0b8400e840714c2130c0018b6113be12a416b84db169e1f143e387310292052c07580ef0146031c5cc8037173a1bcc1298ad8806f42bc859801d169e0bcc530813f11961acc1779383256e499401e85b516e2074c01b404787fa4b6a01cc9e107c22e2a01ac04b13d1007600e80390986128c028803509b21f1c39890b526ea37844df89e70172275433280d6806b130c2518035008d02e617084c3094613643e3873126ea27a437989d504a626fa028c039003a130c251800313ae2d9c236840702d600545b4862316d64b845ad866515a1007601c8051003a130c25180cb04b2279a00ec4c3027e128c00189d7116a2da416d86b117c602e4203801509b6179c3e385930e6242d400e8d2b0292067c05280a301da10847d380cd259e2daa066d383072602fc19b40b385ae02ca028c03900a21bdc17080cb13aa48944df40cb8946130c01a40518dee0b8444f80148073000c52c84a3134e101c9ba80390e62299c3e3805109b6298c260816314d5029e97980a70101031e37b82e1113d02ce25180f3016503164de8345137502d64de80b7136902ce261819309b102c63908faa81532b2c0588abc814f18d4960409d8bf20efa04dc1a30399026623287cb0f261f143d58a99253a0dda049c1f700a1023655a8055150d01b60368016811301545334087823603f2042ca111bc22822041c80100f600ca03fca8308ca2a2203ec4a9094a26c203dd0b3215e01e6219938e802f0a5408f82f7002e00b203ac15900e3088c346406ba5ea443a034c3d509b5017e5d88325170d015e25f8bb1000e2eba025c00316d612a420384db07aa2e4a020c0d3142100e69ba87310f8e11b423e828a805f17e4017403588564dd2017c27900f9004e17a8446801b1f1403340038436005400180410072269c006803501b212a4009829d0072000c5348a6705b6119c90082dd05e61f1c39890b51b42472c36186c5041a084452f85ef0b22296c93f92e102fa29ac07c8f2d037d003600181830026003401786f8808b31b42338c628073000c01c804182c244840be82a1020a187c065824305ba0bcc15e8211041e0082011c467004500e60208039098604cc0fa402f808a00bc2d740418f8a42cc009829d0072130c025804105ba0332025c04b0072004c001804105f61f1c85a87c521660a7416e802f01b23bec5bc89d9217a36844a385ef0422164493f8f2d02fa00fc0cd80f8805f1adc0828411099a01148878591005e0eea025c7c52166004c14e803909860b74006804b019a1be2025c0390f8e1cc400685af0f8a42cc00980030082011402d8efb16f227648e58b6e808b0a7408282dd03660114025927f047a40740be821102be13a2025c6270c26020a022c12b0c26032a020c6f9001900e600180d3006b000c312810500260a741218d9924fe032c15f8211041e05f4010c16d0405006654e8acd1b222afa007c4a709462e6a001c021001e29ac00180410095003e0108a6100ae000c00c82a10c3201a452d82ed0072117c2358a63001e297c1fd8035164500e60348a5b05da18641508c67006b18d437b86a8803313040108a6100ae299c02f801925c21f1452d87ab050e00d40228a62806b0bdc01a8a408043000c03a80030096008402380710042031c00182e50d6a30d401c820d050e2854059807b0246075c01640398952008404c8c35018e0a6403c8013099603c4035810b080e0aa2010c4c3000600844ef82510f8a42bc01c804100d227a44ec8d91075e)) (q (ReplayFast.packedGroup 6 0x29fa01dc02b001600ec00a8a7d012629d201dc00b004a002486185ef002a29d404489a88063071c4de4025801600540128a7307c226a2012c00514fd002e0158031004a00ec1cf8049080e002c9a982ef0d660054261813f09b62c8c277876f0f8a1f1c05f80bd0b6a42cc9c784490f321d6c1c981d300f227e44fb89ed05b20a9c1788170807700ec0188025080e002c17786b3002a0e7c261813f00124eec2d389f7035212a45ec84db164613bc3b784650f8a1f1c05f80bd0b6a2ff403c844907261e6201dc031080e0bbc3598015004a0e7c261813f0076070426d8b2309de1dbc3e287c7017e02f42da90b3271e11243cc8393008601e639882d723c205741a94043802a27e404989f08077072400484070986136c3e387a70f8a01ec86185ef001610fc00d8079010500c6002803100222d62018c005004a00c45f9803b180e001400a8407000e301425384c309b61f148598efb17a60a3c16c87c7216a1b0c2f985ef0e62179c2c985970d6212d4487839f027e27ec695918701ee028c074840d032a398c3cc831717ba00f604c8341088100ee002803b095227ea01dc025000a00c45f98005080e130c26d87c521663bec5e987c90e1e1f1c398800501a6301423382e1002a00242d390c313f606a42f7844d17ba02842ae8af70d1a18d40f781d902ca010a018c005002a101c26184a309b61f1c398937513f500962618013002a101c01286b10d7a129c16c80d909b61f143e390b50d861b142fd803100f60be404a4031802a001417c8be8804b101c00a80130986025c0128be117ce002c5f280d317be27bc22f8030804b005400983e113e60edc3e290b3271e101c17784a509de1dbc59185410c7e112405e80bf002a0f844fc84a505de060400a83e1004a034c4fb4025827e129426183b70f8a01ec3598fa7072242cc9c7810f0f8e1e9c00a83e113e220b4012842d007603d410e82250079025e00a84c3000a2fa46d787c70e62071c4fd407588be02ca013c7310339004e0008008800f129c0034005800a002400082df259e43d42e2801300ba007c013823680d312fc0fa4061959243744dc403983aa0b7c87c91ab0a71004e0ea82df05ea1adc267835521ea1714061805d0602025c16a820713c616941914005802a002400980050de60bd415789c08027001400981190011004e009802b80220022009c013000a118425b84bf0952101c034809a80270014379824f005500160048005002a000406c80550126004c4fb803913e1004e16f80130002036425f84a7001e0054049805505b20b7c17a8a7b17ca2fbc25a840709b6179c3e287c70b2242cc3988efb1a562f3c05092d3051a021c199833103de0b1c0ec80610252240a002c0090002036425f8015000a27e453e84070952027c26d8bf10f8a1f1c3e587c921661cc43c9870f1df6071c22691e117a22f9c9da8c0300ae119c5ed855d019203446238379089601d2018c03126e9027e25f836881372f940848bde8113117c0b3407997de0054207836280e306a450c406b9b5e2a1202fcc1118160fec02d4007897e001a02dc4c10952045a025c4c1095202c201dc45f03a1009e0c88026806f0504070403581ca069a002c21b0009009e163844e801f0ff496d91ca801300dc00480030096130c0078daf0f8e1cc402d91cb0075003e0078009006e012c2618027000627745c88b5f11860b6c20385e70d62136c2c987c50f8e1cc485a844d23c242f486780a5014603a407585ef043a137c21c803d054e36ec01a86f50501016e4f381c716d1012e4d38a6904ae297a01dc2f913ad00e6153804a806f101c00784b708c2002401d84c3006a034c013800309b61f14263803700722d8a01bc0270986136c3e38731006a000c01b800b13ca071c5b3403b800629644d38a5f07c229aa01bcb9300162e3a013c4a9094a2772004c00f0056002401380d8801300ec261802b001200dc254800f0006016c02f84c5081202841928b690856113202fcb5d170a01545c192cf1695016e01d84c30056002401b84a9001e000c02d84c508120284192805f16d21134397873100f61fe202dc4c309522e1c5c292af03ea000c5ae82d7098612a41cf87c500f6032a02bc32923c2113407480a10172398c296806a80a30c9419483f709b61f1c39890b500a100ee0158009006e003c53481bd14b900ae00480370952003c25a86b505c20c4409084610056016c5318b81174a1b4c884840706521024177860f00764e24277402b801e12d423086b5024243c400480370952000c0fa87c50f8e42bc398802b00ae48345b5801d170d015e0078037096a118406984a90d6a048487881f50f8a42bc3e3800300121cc401590b3175e01e4067402b94b2297400ec0af08990026007834f0012007407d801d00560d3c00480370952003c25a82e1062204842308ba100b6298c5d2846f0da6442420182ef203e183c2cd8b5107d6026c01f401d806e05bc3e290b3000600ac04f80891df60e543e4870f0f8e42d439884650952003c25a8401003a133c063855d00e20b6c2f38d2b0f7e1644050801500ae2d6a038cb6923c22d5c87a863500e21a42063c4cf1df60e5425a8bad16ee0b6c2f38d2b16aa164405080578b8a0f6c79684bd066205ca00ec401000600ac04f8089006e05bc3e387310f8a42bc23284a9019a) (q (ReplayFast.packedGroup 6 0x86015846508be12fc0028a2b147e0b642038ce10b2201c200ac00d005612fc00c8c29002a008420384db0f8a01ec17c89b0804300ac00a8a23076e1f1403d89ba802b00140218a3e801f00640068007001200ac16f84bf08ce11940f08021001e008c00a842918aa015c397807b15910056003800905be0084007802b08ce12fc000802d11fe0052016c3e10089008e006802b08be119c0048007003231fc47f808c801f00ac23381e108ca12fc0048001000e00146358c57001e325419290dd07ee436a010c02b08ce078425f8009000e001451e81f505be1f143e3807b00c1003e002800f19290066170800705e60554010800d0056119c25f80070012000417080050032008c254802d0b4e43e4050844d0e5e42bc03d80a8805b00340158467004200241708007097e006401181d505e600b2011c02b141e4d4c4dc4021801a00ac23384bf000e00240ea800105c20bcc14680370e020064011802d218600c4513860f0c42065c0db8020805b101c02d83e11555008e003870103aa26e420388771ad2289c0bf4019800e001451e84a905ae101c26d87c70e62113468680a108fe31ba009c467005500360118013000e0014004802b000207540068d710f8a42bc01682f3002e1c8400c402d801a00ac6b887c5215e42cc0048001000a005c6248efb0031003601584bf000e00240ea802d05e6003425384d90f8a42bc39080b6801b002400382f3001900b601584bf000a284c51f84a709b21f14859803a802f001c00882df04de35c2009c00705ee008c009800900560a340ea82df097e005c25482d71ae21f143e390b30e62437422680a1235614c4060802500960f84556803d0071009600390f905be075429882f703d246ac0f1807301760cf40028acd071a054c01c80df0216056a00bc007001200ac25f82df03aa0a3404382f7004a003425382d90066015426c85910f8a43e40f590af0fee013c4dc808f0b661b645f18635136202ac00b400d800e07544dd8721001900960038009051a0cf401584bf03aa021c17b8005147e129c16c805509b228f43e390b500861b1436185910bde43e402980ab002e00b434d81a12236072a011c023004a001c17980090056075401f84a91ae2012c3e287c7215e1cc46c8844d014243e42d38088807f0024000800703aa0bcc006802f800e00148578064804b001c004802b05ce075401284a9005d00f60d18536804b001c00481d505ce000400980870046034c146833d004a430c2d38a270f3a09540264025801200ac003840709ba1f143fb89b900fa01e403b40238026009401e84a9000e0014004802b1ae21f1c398844d0142034c87c85a7038e31bc61b8023155d00f600380250952002401582e703aa00be6b887c70e62113405090f9235614c42ce80c1007e068c2e1805c804b004c002802b004a1f1401790b3142600ee77d89bc804b00ac25f8009000a13641ab80250b4e01c2017c00705ee00ac25f800905ce000400286b501a60a3420389bd09ba1f14859803b01020c9c2f4802785ee020493b879c8027001c0028013145200bc01384c109b21f143e390af0e6200f416b802b089a4dd405081e7001200cc2c890f8807b004c5148027098213643e390b50f8a42bc01780851b2200aa017c0131452009c26084d90f8e1cc40179375000e00240ea8a29098213643e382f705be012c86e8ab6805f009c0098a29098213643e28007005e0a343fb89b2805f001c002828d0fee0312013c013005e001c002800900560b7c0138d7104de320a017c005145628fc049802a8027004c017803d0056001c03384a91ae21f1c398844d0142018c004406780ce1f14003800903aa10fc00290af05e6019639080b4805f004c01e802b001612fc03a84d90f8a1f1c3e490b30e621c3c77d80050012006c285802f157100f6009802b000e10fc018c2e1000a00240ea801b2186169c96f88d9074648ec032862e8027001c0188a1b0026036425f84d90f8e1cc401e800903aa1f148578d91216a0014179808305be021439090dd0031020e00980d90e6200f485a800700120a3416f87f706be43741f0802718b500f6002850d012600f2018c02b0062020c003800903aa286c26084d90f8a0bcc39090af1b22004c00280b501130f8454a4083943600c426084d90f8a42bc0038009051a1c043fb808313660f845524083800e009c4dc83b500f316cc3ce89a480eb00145098027187500c650d802b097e13643e38731000a01d40188aae80eb001c1798a1b005612fc26c87c90e1e1f1c3d387310f8a42cc0028efb00ea28ac5128a13051a1c04285809d00f2286203ac02b000a01d40e38c5c80f300ac25f8007000a28ac2fc803b0116029a031c5a721f10126002840703863042021c0050d7a004c06c84bf05f22892007c0050d7a004c06c84bf094e31bc0078a3c807b001435e801301b212fc2538c5d001e28aa01dc00513a5009e0139374804b001425484a5144900562538aab001e26e2005c0050952128c51540078056010c35984bf007600941cf84070016012403184db002a29f443189a90f8e001c1e5813d0e6242d453d85970b26478422690bd054e03a405185ef0be610e43e98e63062e1034538803d0f29012600485a721864eec2f789a914f612a4900863908ce1f2438781a9088629c2021c0050016) (ReplayFast.packedGroup 5 0xb200040018145000d0006007800b001a001c004802b00020b7c25f80050022005c86e88ff00fe1f1c010806a802300340048007000a003c25382ad1355001601584bf000e002416f800f094e00340028429140d003e00784a9001a001c00480110026101c6b48a8e8027002c00784a90022001c00482df03aa00ac179800d01a6004c2d390d30142005423382ad15190056254800d000e35c402587c7151a1cc40148180802700340158009000e004400784a903aa0bcc203806900b60062008c02b097e001c00481d50002003c254800b001a0014617840701a6136c3e290b315223bec608828d0022430c513860f004d004600680050012002c6178a91001e007c01584bf09520034002840709b61f1c3988c1b1a1a0aac3e290b3000e002416f81d505e63bec277805f017603040268a3702d2039a007c00b001a28140698a030026003400580d31406101c26e87c5215e00340028a07005648344d5400b801a001c00584c10036129c008801d002a101c0078b60803b004400d80170011006e005800d000e0044254801b002a101c5b08d69150d006e00884a90016130426c87c5215e00340038009005600040ea8d9105e6012c00d8a8f00622a0200dc02b001a00663e290af1b221f1c3988a8f150a2a04686870105564a54546401588be00aa008c00b001a27f4003800d0946101c0048d691355002e0068005183a281c0058c2f16d6004422f80168017002c0068005183a001c004802b0002117c2078015003600c46168c11048e2a4200ac005001a281c015845f1ae21f1485984bf000e00240ea82e700020bcc00f8a9100921c04048828d004e2c02007c13709b5003600c800d000e002401584bf002a12a4007802305be10a42548465097e0004012802d1546101c26d87c70e620072016c2b1000d009600382ad1de1008e0078015095200ac25f80090032001c01184a90012001c1f082ad1559003e00a84a9005612fc00480070046003a010c4b5095200ac25f8050801f008400a82d709520034015846508be12fc003800903aa003c00c800519063164194840709b61f143e390b30e6211348f080a101d24c04999849905e60a9c16f82d3004a00d2010c01505ae12a401584bf00120064003802100470b7c2144021800a31c4023838c802b00340158465001200040078019000e00540108023005a129c16c82f3005e0ab44d7402f894e001c00481d5081206a426282bb0b4a167c05680ab100201b4017402d801200ac0038a1705e626ec85893530082068c0bc806e80470084015845f0012001c51482ad1365)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33839 : (runProg 6 (evenMask 217) (s33839,get4 s33839 0) p33839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h56 h64 h76 h80 h96 h99 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R Z7615 u108 108),(R u1 Z3 1)⟩,⟨(R Z1197 u88 88),(R (R Z5122 u78 78) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2047 56),(R (R Z5580 u23 23) u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2968,Z6550,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z175 76),(R Z4247 u79 79),(R (R Z7802 u64 64) u108 108),(R u76 Z175 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R Z5235 u79 79),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2312 45),Z5851,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3061,Z6692,Z3061,Z3061⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4402 u23 23) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z5351 u20 20),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u113 Z2514 113),Z6090,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3323,Z6957,Z3323,Z3323⟩⟩,⟨⟨Z926,Z4683,Z926,Z926⟩,⟨Z1860,(R Z5467 u22 22),Z1860,Z1860⟩,⟨(R u49 Z2688 49),Z6282,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3637,Z7318,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4123 u78 78) u79 79),Z7708,(R u65 Z26 65)⟩,⟨Z1322,(R Z5162 u78 78),Z1322,Z1322⟩,⟨Z2146,Z5640,Z2146,Z2146⟩,⟨Z2989,(R Z6580 u99 99),Z2989,Z2989⟩⟩,⟨⟨Z247,(R (R Z4296 u20 20) u112 112),Z7844,Z247⟩,⟨(R u76 Z1455 76),(R (R Z5272 u79 79) u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2329,Z5966,Z2329,Z2329⟩,⟨Z3089,Z6754,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z547 76),Z4463,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1734,(R Z5384 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2531 49),(R Z6134 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3395,Z7023,Z3395,Z3395⟩⟩,⟨⟨Z979,Z4731,Z979,Z979⟩,⟨Z1930,(R Z5496 u22 22),Z1930,Z1930⟩,⟨Z2777,Z6382,Z2777,Z2777⟩,⟨Z3675,(R Z7492 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4163 u78 78),Z7742,(R u1 Z44 1)⟩,⟨Z1358,(R (R (R Z5193 u20 20) u22 22) u79 79),Z1358,Z1358⟩,⟨Z2197,Z5696,Z2197,Z2197⟩,⟨Z3012,Z6614,Z3012,Z3012⟩⟩,⟨⟨(R u103 Z342 103),(R Z4332 u22 22),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1490 93),(R Z5302 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R Z6004 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3180 u64 64),(R Z6841 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4556,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1773,(R Z5415 u20 20),Z1773,Z1773⟩,⟨(R u49 Z2586 49),Z6192,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3465,(R Z7100 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z1031,(R (R (R Z5074 u20 20) u23 23) u78 78),Z1031,Z1031⟩,⟨Z1961,(R Z5519 u23 23),Z1961,Z1961⟩,⟨Z2831,Z6430,Z2831,Z2831⟩,⟨Z3741,(R Z7531 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4196 u22 22) u79 79),(R Z7770 u99 99),(R u1 Z92 1)⟩,⟨Z1400,(R (R Z5215 u22 22) u79 79),Z1400,Z1400⟩,⟨Z2244,Z5804,Z2244,Z2244⟩,⟨Z3038,(R (R Z6652 u64 64) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z440 65),(R Z4360 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5325 u20 20) u22 22),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2490 49),Z6038,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3242,(R Z6867 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4611,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,(R Z5436 u22 22),Z1827,Z1827⟩,⟨Z2662,(R Z6232 u64 64),Z2662,Z2662⟩,⟨Z3569,Z7207,Z3569,Z3569⟩⟩,⟨⟨Z1127,(R (R Z5096 u22 22) u78 78),Z1127,Z1127⟩,⟨(R u103 Z2011 103),(R Z5553 u23 23),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2921 113),Z6514,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3799,(R Z7549 u108 108),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R Z7626 u64 64),(R u1 Z9 1)⟩,⟨Z1254,(R Z5131 u78 78),Z1254,Z1254⟩,⟨(R u103 Z2057 103),Z5588,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2973,Z6560,Z2973,Z2973⟩⟩,⟨⟨Z183,(R (R Z4254 u20 20) u22 22),Z7809,Z183⟩,⟨Z1443,(R Z5241 u79 79),Z1443,Z1443⟩,⟨(R u109 Z2316 109),(R Z5856 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3068,Z6702,Z3068,Z3068⟩⟩,⟨⟨(R Z510 u78 78),(R Z4414 u23 23),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5358 u20 20) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6098 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,Z6984,Z3327,Z3327⟩⟩,⟨⟨Z933,Z4691,Z933,Z933⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5474 u22 22),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2714 113),(R Z6292 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3644,Z7354,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4130 u22 22) u78 78),Z7725,(R u65 Z30 65)⟩,⟨Z1328,(R Z5176 u78 78),Z1328,Z1328⟩,⟨Z2156,(R Z5645 u112 112),Z2156,Z2156⟩,⟨Z2993,(R Z6588 u99 99),Z2993,Z2993⟩⟩,⟨⟨Z265,(R Z4308 u20 20),Z265,Z265⟩,⟨(R u76 Z1459 76),(R (R Z5280 u79 79) u112 112),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2333 45),Z5980,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3101 u108 108),(R Z6778 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u76 Z593 76),Z4474,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1749,(R Z5389 u20 20),Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R Z6144 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3422,Z7045,Z3422,Z3422⟩⟩,⟨⟨Z984,(R (R (R Z5059 u23 23) u78 78) u79 79),Z984,Z984⟩,⟨Z1940,(R (R Z5501 u22 22) u112 112),Z1940,Z1940⟩,⟨(R Z2781 u120 120),(R Z6400 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3715,(R Z7500 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4170 u78 78) u112 112),Z7746,(R u65 Z64 65)⟩,⟨Z1368,(R (R Z5199 u20 20) u79 79),Z1368,Z1368⟩,⟨Z2205,Z5707,Z2205,Z2205⟩,⟨Z3021,Z6622,Z3021,Z3021⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4336 u22 22),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1494 93),(R Z5310 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6012,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3195,(R Z6848 u99 99),Z3195,Z3195⟩⟩,⟨⟨(R Z694 u16 16),Z4568,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1788 u39 39),(R (R Z5419 u22 22) u23 23),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6200 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3493,Z7129,Z3493,Z3493⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5081 u20 20) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1965,(R Z5525 u23 23),Z1965,Z1965⟩,⟨(R u56 Z2841 56),Z6442,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3760,(R Z7537 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4216 u79 79),(R (R Z7775 u64 64) u99 99),(R u1 Z102 1)⟩,⟨Z1406,(R (R Z5220 u22 22) u79 79),Z1406,Z1406⟩,⟨Z2250,(R Z5809 u112 112),Z2250,Z2250⟩,⟨Z3045,Z6660,Z3045,Z3045⟩⟩,⟨⟨Z459,(R Z4364 u22 22),Z459,Z459⟩,⟨Z1553,(R (R Z5330 u20 20) u23 23),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6058,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3259,(R Z6880 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z883,Z4619,Z883,Z883⟩,⟨Z1831,(R Z5441 u22 22),Z1831,Z1831⟩,⟨Z2669,Z6250,Z2669,Z2669⟩,⟨Z3578,(R Z7248 u99 99),Z3578,Z3578⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5101 u22 22) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2023 103),(R Z5558 u23 23),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2934 113),Z6524,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3843,(R Z7560 u64 64),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z7690 u108 108),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),(R Z5136 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z5597,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,(R Z6566 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z195 1),(R Z4274 u20 20),(R Z7818 u108 108),(R u1 Z195 1)⟩,⟨(R u76 Z1447 76),(R Z5246 u79 79),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2320 109),(R Z5867 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3077 u64 64),Z6713,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z529,(R Z4419 u23 23),Z529,Z529⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5373 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6113,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,(R Z6994 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4702 u112 112),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u45 Z1879 45),(R Z5479 u22 22),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,Z6362,Z2734,Z2734⟩,⟨Z3654,(R (R Z7369 u64 64) u99 99),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4135 u23 23) u78 78),(R Z7733 u99 99),(R u1 Z36 1)⟩,⟨Z1342,(R Z5181 u78 78),Z1342,Z1342⟩,⟨Z2182,Z5669,Z2182,Z2182⟩,⟨Z2997,(R (R Z6599 u64 64) u99 99),Z2997,Z2997⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4314 u22 22) u23 23),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1476 29),(R Z5292 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),Z5992,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6817 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z599 76),Z4488,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1755,(R Z5402 u20 20),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6156,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,Z7085,Z3452,Z3452⟩⟩,⟨⟨Z1017,(R (R Z5064 u78 78) u79 79),Z1017,Z1017⟩,⟨Z1947,(R Z5508 u22 22),Z1947,Z1947⟩,⟨(R Z2786 u120 120),Z6412,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3725,(R Z7515 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4180 u78 78),(R Z7750 u108 108),(R u65 Z68 65)⟩,⟨Z1380,(R (R Z5205 u20 20) u79 79),Z1380,Z1380⟩,⟨Z2212,(R Z5781 u112 112),Z2212,Z2212⟩,⟨Z3029,(R Z6634 u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4345 u22 22),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1498 93),(R (R Z5314 u20 20) u22 22),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2440,Z6020,Z2440,Z2440⟩,⟨Z3206,(R Z6853 u99 99),Z3206,Z3206⟩⟩,⟨⟨(R Z745 u16 16),Z4583,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1819,(R (R Z5425 u22 22) u23 23),Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6210,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,(R Z7151 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1042,(R (R Z5086 u20 20) u78 78),Z1042,Z1042⟩,⟨Z1969,(R Z5530 u23 23),Z1969,Z1969⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6496,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3765,Z7541,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4228 u79 79),(R (R Z7779 u99 99) u108 108),(R u65 Z116 65)⟩,⟨Z1410,(R (R Z5225 u23 23) u79 79),Z1410,Z1410⟩,⟨(R Z2264 u12 12),Z5816,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3049,(R Z6672 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z477,(R Z4372 u23 23),Z477,Z477⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R (R Z5335 u20 20) u23 23) u112 112),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2506 113),(R Z6066 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3291,(R Z6894 u108 108),Z3291,Z3291⟩⟩,⟨⟨(R Z907 u20 20),(R Z4656 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1835,(R Z5447 u22 22),Z1835,Z1835⟩,⟨(R Z2676 u120 120),(R Z6258 u99 99),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3589,(R Z7291 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z1146,(R (R Z5108 u23 23) u78 78),Z1146,Z1146⟩,⟨(R u103 Z2027 103),(R Z5570 u23 23),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2952,(R Z6534 u99 99),Z2952,Z2952⟩,⟨Z3854,Z7589,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R (R Z7704 u64 64) u99 99),(R u65 Z22 65)⟩,⟨Z1304,(R Z5156 u78 78),Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R Z5620 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2985,(R Z6572 u99 99),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z227 65),(R Z4285 u20 20),(R (R Z7826 u64 64) u108 108),(R u65 Z227 65)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R Z5253 u79 79) u112 112),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u109 Z2324 109),Z5956,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3082,(R Z6730 u64 64),Z3082,Z3082⟩⟩,⟨⟨(R Z536 u12 12),Z4436,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1723,(R Z5379 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6120,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z7016 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z968,Z4723,Z968,Z968⟩,⟨(R u109 Z1906 109),(R Z5491 u22 22),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2748 56),(R Z6374 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3668,(R (R Z7382 u64 64) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4144 u78 78),(R Z7738 u99 99),(R u1 Z40 1)⟩,⟨Z1354,(R (R Z5186 u78 78) u112 112),Z1354,Z1354⟩,⟨(R Z2186 u108 108),Z5691,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,Z6606,Z3005,Z3005⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4320 u22 22),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5297 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z6000,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6832 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4507,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1760,(R Z5407 u20 20),Z1760,Z1760⟩,⟨Z2575,Z6178,Z2575,Z2575⟩,⟨Z3458,Z7089,Z3458,Z3458⟩⟩,⟨⟨Z1024,(R (R Z5070 u78 78) u79 79),Z1024,Z1024⟩,⟨Z1954,(R Z5514 u23 23),Z1954,Z1954⟩,⟨(R u103 Z2827 103),Z6420,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3732,(R Z7522 u99 99),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z87,(R Z4188 u78 78),Z7761,Z87⟩,⟨Z1386,(R (R Z5209 u22 22) u79 79),Z1386,Z1386⟩,⟨(R (R Z2239 u99 99) u108 108),Z5788,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3033,(R Z6644 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4351 u22 22) u112 112),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5320 u20 20) u22 22),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6028 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z6862 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4596,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,(R (R Z5430 u22 22) u23 23),Z1823,Z1823⟩,⟨(R Z2626 u99 99),Z6220,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3524,Z7165,Z3524,Z3524⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5090 u22 22) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,(R Z5548 u23 23),Z1974,Z1974⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6504,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3774,(R Z7545 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4235 u79 79) u112 112),(R (R Z7795 u64 64) u99 99),(R u65 Z128 65)⟩,⟨Z1417,(R (R (R Z5230 u23 23) u79 79) u112 112),Z1417,Z1417⟩,⟨(R u45 Z2298 45),(R Z5844 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3054,Z6680,Z3054,Z3054⟩⟩,⟨⟨(R Z483 u12 12),(R Z4396 u23 23),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1592 93),(R Z5342 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),Z6078,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z6931 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z922,Z4668,Z922,Z922⟩,⟨Z1843,(R Z5452 u22 22),Z1843,Z1843⟩,⟨(R Z2680 u120 120),(R Z6268 u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3613,Z7312,Z3613,Z3613⟩⟩,⟨⟨Z1190,(R (R Z5113 u23 23) u78 78),Z1190,Z1190⟩,⟨(R u56 Z2042 56),(R Z5575 u23 23),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2962,(R Z6542 u108 108),Z2962,Z2962⟩,⟨Z3860,(R (R Z7604 u64 64) u99 99),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R Z7616 u108 108),(R u1 Z5 1)⟩,⟨(R Z1198 u88 88),(R Z5124 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2048 8),(R Z5584 u23 23),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2969,Z6552,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z176 76),(R Z4248 u79 79),Z7803,(R u76 Z176 76)⟩,⟨(R u96 Z1440 96),(R Z5237 u79 79),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2313 109),Z5852,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3062,Z6694,Z3062,Z3062⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4403 u23 23) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z5353 u20 20),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u113 Z2515 113),Z6092,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3324,(R Z6958 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z927,Z4684,Z927,Z927⟩,⟨Z1863,(R Z5470 u22 22),Z1863,Z1863⟩,⟨(R u49 Z2693 49),Z6284,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3639,(R Z7319 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4124 u78 78) u79 79),(R Z7711 u64 64),(R u65 Z27 65)⟩,⟨Z1323,(R Z5163 u78 78),Z1323,Z1323⟩,⟨Z2150,Z5641,Z2150,Z2150⟩,⟨Z2990,(R Z6582 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u8 Z249 8),(R Z4302 u20 20),Z7846,(R u8 Z249 8)⟩,⟨(R u96 (R u76 Z1456 76) 96),(R Z5275 u79 79),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u45 Z2330 45),Z5974,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3091,(R Z6757 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z548 76),Z4464,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1735,(R (R Z5385 u20 20) u112 112),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z6136 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,Z7029,Z3413,Z3413⟩⟩,⟨⟨Z980,Z4732,Z980,Z980⟩,⟨Z1934,(R Z5497 u22 22),Z1934,Z1934⟩,⟨Z2778,Z6386,Z2778,Z2778⟩,⟨Z3677,Z7493,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4164 u78 78),Z7743,(R u1 Z45 1)⟩,⟨Z1359,(R (R (R Z5194 u20 20) u23 23) u79 79),Z1359,Z1359⟩,⟨Z2198,(R Z5699 u112 112),Z2198,Z2198⟩,⟨Z3016,Z6616,Z3016,Z3016⟩⟩,⟨⟨(R u103 Z345 103),(R Z4333 u22 22),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1491 93),(R (R Z5304 u79 79) u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6006,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3181 u64 64),Z6842,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4564,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1774,(R Z5416 u20 20),Z1774,Z1774⟩,⟨(R u49 Z2587 49),Z6194,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3467,Z7120,Z3467,Z3467⟩⟩,⟨⟨Z1035,(R (R Z5076 u20 20) u78 78),Z1035,Z1035⟩,⟨Z1962,(R Z5520 u23 23),Z1962,Z1962⟩,⟨(R u103 Z2832 103),Z6432,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3756,(R (R Z7532 u99 99) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4197 u23 23) u79 79),(R Z7771 u99 99),(R u1 Z99 1)⟩,⟨Z1401,(R (R Z5216 u22 22) u79 79),Z1401,Z1401⟩,⟨Z2245,Z5805,Z2245,Z2245⟩,⟨Z3042,Z6654,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z446 65),(R Z4361 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R (R Z5326 u20 20) u22 22),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6046,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3243,(R (R Z6868 u64 64) u108 108),Z3243,Z3243⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4612,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R Z5437 u22 22),Z1828,Z1828⟩,⟨Z2663,Z6240,Z2663,Z2663⟩,⟨Z3572,(R Z7208 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z1128,(R (R (R Z5097 u22 22) u78 78) u112 112),Z1128,Z1128⟩,⟨(R u103 Z2012 103),(R (R Z5554 u23 23) u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2927 113),Z6516,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3823,(R Z7550 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R Z7631 u64 64),(R u1 Z11 1)⟩,⟨(R u29 Z1255 29),(R Z5132 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z5589,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z2975,Z6562,Z2975,Z2975⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4256 u20 20) u22 22),Z7810,(R u76 Z187 76)⟩,⟨(R u96 Z1444 96),(R (R Z5242 u79 79) u112 112),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2317 109),Z5861,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3072,Z6704,Z3072,Z3072⟩⟩,⟨⟨Z512,(R Z4415 u23 23),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5360 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6100 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z6985 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z934,Z4692,Z934,Z934⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5475 u22 22),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3647,(R Z7355 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4132 u22 22) u78 78),(R Z7726 u64 64),(R u65 Z32 65)⟩,⟨Z1329,(R Z5177 u78 78),Z1329,Z1329⟩,⟨Z2157,(R Z5646 u112 112),Z2157,Z2157⟩,⟨Z2994,(R Z6590 u99 99),Z2994,Z2994⟩⟩,⟨⟨Z283,(R Z4310 u20 20),Z283,Z283⟩,⟨(R u29 Z1468 29),(R Z5282 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z5986,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3102 u108 108),Z6798,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u76 Z594 76),Z4476,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1750,(R Z5397 u20 20),Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z6146,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3427,Z7054,Z3427,Z3427⟩⟩,⟨⟨Z985,(R (R Z5060 u78 78) u79 79),Z985,Z985⟩,⟨Z1943,(R (R Z5502 u22 22) u112 112),Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6406,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3716,Z7512,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4171 u78 78) u112 112),(R Z7747 u64 64),(R u65 Z65 65)⟩,⟨Z1369,(R (R Z5201 u20 20) u79 79),Z1369,Z1369⟩,⟨Z2209,Z5755,Z2209,Z2209⟩,⟨Z3023,Z6624,Z3023,Z3023⟩⟩,⟨⟨(R u8 Z357 8),(R Z4341 u22 22),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1495 93),(R Z5311 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6014,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3198,(R (R Z6849 u99 99) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z695 u16 16),(R Z4572 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1789,(R (R Z5421 u22 22) u23 23),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6204,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,(R Z7130 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1039,(R (R Z5082 u20 20) u78 78),Z1039,Z1039⟩,⟨Z1966,(R Z5526 u23 23),Z1966,Z1966⟩,⟨(R u56 Z2843 56),Z6444,(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3761,(R (R Z7538 u64 64) u99 99),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4219 u79 79),(R (R Z7776 u99 99) u108 108),(R u1 Z103 1)⟩,⟨Z1407,(R (R Z5221 u22 22) u79 79),Z1407,Z1407⟩,⟨Z2253,(R Z5810 u112 112),Z2253,Z2253⟩,⟨Z3046,Z6664,Z3046,Z3046⟩⟩,⟨⟨Z465,(R Z4365 u22 22),Z465,Z465⟩,⟨(R u29 Z1565 29),(R (R Z5331 u20 20) u23 23),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z6060,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3260,(R Z6882 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z4620,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1832,(R Z5442 u22 22),Z1832,Z1832⟩,⟨Z2670,Z6252,Z2670,Z2670⟩,⟨Z3581,Z7249,Z3581,Z3581⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5102 u23 23) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5566 u23 23),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2939 113),Z6526,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3847,(R Z7581 u108 108),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R Z7696 u64 64),(R u65 Z19 65)⟩,⟨(R u93 Z1292 93),(R Z5137 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z5611,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,(R Z6567 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z201 1),(R Z4276 u20 20),(R Z7819 u108 108),(R u1 Z201 1)⟩,⟨Z1448,(R Z5248 u79 79),Z1448,Z1448⟩,⟨(R u109 Z2321 109),(R Z5868 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3078 u64 64),(R Z6722 u99 99),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z530,(R Z4420 u23 23),Z530,Z530⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5375 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6114,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,(R (R Z7008 u64 64) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z4704 u112 112),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1894 u39 39),(R Z5480 u22 22),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2736 56),Z6364,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3656,(R Z7370 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4136 u23 23) u78 78),(R (R Z7734 u99 99) u108 108),(R u1 Z37 1)⟩,⟨Z1347,(R Z5182 u78 78),Z1347,Z1347⟩,⟨(R Z2183 u108 108),Z5674,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2998,(R (R Z6600 u64 64) u99 99),Z2998,Z2998⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4316 u22 22) u23 23),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1483 29),(R (R Z5293 u79 79) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),(R Z5994 u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6829,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4492,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1756,(R (R Z5403 u20 20) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6168 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,(R Z7086 u99 99),Z3454,Z3454⟩⟩,⟨⟨Z1018,(R (R Z5066 u78 78) u79 79),Z1018,Z1018⟩,⟨Z1948,(R Z5509 u23 23),Z1948,Z1948⟩,⟨Z2787,(R Z6414 u99 99),Z2787,Z2787⟩,⟨Z3726,Z7516,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4183 u78 78),(R Z7751 u108 108),(R u65 Z69 65)⟩,⟨Z1381,(R (R Z5206 u20 20) u79 79),Z1381,Z1381⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5782 u112 112),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3030,(R Z6636 u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u8 Z366 8),(R Z4346 u22 22),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1499 93),(R (R Z5315 u20 20) u22 22),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2446,Z6022,Z2446,Z2446⟩,⟨Z3207,(R (R Z6855 u64 64) u99 99),Z3207,Z3207⟩⟩,⟨⟨(R Z746 u16 16),Z4584,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1820,(R (R (R Z5426 u22 22) u23 23) u112 112),Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6212,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3503,(R Z7152 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5087 u20 20) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1971,(R Z5531 u23 23),Z1971,Z1971⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6498 u99 99),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3767,Z7542,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4231 u79 79),(R (R Z7780 u99 99) u108 108),(R u65 Z117 65)⟩,⟨Z1411,(R (R Z5226 u23 23) u79 79),Z1411,Z1411⟩,⟨(R Z2266 u12 12),Z5840,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3050,Z6674,Z3050,Z3050⟩⟩,⟨⟨Z478,(R Z4376 u23 23),Z478,Z478⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5337 u20 20) u23 23),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2507 113),(R Z6068 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u96 Z3294 96),(R Z6900 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z908 u22 22),Z4663,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1836,(R Z5448 u22 22),Z1836,Z1836⟩,⟨(R Z2677 u120 120),(R Z6260 u99 99),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3591,Z7307,Z3591,Z3591⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5109 u23 23) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z5571 u23 23),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2953,(R Z6536 u99 99),Z2953,Z2953⟩,⟨Z3855,(R Z7590 u108 108),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R Z7705 u108 108),(R u65 Z23 65)⟩,⟨Z1307,(R Z5158 u78 78),Z1307,Z1307⟩,⟨Z2136,Z5624,Z2136,Z2136⟩,⟨Z2986,(R (R Z6574 u99 99) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z232 65),(R Z4288 u20 20),(R (R Z7829 u64 64) u108 108),(R u65 Z232 65)⟩,⟨(R u96 Z1452 96),(R Z5255 u79 79),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u109 Z2325 109),Z5958,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3083,Z6740,Z3083,Z3083⟩⟩,⟨⟨(R u76 Z541 76),Z4444,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1729,(R Z5380 u20 20),Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6126,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3355,(R Z7018 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z969,Z4724,Z969,Z969⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5492 u22 22),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,(R Z6376 u108 108),Z2768,Z2768⟩,⟨Z3670,Z7390,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4152 u78 78),(R Z7739 u99 99),(R u1 Z41 1)⟩,⟨Z1355,(R Z5190 u78 78),Z1355,Z1355⟩,⟨Z2187,Z5692,Z2187,Z2187⟩,⟨Z3006,Z6608,Z3006,Z3006⟩⟩,⟨⟨Z300,(R Z4321 u22 22),Z300,Z300⟩,⟨(R u93 Z1487 93),(R (R Z5298 u79 79) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6001 u108 108),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4508,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1761,(R (R Z5409 u20 20) u112 112),Z1761,Z1761⟩,⟨(R u49 Z2577 49),Z6180,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3460,Z7091,Z3460,Z3460⟩⟩,⟨⟨Z1025,(R (R Z5071 u78 78) u79 79),Z1025,Z1025⟩,⟨Z1956,(R Z5515 u23 23),Z1956,Z1956⟩,⟨Z2828,(R Z6422 u108 108),Z2828,Z2828⟩,⟨Z3733,Z7523,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4192 u20 20) u79 79),(R Z7762 u64 64),Z88⟩,⟨Z1394,(R (R Z5210 u22 22) u79 79),Z1394,Z1394⟩,⟨(R (R Z2240 u99 99) u108 108),Z5800,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3034,(R Z6646 u108 108),Z3034,Z3034⟩⟩,⟨⟨Z406,(R (R Z4352 u22 22) u112 112),Z406,Z406⟩,⟨(R u29 Z1510 29),(R (R Z5321 u20 20) u22 22),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6030,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6863 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4600,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,(R Z5431 u22 22),Z1824,Z1824⟩,⟨Z2628,Z6224,Z2628,Z2628⟩,⟨Z3525,Z7174,Z3525,Z3525⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5092 u22 22) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R Z5549 u23 23),Z1975,Z1975⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6506 u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3793,(R Z7546 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4236 u79 79) u112 112),(R Z7797 u108 108),(R Z139 u99 99)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R Z5232 u23 23) u79 79),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2299 45),(R Z5845 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3055,Z6682,Z3055,Z3055⟩⟩,⟨⟨(R u76 Z488 76),(R Z4397 u23 23),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1594 93),(R Z5343 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6080,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,Z6951,Z3318,Z3318⟩⟩,⟨⟨Z923,Z4671,Z923,Z923⟩,⟨Z1844,(R Z5453 u22 22),Z1844,Z1844⟩,⟨Z2681,Z6272,Z2681,Z2681⟩,⟨Z3620,(R Z7313 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z1193,(R (R Z5114 u23 23) u78 78),Z1193,Z1193⟩,⟨(R u56 Z2044 56),(R Z5576 u23 23),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2964,(R Z6544 u108 108),Z2964,Z2964⟩,⟨Z3861,(R Z7605 u108 108),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R (R Z7617 u64 64) u108 108),(R u1 Z7 1)⟩,⟨(R Z1199 u88 88),(R Z5125 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z5585 u23 23),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨Z2970,Z6554,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z181 76),(R Z4251 u79 79),(R Z7807 u64 64),(R u76 Z181 76)⟩,⟨Z1441,(R Z5238 u79 79),Z1441,Z1441⟩,⟨(R u109 Z2314 109),(R Z5854 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3066,Z6696,Z3066,Z3066⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4404 u23 23) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u96 (R Z1654 u88 88) 96),(R Z5354 u20 20),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2516 113),Z6094,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,Z6963,Z3325,Z3325⟩⟩,⟨⟨Z931,Z4687,Z931,Z931⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5471 u22 22),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z6286,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3641,(R Z7352 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4126 u20 20) u78 78),(R Z7713 u108 108),(R u65 Z28 65)⟩,⟨Z1326,(R Z5164 u78 78),Z1326,Z1326⟩,⟨Z2151,Z5642,Z2151,Z2151⟩,⟨Z2991,(R Z6584 u99 99),Z2991,Z2991⟩⟩,⟨⟨(R u8 Z258 8),(R Z4304 u20 20),(R Z7847 u64 64),(R u8 Z258 8)⟩,⟨(R u96 Z1457 96),(R Z5278 u79 79),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u45 Z2331 45),Z5976,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3093,(R Z6763 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R Z564 u79 79),Z4467,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1736,(R Z5387 u20 20),Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6138,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,(R Z7035 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z981,(R (R (R Z5057 u20 20) u78 78) u79 79),Z981,Z981⟩,⟨Z1936,(R Z5498 u22 22),Z1936,Z1936⟩,⟨Z2779,Z6392,Z2779,Z2779⟩,⟨Z3707,(R Z7494 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4167 u78 78),Z7744,(R u65 Z62 65)⟩,⟨Z1360,(R (R Z5196 u20 20) u79 79),Z1360,Z1360⟩,⟨Z2199,(R Z5700 u112 112),Z2199,Z2199⟩,⟨Z3017,Z6618,Z3017,Z3017⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4334 u22 22),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1492 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6008,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3182 u64 64),Z6845,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4565,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1786 u39 39),(R Z5417 u20 20),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2588 49),Z6196,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3488,Z7125,Z3488,Z3488⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5078 u20 20) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1963,(R Z5522 u23 23),Z1963,Z1963⟩,⟨(R u103 Z2833 103),Z6436,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3758,(R Z7533 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4200 u23 23) u79 79),(R Z7773 u99 99),(R u1 Z100 1)⟩,⟨Z1402,(R (R (R Z5217 u22 22) u79 79) u112 112),Z1402,Z1402⟩,⟨Z2247,Z5806,Z2247,Z2247⟩,⟨Z3043,Z6656,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z452 65),(R Z4362 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1533 93),(R (R Z5327 u20 20) u23 23),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),Z6050,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3245,Z6876,Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4615,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,(R (R Z5438 u22 22) u112 112),Z1829,Z1829⟩,⟨Z2664,Z6242,Z2664,Z2664⟩,⟨Z3574,(R Z7220 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z1139,(R (R Z5099 u22 22) u78 78),Z1139,Z1139⟩,⟨(R u103 Z2013 103),(R Z5556 u23 23),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2928 113),Z6520,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3829,(R (R Z7551 u64 64) u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R Z7688 u99 99),(R u1 Z15 1)⟩,⟨(R u93 Z1281 93),(R (R Z5133 u78 78) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z5592,Z2083,Z2083⟩,⟨Z2976,Z6563,Z2976,Z2976⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4258 u20 20) u23 23),(R Z7811 u64 64),(R Z190 u72 72)⟩,⟨(R u96 (R u76 Z1445 76) 96),(R Z5244 u79 79),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u109 Z2318 109),Z5862,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3073 u64 64),(R Z6708 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z524,(R Z4416 u23 23),Z524,Z524⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5361 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6102,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,Z6988,Z3331,Z3331⟩⟩,⟨⟨Z936,(R Z4698 u112 112),Z936,Z936⟩,⟨(R Z1870 u108 108),(R (R Z5476 u22 22) u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),Z6352,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3649,(R Z7361 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4133 u23 23) u78 78),(R Z7729 u64 64),(R u65 Z34 65)⟩,⟨Z1330,(R (R Z5178 u78 78) u112 112),Z1330,Z1330⟩,⟨Z2158,Z5651,Z2158,Z2158⟩,⟨Z2995,(R Z6592 u99 99),Z2995,Z2995⟩⟩,⟨⟨Z292,(R Z4312 u20 20),Z292,Z292⟩,⟨(R u29 Z1472 29),(R Z5283 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),Z5988,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3103 u108 108),(R Z6805 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4480,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1752,(R Z5400 u20 20),Z1752,Z1752⟩,⟨(R u113 Z2553 113),Z6148,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3430,Z7082,Z3430,Z3430⟩⟩,⟨⟨Z986,(R (R Z5061 u78 78) u79 79),Z986,Z986⟩,⟨Z1945,(R Z5506 u22 22),Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z6408,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3719,(R Z7513 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4172 u78 78) u112 112),(R Z7748 u108 108),(R u65 Z66 65)⟩,⟨Z1370,(R (R Z5202 u20 20) u79 79),Z1370,Z1370⟩,⟨Z2210,Z5768,Z2210,Z2210⟩,⟨Z3026,(R Z6630 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4342 u22 22),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1496 93),(R Z5312 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z6016,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3201,(R Z6850 u99 99),Z3201,Z3201⟩⟩,⟨⟨Z696,Z4579,Z696,Z696⟩,⟨(R Z1791 u39 39),(R (R Z5422 u22 22) u23 23),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6206 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,(R Z7145 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z5083 u20 20) u78 78) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1967,(R (R Z5527 u23 23) u112 112),Z1967,Z1967⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6448 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3762,(R Z7539 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4220 u79 79),(R (R Z7777 u99 99) u108 108),(R u1 Z104 1)⟩,⟨Z1408,(R (R Z5222 u23 23) u79 79),Z1408,Z1408⟩,⟨Z2254,Z5814,Z2254,Z2254⟩,⟨Z3047,Z6666,Z3047,Z3047⟩⟩,⟨⟨Z466,(R Z4367 u22 22),Z466,Z466⟩,⟨(R u29 Z1566 29),(R (R Z5333 u20 20) u23 23),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),Z6062,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3261,Z6887,Z3261,Z3261⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),Z4651,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1833,(R Z5444 u22 22),Z1833,Z1833⟩,⟨Z2674,Z6254,Z2674,Z2674⟩,⟨Z3582,(R Z7271 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5103 u23 23) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5567 u23 23) u112 112),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2942,Z6528,Z2942,Z2942⟩,⟨Z3848,(R Z7587 u64 64),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7697 u99 99),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),(R (R Z5152 u78 78) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5614,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2983,(R Z6568 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z207 1),(R Z4277 u20 20),(R Z7824 u108 108),(R u1 Z207 1)⟩,⟨(R u76 Z1449 76),(R Z5249 u79 79),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2322 109),Z5872,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3079,Z6723,Z3079,Z3079⟩⟩,⟨⟨Z531,Z4422,Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5376 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6115,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,Z7010,Z3341,Z3341⟩⟩,⟨⟨(R Z960 u20 20),(R Z4706 u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5488 u22 22),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,(R Z6366 u99 99),Z2742,Z2742⟩,⟨Z3663,Z7374,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u78 78),(R Z7735 u99 99),(R u1 Z38 1)⟩,⟨Z1348,(R (R Z5184 u78 78) u112 112),Z1348,Z1348⟩,⟨(R Z2184 u108 108),(R Z5675 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,(R Z6602 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4317 u22 22),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1484 93),(R Z5295 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R Z5996 u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6830 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4496 u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1757,(R Z5405 u20 20),Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z6170,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,Z7087,Z3455,Z3455⟩⟩,⟨⟨Z1019,(R (R Z5067 u78 78) u79 79),Z1019,Z1019⟩,⟨Z1950,(R Z5511 u23 23),Z1950,Z1950⟩,⟨(R u56 Z2789 56),(R Z6416 u99 99),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3729,Z7517,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u78 78),(R Z7752 u108 108),(R u65 Z70 65)⟩,⟨Z1382,(R (R Z5207 u20 20) u79 79),Z1382,Z1382⟩,⟨(R (R Z2237 u99 99) u108 108),Z5786,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3031,(R Z6640 u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4349 u22 22) u112 112),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1500,(R (R Z5317 u20 20) u22 22),Z1500,Z1500⟩,⟨(R Z2456 u64 64),Z6024,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3208,(R Z6856 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z747 u16 16),Z4587,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1821,(R (R Z5428 u22 22) u23 23),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6214,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,(R Z7154 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5088 u22 22) u23 23) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R Z5545 u23 23),Z1972,Z1972⟩,⟨(R u56 Z2852 56),(R Z6500 u99 99),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3769,Z7543,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4232 u79 79),(R (R (R Z7781 u64 64) u99 99) u108 108),(R u65 Z125 65)⟩,⟨Z1412,(R (R Z5228 u23 23) u79 79),Z1412,Z1412⟩,⟨(R Z2267 u12 12),Z5841,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3051,Z6676,Z3051,Z3051⟩⟩,⟨⟨Z479,(R Z4384 u23 23),Z479,Z479⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5338 u20 20) u23 23),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2508 113),Z6070,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u96 Z3297 96),Z6909,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z920,Z4664,Z920,Z920⟩,⟨Z1838,(R (R Z5449 u22 22) u112 112),Z1838,Z1838⟩,⟨Z2678,Z6262,Z2678,Z2678⟩,⟨Z3595,Z7310,Z3595,Z3595⟩⟩,⟨⟨Z1186,(R (R (R Z5110 u23 23) u78 78) u112 112),Z1186,Z1186⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5572 u23 23) u112 112),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2958,Z6538,Z2958,Z2958⟩,⟨Z3856,(R Z7596 u64 64),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3946,Z7706,(R u65 Z24 65)⟩,⟨Z1317,(R Z5159 u78 78),Z1317,Z1317⟩,⟨Z2140,Z5637,Z2140,Z2140⟩,⟨Z2987,(R (R Z6576 u99 99) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),(R Z4292 u20 20),(R (R Z7831 u64 64) u108 108),(R u65 Z233 65)⟩,⟨(R u76 Z1453 76),(R Z5256 u79 79),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2326 109),Z5962,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3085,(R Z6741 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z542 76),(R Z4450 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1730,(R Z5381 u20 20),Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6128,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R Z7020 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z970,Z4727,Z970,Z970⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5493 u22 22),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z6378,Z2769,Z2769⟩,⟨Z3671,(R Z7396 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4155 u78 78),(R (R Z7740 u64 64) u99 99),(R u1 Z42 1)⟩,⟨Z1356,(R Z5191 u78 78),Z1356,Z1356⟩,⟨(R Z2188 u108 108),(R Z5693 u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3009,Z6610,Z3009,Z3009⟩⟩,⟨⟨(R u8 Z302 8),(R Z4324 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1488 93),(R Z5300 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R Z6002 u108 108),Z2382,Z2382⟩,⟨Z3158,(R Z6839 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4511,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1762,(R (R Z5410 u20 20) u112 112),Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6182,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3462,Z7092,Z3462,Z3462⟩⟩,⟨⟨Z1029,(R (R Z5072 u78 78) u79 79),Z1029,Z1029⟩,⟨Z1957,(R (R Z5516 u23 23) u112 112),Z1957,Z1957⟩,⟨(R u103 Z2829 103),(R Z6424 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3735,(R Z7524 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4193 u22 22) u79 79),(R Z7767 u64 64),(R u1 Z89 1)⟩,⟨Z1395,(R (R Z5212 u22 22) u79 79),Z1395,Z1395⟩,⟨(R Z2241 u99 99),Z5801,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3035,(R Z6648 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u1 Z408 1),(R Z4357 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R (R Z5322 u20 20) u22 22) u112 112),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6034,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z6864 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4602 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,(R Z5433 u22 22),Z1825,Z1825⟩,⟨(R u56 Z2645 56),Z6228,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5093 u22 22) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,(R Z5550 u23 23),Z1976,Z1976⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6508 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3794,(R Z7547 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R Z4243 u79 79),(R Z7798 u108 108),Z141⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5233 u23 23) u79 79),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2302 45),(R Z5846 u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3056,Z6684,Z3056,Z3056⟩⟩,⟨⟨(R u76 Z489 76),(R Z4400 u23 23),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5345 u20 20),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u113 Z2512 113),Z6082,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R Z6952 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z924,Z4672,Z924,Z924⟩,⟨Z1856,(R Z5464 u22 22),Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6274,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,Z7314,Z3632,Z3632⟩⟩,⟨⟨(R Z1195 u88 88),(R Z5120 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u8 Z2045 8),(R (R Z5578 u23 23) u112 112),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2965,Z6546,Z2965,Z2965⟩,⟨Z3866,(R Z7611 u64 64),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,Z7625,(R u1 Z8 1)⟩,⟨Z1200,(R Z5126 u78 78),Z1200,Z1200⟩,⟨(R u56 (R u8 Z2050 8) 56),(R Z5586 u23 23),(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨Z2972,Z6556,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z182 76),(R Z4252 u79 79),Z7808,(R u76 Z182 76)⟩,⟨(R u76 Z1442 76),(R Z5240 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),(R Z5855 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,(R Z6700 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z505,(R Z4412 u23 23),Z505,Z505⟩,⟨Z1659,(R Z5357 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2517 113),Z6096,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,(R Z6970 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z932,Z4688,Z932,Z932⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5472 u22 22),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2713 113),Z6288,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3642,(R Z7353 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4128 u20 20) u78 78),(R (R Z7717 u64 64) u108 108),(R u65 Z29 65)⟩,⟨Z1327,(R (R Z5173 u78 78) u112 112),Z1327,Z1327⟩,⟨Z2152,(R Z5644 u112 112),Z2152,Z2152⟩,⟨Z2992,(R Z6586 u99 99),Z2992,Z2992⟩⟩,⟨⟨(R u8 Z262 8),(R Z4306 u20 20),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u96 (R u76 Z1458 76) 96),(R Z5279 u79 79),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u45 Z2332 45),Z5978,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3096,(R Z6772 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4468,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1737,(R Z5388 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R Z6142 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3418,Z7039,Z3418,Z3418⟩⟩,⟨⟨Z983,(R (R (R Z5058 u22 22) u78 78) u79 79),Z983,Z983⟩,⟨Z1937,(R (R Z5500 u22 22) u112 112),Z1937,Z1937⟩,⟨Z2780,Z6396,Z2780,Z2780⟩,⟨Z3708,Z7495,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4168 u78 78),Z7745,(R u65 Z63 65)⟩,⟨Z1366,(R (R Z5198 u20 20) u79 79),Z1366,Z1366⟩,⟨Z2203,(R Z5701 u112 112),Z2203,Z2203⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩,⟨⟨(R u8 Z354 8),(R Z4335 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1493 93),(R (R Z5306 u79 79) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6010,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,(R Z6847 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z693 u16 16),Z4566,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1787 u39 39),(R (R Z5418 u22 22) u23 23),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6198 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3489,(R Z7127 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z5079 u20 20) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1964,(R Z5523 u23 23),Z1964,Z1964⟩,⟨(R Z2835 u120 120),Z6440,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3759,(R Z7534 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4215 u79 79),(R Z7774 u99 99),(R u1 Z101 1)⟩,⟨Z1404,(R (R Z5219 u22 22) u79 79),Z1404,Z1404⟩,⟨Z2248,(R Z5808 u112 112),Z2248,Z2248⟩,⟨Z3044,Z6658,Z3044,Z3044⟩⟩,⟨⟨Z455,(R Z4363 u22 22),Z455,Z455⟩,⟨(R u93 Z1535 93),(R (R Z5328 u20 20) u23 23),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z6052,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3258,(R Z6877 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R Z5440 u22 22),Z1830,Z1830⟩,⟨Z2668,Z6244,Z2668,Z2668⟩,⟨Z3575,(R Z7247 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z1140,(R (R Z5100 u22 22) u78 78),Z1140,Z1140⟩,⟨(R u103 Z2019 103),(R Z5557 u23 23),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2933 113),Z6522,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3830,Z7559,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,Z7689,(R u1 Z16 1)⟩,⟨(R u93 Z1286 93),(R Z5135 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R Z5593 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6564,Z2978,Z2978⟩⟩,⟨⟨Z194,(R Z4266 u20 20),(R Z7816 u64 64),Z194⟩,⟨(R u96 Z1446 96),(R Z5245 u79 79),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 Z2319 109),(R Z5866 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3075 u64 64),(R Z6712 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z525,(R Z4417 u23 23),Z525,Z525⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5362 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6106,Z2522,Z2522⟩,⟨Z3333,(R Z6991 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z4700 u112 112),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1871,(R Z5478 u22 22),Z1871,Z1871⟩,⟨Z2731,Z6360,Z2731,Z2731⟩,⟨Z3651,(R (R Z7363 u99 99) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4134 u23 23) u78 78),(R Z7731 u64 64),Z35⟩,⟨Z1341,(R Z5180 u78 78),Z1341,Z1341⟩,⟨Z2159,Z5652,Z2159,Z2159⟩,⟨Z2996,(R Z6596 u99 99),Z2996,Z2996⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4313 u22 22) u23 23),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1473 29),(R Z5284 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z5990,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3104 u108 108),(R Z6811 u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4487,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1754,(R Z5401 u20 20),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6150,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,Z7084,Z3451,Z3451⟩⟩,⟨⟨Z988,(R (R Z5063 u78 78) u79 79),Z988,Z988⟩,⟨Z1946,(R Z5507 u22 22),Z1946,Z1946⟩,⟨(R Z2784 u120 120),Z6410,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3724,Z7514,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4179 u78 78),(R Z7749 u108 108),(R u65 Z67 65)⟩,⟨Z1376,(R (R (R Z5203 u20 20) u79 79) u112 112),Z1376,Z1376⟩,⟨Z2211,Z5776,Z2211,Z2211⟩,⟨Z3028,(R Z6632 u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4344 u22 22),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1497 93),(R (R (R Z5313 u20 20) u22 22) u23 23),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6018,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3205,(R Z6851 u99 99),Z3205,Z3205⟩⟩,⟨⟨Z741,Z4580,Z741,Z741⟩,⟨Z1818,(R (R Z5424 u22 22) u23 23),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z6208 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,Z7146,Z3498,Z3498⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5085 u20 20) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1968,(R Z5529 u23 23),Z1968,Z1968⟩,⟨(R u56 Z2846 56),Z6494,(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3763,Z7540,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4227 u79 79),(R (R Z7778 u99 99) u108 108),(R u65 Z115 65)⟩,⟨Z1409,(R (R Z5223 u23 23) u79 79),Z1409,Z1409⟩,⟨Z2259,Z5815,Z2259,Z2259⟩,⟨Z3048,Z6668,Z3048,Z3048⟩⟩,⟨⟨Z476,(R Z4368 u22 22),Z476,Z476⟩,⟨(R u29 Z1569 29),(R (R Z5334 u20 20) u23 23),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z6064,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,Z6893,Z3263,Z3263⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4652,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1834,(R Z5445 u22 22),Z1834,Z1834⟩,⟨(R Z2675 u120 120),Z6256,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3585,Z7285,Z3585,Z3585⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5106 u23 23) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5569 u23 23),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2946,(R Z6532 u64 64),Z2946,Z2946⟩,⟨Z3852,(R Z7588 u99 99),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R (R Z7698 u99 99) u108 108),(R u65 Z21 65)⟩,⟨(R u93 Z1299 93),(R Z5155 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5616,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2984,(R Z6570 u99 99),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z221 65),(R Z4280 u20 20),(R Z7825 u108 108),(R u65 Z221 65)⟩,⟨(R u96 Z1450 96),(R Z5252 u79 79),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2323 109),Z5954,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R Z6724 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R Z534 u12 12),Z4432,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1712,(R (R Z5377 u20 20) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R Z7015 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z967,(R Z4708 u112 112),Z967,Z967⟩,⟨(R u109 Z1905 109),(R (R Z5489 u22 22) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2745 56),(R Z6368 u99 99),(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3665,(R Z7376 u64 64),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4143 u78 78),(R Z7736 u99 99),(R u1 Z39 1)⟩,⟨Z1353,(R (R Z5185 u78 78) u112 112),Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z5679,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3000,(R Z6604 u108 108),Z3000,Z3000⟩⟩,⟨⟨(R Z298 u78 78),(R Z4318 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1485 93),(R Z5296 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z5998,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6831,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),Z4504,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1759,(R Z5406 u20 20),Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6172,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,(R Z7088 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z1023,(R (R (R Z5068 u78 78) u79 79) u112 112),Z1023,Z1023⟩,⟨Z1951,(R Z5512 u23 23),Z1951,Z1951⟩,⟨(R u56 Z2792 56),Z6418,(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3730,(R Z7521 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4187 u78 78),(R (R Z7753 u64 64) u108 108),(R u65 Z71 65)⟩,⟨Z1383,(R (R (R Z5208 u22 22) u23 23) u79 79),Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z5787,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3032,(R Z6643 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4350 u22 22) u112 112),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1506 29),(R (R Z5318 u20 20) u22 22),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),(R Z6026 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,Z6857,Z3209,Z3209⟩⟩,⟨⟨(R Z748 u16 16),Z4588,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1822,(R (R Z5429 u22 22) u23 23),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6216,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R (R Z7157 u64 64) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5089 u22 22) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,(R (R Z5546 u23 23) u112 112),Z1973,Z1973⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6502,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3773,Z7544,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4234 u79 79) u112 112),(R Z7789 u99 99),(R u65 Z126 65)⟩,⟨Z1413,(R (R Z5229 u23 23) u79 79),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z5842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,Z6678,Z3052,Z3052⟩⟩,⟨⟨(R Z481 u12 12),(R Z4387 u23 23),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1590 93),(R (R Z5339 u20 20) u23 23),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R Z6074 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u96 Z3303 96),Z6924,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z921,Z4667,Z921,Z921⟩,⟨Z1839,(R Z5451 u22 22),Z1839,Z1839⟩,⟨(R Z2679 u120 120),(R Z6266 u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3596,(R Z7311 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z1187,(R (R Z5112 u23 23) u78 78),Z1187,Z1187⟩,⟨Z2030,(R Z5574 u23 23),Z2030,Z2030⟩,⟨Z2959,Z6540,Z2959,Z2959⟩,⟨Z3857,(R (R Z7598 u99 99) u108 108),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,Z7707,(R u65 Z25 65)⟩,⟨Z1321,(R (R Z5160 u78 78) u112 112),Z1321,Z1321⟩,⟨Z2144,(R Z5638 u112 112),Z2144,Z2144⟩,⟨Z2988,(R Z6578 u99 99),Z2988,Z2988⟩⟩,⟨⟨Z244,(R (R Z4294 u20 20) u112 112),Z7835,Z244⟩,⟨Z1454,(R Z5271 u79 79),Z1454,Z1454⟩,⟨(R u109 Z2328 109),Z5964,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,(R Z6747 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z546 76),(R Z4452 u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1733,(R Z5383 u20 20),Z1733,Z1733⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R (R Z7021 u64 64) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z971,Z4728,Z971,Z971⟩,⟨Z1924,(R (R Z5494 u22 22) u112 112),Z1924,Z1924⟩,⟨Z2770,Z6380,Z2770,Z2770⟩,⟨Z3672,Z7490,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4156 u78 78),(R Z7741 u108 108),(R u1 Z43 1)⟩,⟨Z1357,(R Z5192 u78 78),Z1357,Z1357⟩,⟨Z2189,Z5695,Z2189,Z2189⟩,⟨Z3011,Z6612,Z3011,Z3011⟩⟩,⟨⟨(R u8 Z305 8),(R Z4330 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1489 93),(R Z5301 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z6003 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3179 u64 64),Z6840,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4512,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1763,(R (R Z5411 u20 20) u112 112),Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z6184,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,Z7093,Z3463,Z3463⟩⟩,⟨⟨Z1030,(R (R (R Z5073 u20 20) u22 22) u78 78),Z1030,Z1030⟩,⟨Z1960,(R Z5518 u23 23),Z1960,Z1960⟩,⟨(R u103 Z2830 103),Z6428,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3739,(R Z7530 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4194 u22 22) u79 79),(R (R Z7769 u99 99) u108 108),(R u1 Z91 1)⟩,⟨Z1396,(R (R Z5213 u22 22) u79 79),Z1396,Z1396⟩,⟨Z2243,(R Z5802 u112 112),Z2243,Z2243⟩,⟨Z3037,(R (R Z6651 u64 64) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z434 65),(R Z4358 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5324 u20 20) u22 22),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6036,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z6866 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4604 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,(R Z5434 u22 22),Z1826,Z1826⟩,⟨(R Z2652 u20 20),(R Z6231 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3566,(R Z7206 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z1091,(R (R Z5095 u22 22) u78 78),Z1091,Z1091⟩,⟨(R u103 Z2006 103),(R Z5552 u23 23),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u49 Z2895 49),Z6512,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3797,(R Z7548 u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4244 u79 79),(R Z7800 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R Z5234 u23 23) u79 79),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2303 45),Z5850,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3060,(R Z6688 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z495,(R (R Z4401 u23 23) u112 112),Z495,Z495⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5347 u20 20) u112 112),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2513 113),Z6086,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z6953,Z3320,Z3320⟩⟩,⟨⟨Z925,(R Z4676 u112 112),Z925,Z925⟩,⟨Z1857,(R Z5466 u22 22),Z1857,Z1857⟩,⟨(R u49 Z2687 49),Z6280,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3633,Z7315,Z3633,Z3633⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5121 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 (R u8 Z2046 8) 56),(R (R Z5579 u23 23) u112 112),(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨Z2967,Z6548,Z2967,Z2967⟩,⟨Z3868,(R Z7613 u108 108),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33839 ok33839)
