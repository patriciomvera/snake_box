import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s39787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056315) (lf 8707745983091911983112) (lf 57349)) (node (lf 8412526040113556504708) (lf 116561319460880) (lf 127557308432488) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 85767141687312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604047) (lf 1008901981559586862) (lf 8523604047) (lf 8523604047))) (node (node (lf 11208417415) (lf 3375377) (lf 8707610878401625505806) (lf 11208417415)) (node (lf 15906349229) (lf 17047249022) (lf 15906349229) (lf 15906349229)) (node (lf 15772246155) (lf 100066161770526) (lf 15772246155) (lf 15772246155)) (node (lf 15906676933) (lf 9372081006510169096264) (lf 15906676933) (lf 15906676933))) (node (node (lf 95668115988618) (lf 3506497) (lf 6789149499130388987926) (lf 95668115988618)) (node (lf 9002857885867424759972) (lf 900818892459933748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 639040) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639757) (lf 137998239711246) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870386419851398) (lf 3342701) (lf 972891879862108198) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 117660831105102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 136903762043093) (lf 8265096193911231774748) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641320661) (lf 1130531062973005892) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1335431) (lf 139104664527037) (lf 9002983960264349253640) (lf 1335431)) (node (lf 1368229) (lf 13087522846) (lf 1368229) (lf 1368229)) (node (lf 118210990497927) (lf 95662746484752) (lf 118210990497927) (lf 118210990497927)) (node (lf 193520556802136) (lf 9298167918430513791028) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 5033287691) (lf 3440925) (lf 7969885230639977381902) (lf 5033287691)) (node (lf 11745452175) (lf 89620801388574) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323589) (lf 109962706092076) (lf 130306155323589) (lf 130306155323589)) (node (lf 6912794663) (lf 1135030259721961550) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3391821) (lf 7305793441184017317910) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 963870386754863158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 139651399532616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856897103) (lf 1130504671606538262) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14832345237) (lf 3309941) (lf 9002902921859335503928) (lf 14832345237)) (node (lf 16980091053) (lf 1008922877850550356) (lf 16980091053) (lf 16980091053)) (node (lf 1007709) (lf 900806792127774750) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 138003206504536) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2483200005) (lf 17047716088) (lf 114358605496332) (lf 2483200005)) (node (lf 1400875) (lf 13423108168) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 136347495432208) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 9298122883533751631926) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000833945388945089052676) (lf 3260711) (lf 1062927585304739854) (lf 81000833945388945089052676)) (node (lf 3691405331) (lf 1144003926154002462) (lf 3691405331) (lf 3691405331)) (node (lf 52232104501263) (lf 116559910174766) (lf 52232104501263) (lf 52232104501263)) (node (lf 13282196226605860028488) (lf 1130512367248523272) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 117110136283283) (lf 3178841) (lf 114359276584982) (lf 117110136283283)) (node (lf 66524816023605) (lf 10939662400) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 117661971955796) (lf 119311441748167) (lf 119311441748167)) (node (lf 139654017663206) (lf 1130533259848810532) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 8191210140077751713934) (lf 3416479) (lf 9002902928456405270596) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 123156241973344) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 954857684640202796) (lf 2056395) (lf 2056395)) (node (lf 69826975162423) (lf 138004279509096) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 8707538820807587446798) (lf 1543577607)) (node (lf 59926403964941) (lf 15033720928) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 95667980976156) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 1144030862041055296) (lf 1876069) (lf 1876069))) (node (node (lf 25839664226315) (lf 3408183) (lf 1044949472692207636) (lf 25839664226315)) (node (lf 93091568025196665124454420) (lf 1144008874291871788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7718215763) (lf 136351522422836) (lf 7718215763) (lf 7718215763)) (node (lf 16040943787) (lf 972862741059141644) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256632915856606773254) (lf 3473761) (lf 7969885242734605287460) (lf 10256632915856606773254)) (node (lf 1007679) (lf 963882483530252364) (lf 1007679) (lf 1007679)) (node (lf 66526426882133) (lf 16912449648) (lf 66526426882133) (lf 66526426882133)) (node (lf 1126034063570387122) (lf 1130512370469748792) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1351717) (lf 139651063988259) (lf 1062963874557165638) (lf 1351717)) (node (lf 1630403) (lf 11677319184) (lf 1630403) (lf 1630403)) (node (lf 16980386013) (lf 954858784151830574) (lf 16980386013) (lf 16980386013)) (node (lf 66528305946681) (lf 936831194992132104) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 155655) (lf 2072827) (lf 8560181037701221892104) (lf 155655)) (node (lf 10847144907794593103878) (lf 7516741648) (lf 1099009164921700462) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 783713199668314128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321431) (lf 7896026217641687826484) (lf 15101321431) (lf 15101321431))) (node (node (lf 1122313) (lf 3522833) (lf 7305739393590442262542) (lf 1122313)) (node (lf 8707709974640019669132) (lf 918820090991370268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 10603839518) (lf 51132458639373) (lf 51132458639373)) (node (lf 15369543845) (lf 8265096220299510841420) (lf 15369543845) (lf 15369543845))) (node (node (lf 149534722342924) (lf 3195205) (lf 7969741119849947774998) (lf 149534722342924)) (node (lf 9002857885867424645268) (lf 954870335466537012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 917568) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104127590573) (lf 1130504671472320532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286299) (lf 3285391) (lf 1098992669428711462) (lf 1286299)) (node (lf 4362575901) (lf 10939662414) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 9298167905236374257692) (lf 123709622493385) (lf 123709622493385)) (node (lf 134706483601589) (lf 114362498113606) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1597579) (lf 14093884496544902529118) (lf 1062924286769856520) (lf 1597579)) (node (lf 1368201) (lf 11678277678) (lf 1368201) (lf 1368201)) (node (lf 963880284776317062) (lf 1135002771930857488) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305041) (lf 7896107283534492270646) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476787339) (lf 3359007) (lf 891790799464349710) (lf 11476787339)) (node (lf 16040452263) (lf 89620801503262) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 117659287601196) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911047) (lf 1144037459111051360) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3359055) (lf 8707745990788493377558) (lf 1220629)) (node (lf 105015777091735) (lf 100063074869302) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 123158993305676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856700463) (lf 1130533258909286422) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1302559) (lf 3252619) (lf 1062963873617641528) (lf 1302559)) (node (lf 4362592311) (lf 1117009266760155220) (lf 4362592311) (lf 4362592311)) (node (lf 680011) (lf 963857187447881758) (lf 680011) (lf 680011)) (node (lf 9298276040562678857908) (lf 138004682899566) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 10000343173) (lf 16913465568) (lf 7305577264003856629774) (lf 10000343173)) (node (lf 7181033515) (lf 13691805772) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 1117002666804314128) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876163) (lf 112155421147200) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093899) (lf 3391789) (lf 6789077440436839301140) (lf 112710479093899)) (node (lf 12282388627) (lf 918828892922937388) (lf 12282388627) (lf 12282388627)) (node (lf 12322920480632667160590) (lf 136351119769646) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 136904835899593) (lf 972862740790706184) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136283269) (lf 3342681) (lf 972859990803677206) (lf 117110136283269)) (node (lf 136901614297269) (lf 139648916504640) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441649815) (lf 138552693194836) (lf 119311441649815) (lf 119311441649815)) (node (lf 139654017630382) (lf 1130504672680280102) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 15033680028) (lf 3539325) (lf 1062963874422947908) (lf 15033680028)) (node (lf 1441187619047702584) (lf 1135030259721961539) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 9298059827641410191404) (lf 6510321749) (lf 6510321749)) (node (lf 113039213253971786519593014) (lf 129752774918252) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 6789140487533087719438) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 1335408) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769540) (lf 109961632350236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258149) (lf 138546787516480) (lf 7047258149) (lf 7047258149))) (node (node (lf 43431850270727) (lf 3211577) (lf 114359142367252) (lf 43431850270727)) (node (lf 134702591025331) (lf 918829986596020270) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 109963377180726) (lf 14295916691) (lf 14295916691)) (node (lf 62129722712141) (lf 1130537656284774412) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10256777044239291965446) (lf 3162467) (lf 1071971071530221604) (lf 10256777044239291965446)) (node (lf 1548467) (lf 112161125695564) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 139654889193596) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415253) (lf 1130533261190987832) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10773348923200854310916) (lf 89620666875920) (lf 9002983994349209714758) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 13422362640) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 900815588220796974) (lf 14832803997) (lf 14832803997)) (node (lf 13872496543862660726840) (lf 8707601867903835865096) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 1044949471886901256) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 138551552344080) (lf 8781695132953935151192) (lf 11745419399)) (node (lf 56630687948871) (lf 86866653331472) (lf 56630687948871) (lf 56630687948871)) (node (lf 14967038111) (lf 7896107282434980642868) (lf 14967038111) (lf 14967038111))) (node (node (lf 1188989884648439812) (lf 3293461) (lf 9002839848374808018958) (lf 1188989884648439812)) (node (lf 34637770711055) (lf 85769423708188) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124496039062568972) (lf 10604118046) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986815079) (lf 1008918474234003532) (lf 7986815079) (lf 7986815079))) (node (node (lf 1543675923) (lf 3342661) (lf 9002758787979561713686) (lf 1543675923)) (node (lf 31339772698647) (lf 98966986162228) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 112163608428616) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135037413930598572) (lf 1130531059751780372) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1286173) (lf 3482023) (lf 8707908129171172032550) (lf 1286173)) (node (lf 8389107765) (lf 136352529055822) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905638600) (lf 7895981169550786134046) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905641205973) (lf 1044943975603830854) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1089541) (lf 17114718431) (lf 7231952416195958210572) (lf 1089541)) (node (lf 1351817) (lf 13087703092) (lf 1351817) (lf 1351817)) (node (lf 1646665) (lf 1116991671687872528) (lf 1646665) (lf 1646665)) (node (lf 1843417) (lf 9298059833138968330294) (lf 1843417) (lf 1843417))) (node (node (lf 15944059559947) (lf 3178789) (lf 1071971070053826574) (lf 15944059559947)) (node (lf 131403384971407) (lf 1008895937332641822) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 138550008840236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 1130484879457419272) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465157) (lf 3539279) (lf 8707754997987748134934) (lf 29139004465157)) (node (lf 855785096552530070) (lf 109955995164736) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 48934106488855) (lf 139651667968076) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438291535) (lf 1130494776941264932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10551960982613777399830) (lf 3375481) (lf 9002983986652628320312) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 1008923975214694486) (lf 4228309039) (lf 4228309039)) (node (lf 1810635) (lf 9372062969021915398174) (lf 1810635) (lf 1810635)) (node (lf 69827109511255) (lf 1130531064315183192) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 6051207674188580175886) (lf 11074117765)) (node (lf 15772000427) (lf 14228414548) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 136347495546896) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892547) (lf 1144026463994478656) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3408175) (lf 8559964871516177481748) (lf 112711552835717)) (node (lf 1482805) (lf 954870334929666092) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 12080119860) (lf 123159329734856) (lf 123159329734856)) (node (lf 1117020816129425608) (lf 1130533257969762312) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 954862087049461892) (lf 3473755) (lf 1098960780370280470) (lf 954862087049461892)) (node (lf 516157) (lf 1135017068199903304) (lf 516157) (lf 516157)) (node (lf 8191327264458147414166) (lf 136353804124246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 202317723713640) (lf 138002669289510) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 303139) (lf 3441023) (lf 8707836088069808390212) (lf 303139)) (node (lf 175926223028280) (lf 136350381572208) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 1008900882047959084) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393833) (lf 138004682162286) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4765048839) (lf 3227913) (lf 7969732108252646506510) (lf 4765048839)) (node (lf 11611234469) (lf 16643981379) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769480) (lf 117658213859356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 1135017065582280776) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863536651) (lf 3391803) (lf 1062930883839623188) (lf 43433863536651)) (node (lf 103916265447573) (lf 954858789453594670) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722662957) (lf 1130494775464869902) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 100615985488007) (lf 3342691) (lf 936849888703348774) (lf 100615985488007)) (node (lf 1564843) (lf 1117004865827602499) (lf 1564843) (lf 1564843)) (node (lf 103972048137830297584173128) (lf 9297942725255005323292) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528305913909) (lf 891820488761327684) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11611185285) (lf 100066497314832) (lf 1044953874765250648) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 14362001424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 918829986730311726) (lf 1826911) (lf 1826911)) (node (lf 16712114361) (lf 7231952413996934955016) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1335429) (lf 14020088513050138345532) (lf 114358337060872) (lf 1335429)) (node (lf 15503515783) (lf 10469531676) (lf 9003074085033454960744) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 1008900880973791248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348696) (lf 1008905279020580916) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490004101) (lf 3293463) (lf 7969876223440722624526) (lf 13490004101)) (node (lf 11142328850567594852366) (lf 1144000075715338268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 95669054717996) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927751) (lf 1008922871206674510) (lf 7449927751) (lf 7449927751))) (node (node (lf 82814444134824463330082835) (lf 3293511) (lf 936849887629606934) (lf 82814444134824463330082835)) (node (lf 65424633258007) (lf 1144013272338382900) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330671253) (lf 123158724870216) (lf 121510330671253) (lf 121510330671253)) (node (lf 1957999) (lf 137998642364436) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606860) (lf 3391859) (lf 7969876246530466807864) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 139651063988302) (lf 12685058221) (lf 12685058221)) (node (lf 1117015867454554312) (lf 819741998834958366) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664461493) (lf 138001997807686) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630585349) (lf 17114833121) (lf 972891878117277708) (lf 4630585349)) (node (lf 1908921) (lf 524323) (lf 1908921) (lf 1908921)) (node (lf 57730333745223) (lf 1135007169977434128) (lf 57730333745223) (lf 57730333745223)) (node (lf 827459) (lf 1008906378532208694) (lf 827459) (lf 827459))) (node (node (lf 42333143965709) (lf 3309861) (lf 8707836058382994440206) (lf 42333143965709)) (node (lf 1425580) (lf 86868935335966) (lf 1425580) (lf 1425580)) (node (lf 61028197556295) (lf 11677466670) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196226605860044900) (lf 1130504670667014152) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10182981046450943836164) (lf 3359063) (lf 972891878788366358) (lf 10182981046450943836164)) (node (lf 1515577) (lf 116561319460928) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 917582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 110620845065368920025317422) (lf 1130512369127571492) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12819095703) (lf 3187075) (lf 7969885260326791331908) (lf 12819095703)) (node (lf 8523341871) (lf 1117010366271782998) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 9297969755648862617644) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 138003205767256) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 7305586271203111387150) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 14362632278) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 1135023662652096528) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 138546787237952) (lf 1925283) (lf 1925283))) (node (node (lf 918828891447050372) (lf 3375413) (lf 936839991890591764) (lf 918828891447050372)) (node (lf 64324987297813) (lf 94568939651116) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097864) (lf 116560312827956) (lf 15034097864) (lf 15034097864)) (node (lf 16040960235) (lf 1130484879725854732) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832446984211) (lf 3318163) (lf 7305793448880598712356) (lf 47832446984211)) (node (lf 1007677) (lf 112163272900684) (lf 1007677) (lf 1007677)) (node (lf 999917328870719638) (lf 136354475212896) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 111830139851395719213236274) (lf 1130534359494672422) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1351843) (lf 1335363) (lf 9003074065242245660740) (lf 1351843)) (node (lf 581699) (lf 1144052854756982908) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 7379517380278345973806) (lf 6241755165) (lf 6241755165)) (node (lf 66528440295481) (lf 936830095480487944) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 7305658328797149446158) (lf 13355786375)) (node (lf 12684992677) (lf 16913031292) (lf 12684992677) (lf 12684992677)) (node (lf 7181295691) (lf 139648446742556) (lf 7181295691) (lf 7181295691)) (node (lf 16443580645) (lf 9371909869724328706120) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911367) (lf 3375425) (lf 7305649325995941199894) (lf 96217938911367)) (node (lf 103915996881045) (lf 95665028358190) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 138550679928886) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792429645) (lf 1130512367651176462) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 819742003734659206) (lf 3309929) (lf 7969876236634862157862) (lf 819742003734659206)) (node (lf 1466523) (lf 1144026468625399884) (lf 1466523) (lf 1466523)) (node (lf 12691900407449987498056) (lf 9298059818845317169180) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 112434676557187077582258228) (lf 972885277557686299) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 15369281669) (lf 112155286855696) (lf 118761215410264) (lf 15369281669)) (node (lf 117111478853765) (lf 16912449552) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338079) (lf 9371864819434403758126) (lf 6510338079) (lf 6510338079)) (node (lf 16712016057) (lf 7305793433487435923464) (lf 16712016057) (lf 16712016057)))))) (node (node (node (node (node (lf 155653) (lf 1024123) (lf 9002893888271801679880) (lf 155653)) (node (lf 1368103) (lf 117658683621392) (lf 1071986467645800556) (lf 1368103)) (node (lf 7822338331541218279556) (lf 954848888546885648) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6375989279) (lf 9150593962542034059310) (lf 6375989279) (lf 6375989279))) (node (node (lf 13355901063) (lf 3408145) (lf 8781397854696597929998) (lf 13355901063)) (node (lf 15906218125) (lf 774708756574732316) (lf 15906218125) (lf 15906218125)) (node (lf 1053954476615417994) (lf 10603724830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676901) (lf 963882476215320652) (lf 15906676901) (lf 15906676901))) (node (node (lf 95668115988614) (lf 3522881) (lf 7231871356900223533078) (lf 95668115988614)) (node (lf 9002857885867424759956) (lf 918833290969448500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 14227767360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127639725) (lf 1130485979774369812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7896026205551422750854) (lf 3162479) (lf 1044949473900167206) (lf 7896026205551422750854)) (node (lf 1548349) (lf 123156241842254) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 954848890426392604) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641320629) (lf 1130533261996294212) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1597575) (lf 9335178535360133824700) (lf 972852294222282760) (lf 1597575)) (node (lf 12416508069) (lf 11544059948) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520135) (lf 963865983540641808) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101321425) (lf 1135006070466281524) (lf 15101321425) (lf 15101321425))) (node (node (lf 9597722763) (lf 3473693) (lf 8560181040999756775438) (lf 9597722763)) (node (lf 16040452267) (lf 86865915412510) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 112161729380396) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927463) (lf 1008922872280514644) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 3457357) (lf 936856484699471894) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 1008906383028650038) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 13690847308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856897071) (lf 1130512368188047382) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14832345229) (lf 3342709) (lf 891813889208533048) (lf 14832345229)) (node (lf 16980091037) (lf 116559172206676) (lf 16980091037) (lf 16980091037)) (node (lf 761883) (lf 9298059819944828796958) (lf 761883) (lf 761883)) (node (lf 9298276040563618382004) (lf 127557308735592) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4630683653) (lf 139654890193120) (lf 8707836057283482812428) (lf 4630683653)) (node (lf 3154485291) (lf 13422362691) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 138546787123216) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1008906379606097974) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 3309863) (lf 1071934784559497230) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 1144001175226966046) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 117659421818926) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835915977) (lf 114359612276744) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516339626117) (lf 3211609) (lf 8560262110191096102934) (lf 99516339626117)) (node (lf 1405189058262908980) (lf 7516741696) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 119311441748119) (lf 123159530176596) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144045712696983726) (lf 1130534359360454692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15100797085) (lf 3441021) (lf 891820486278299716) (lf 15100797085)) (node (lf 12819226783) (lf 123152819290179) (lf 12819226783) (lf 12819226783)) (node (lf 1663131) (lf 1008900880973955116) (lf 1663131) (lf 1663131)) (node (lf 69826975031351) (lf 1130534364192292972) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 8781325797102559870990) (lf 2617319431)) (node (lf 33538124849165) (lf 15033172035) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 98966515908636) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 123152819290176) (lf 7315726437) (lf 7315726437))) (node (node (lf 43431850270731) (lf 3424567) (lf 1062963871201722388) (lf 43431850270731)) (node (lf 93091568025198314593222676) (lf 819750800632234030) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5704933395) (lf 138550545711156) (lf 5704933395) (lf 5704933395)) (node (lf 9224444023324234301610) (lf 1130522263121756172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777031044682629126) (lf 3490145) (lf 972891879727890468) (lf 10256777031044682629126)) (node (lf 417835) (lf 1008918477656555596) (lf 417835) (lf 417835)) (node (lf 53332287348809) (lf 17046683760) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 138002669436984) (lf 2007157) (lf 2007157))) (node (node (lf 29140078338053) (lf 1335312) (lf 1098992671576195142) (lf 29140078338053)) (node (lf 1663171) (lf 12080021520) (lf 1663171) (lf 1663171)) (node (lf 15101304989) (lf 1008901980485582894) (lf 15101304989) (lf 15101304989)) (node (lf 66527500640313) (lf 8707538817509052563464) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 286727) (lf 2089211) (lf 8707754990291166740488) (lf 286727)) (node (lf 10847144912192639614982) (lf 136350381572112) (lf 130855843315822) (lf 10847144912192639614982)) (node (lf 1630279) (lf 810734797835190288) (lf 1630279) (lf 1630279)) (node (lf 17114603743) (lf 9150404814656219037748) (lf 17114603743) (lf 17114603743))) (node (node (lf 40133315338247) (lf 3424531) (lf 936849887092736014) (lf 40133315338247)) (node (lf 1433647) (lf 89620667285532) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 116558836432926) (lf 59928551661581) (lf 59928551661581)) (node (lf 9003074085041038983332) (lf 9298113888429124780108) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 149534722342920) (lf 3227973) (lf 8560036930209727168534) (lf 149534722342920)) (node (lf 1499191) (lf 963869287243235380) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 16643981376) (lf 134704470319301) (lf 134704470319301)) (node (lf 130307497500845) (lf 1130511268542185492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302683) (lf 3375473) (lf 114360350326822) (lf 1302683)) (node (lf 8389140541) (lf 7516831811) (lf 8389140541) (lf 8389140541)) (node (lf 136904298930389) (lf 1144000075715706908) (lf 136904298930389) (lf 136904298930389)) (node (lf 139104933028069) (lf 138002669551686) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1335443) (lf 14093884496544902529086) (lf 936830095748923404) (lf 1335443)) (node (lf 1908903) (lf 11677491246) (lf 1908903) (lf 1908903)) (node (lf 1035937878814244998) (lf 1144009971319816208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1843421) (lf 8265042165009354391606) (lf 1843421) (lf 1843421))) (node (node (lf 13624270987) (lf 3408159) (lf 972891878251495438) (lf 13624270987)) (node (lf 12819226767) (lf 86866653634590) (lf 12819226767) (lf 12819226767)) (node (lf 130305886822541) (lf 123156845821996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911015) (lf 138004682096667) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 3408207) (lf 882787998256103446) (lf 29139004465171)) (node (lf 101717107859607) (lf 1116992774085738550) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 13691125836) (lf 1761367) (lf 1761367)) (node (lf 69826438324303) (lf 1130534358420930582) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 52231030431767) (lf 3277175) (lf 1071971072872398904) (lf 52231030431767)) (node (lf 4362592303) (lf 1135023667417153620) (lf 4362592303) (lf 4362592303)) (node (lf 104576584825608356753915930) (lf 1116979577060179998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511283) (lf 138005085552756) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 936830095883141134) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1335374) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 1135017065582231568) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876131) (lf 1008918473160097856) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3457325) (lf 7231799298206673846292) (lf 112711552835723)) (node (lf 16308953267) (lf 918828887084392492) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879339945998) (lf 138550143057966) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712016101) (lf 972852294557827080) (lf 16712016101) (lf 16712016101))) (node (node (lf 810733704834072708) (lf 3359067) (lf 8707908120375079010326) (lf 810733704834072708)) (node (lf 16711622839) (lf 109956397858883) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 139652204838996) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946281) (lf 1130511269750145062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1835166) (lf 3359103) (lf 1098992671441977412) (lf 1835166)) (node (lf 1441187619047702584) (lf 1135030264486920288) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 9371846803936382615596) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 129750627434604) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 7231862345302922264590) (lf 4764852231)) (node (lf 11068532857727317475340) (lf 917571) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7969930299079227113608) (lf 112160655638556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852630117) (lf 918844280381472840) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603766799) (lf 3277113) (lf 8707836061681529323540) (lf 25840603766799)) (node (lf 99517816152213) (lf 918841538044854318) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 112162400469046) (lf 16309215443) (lf 16309215443)) (node (lf 68726792478797) (lf 137998105493516) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488019) (lf 3195235) (lf 1098992669294493732) (lf 100615985488019)) (node (lf 1548459) (lf 112157702848579) (lf 1548459) (lf 1548459)) (node (lf 66526963769429) (lf 6641611578635998052380) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329415221) (lf 1130534360702631992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10773348927598900822020) (lf 89620801110032) (lf 972886379082743878) (lf 10773348927598900822020)) (node (lf 97926681115943860034904130) (lf 13690830864) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16980353229) (lf 7896107279136445759534) (lf 16980353229) (lf 16980353229)) (node (lf 13872496542763149099064) (lf 7305658325498614562824) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1106053) (lf 14020088513050675347548) (lf 1062963870396416008) (lf 1106053)) (node (lf 15503581351) (lf 139648916504592) (lf 9003056061838852423768) (lf 15503581351)) (node (lf 47834057990151) (lf 1116979577059786768) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587295) (lf 9150485879449511854132) (lf 17114587295) (lf 17114587295))) (node (node (lf 1188989885118226438) (lf 3326229) (lf 828740404681048078) (lf 1188989885118226438)) (node (lf 61026049777679) (lf 1116999920441557020) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153036) (lf 136350046027806) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7047274567) (lf 9150593979034708475980) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422724115) (lf 3162439) (lf 747680009434742806) (lf 3422724115)) (node (lf 65424767508519) (lf 98963563241524) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 13422411848) (lf 119311307415701) (lf 119311307415701)) (node (lf 1067481769849749676) (lf 1130533258775068692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 33537050976269) (lf 3506545) (lf 1062940779444273190) (lf 33537050976269)) (node (lf 4094009373) (lf 138549404860494) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454570708) (lf 9150359766565317345310) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641205941) (lf 1130531063107223622) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 872488965) (lf 17114718399) (lf 936849886958518284) (lf 872488965)) (node (lf 1908901) (lf 12215148598) (lf 1908901) (lf 1908901)) (node (lf 48933166964805) (lf 1135006070465789968) (lf 48933166964805) (lf 48933166964805)) (node (lf 1843409) (lf 8265060179407863906358) (lf 1843409) (lf 1843409))) (node (node (lf 42334217674763) (lf 3195173) (lf 1098992667818098702) (lf 42334217674763)) (node (lf 131403384938639) (lf 1008893184392585246) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 139649520484396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 1130485978969063432) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801187861) (lf 3391829) (lf 8781541974282720559126) (lf 46732801187861)) (node (lf 828762948696850582) (lf 10939383872) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 65426915254295) (lf 14227767374) (lf 65426915254295) (lf 65426915254295)) (node (lf 61029808201775) (lf 1130504672546062372) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10551960982613777399822) (lf 3424633) (lf 972878682501349432) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 1008923970718318659) (lf 4228309023) (lf 4228309023)) (node (lf 2056413) (lf 783720898397323308) (lf 2056413) (lf 2056413)) (node (lf 69827109511223) (lf 1130533263338471512) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 6124994650483552600078) (lf 13221601413)) (node (lf 11745452171) (lf 14227767363) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 138546787237904) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892515) (lf 116553870327872) (lf 1892515) (lf 1892515))) (node (node (lf 112711552966797) (lf 3457327) (lf 8781325800401094754324) (lf 112711552966797)) (node (lf 31339638464533) (lf 963864889196724268) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 109963242962996) (lf 123159329734856) (lf 123159329734856)) (node (lf 1925227) (lf 1130534357481406472) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519248516) (lf 3490139) (lf 6789149506826970382372) (lf 954862087519248516)) (node (lf 499763) (lf 1135017065582231619) (lf 499763) (lf 499763)) (node (lf 999917878962176150) (lf 138552827412566) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 202317723697256) (lf 1130522264866586662) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 319523) (lf 3473791) (lf 9002983993249698086980) (lf 319523)) (node (lf 175926223011896) (lf 136347495825475) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369941) (lf 9150593961442522431532) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393817) (lf 138005084815476) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 9597689991) (lf 3260681) (lf 8560027918612425900046) (lf 9597689991)) (node (lf 11611234445) (lf 16644595832) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443753096) (lf 10469900316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564517) (lf 1144024264971239496) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863667727) (lf 3440955) (lf 6125057705276382412822) (lf 43433863667727)) (node (lf 134702859493557) (lf 954870335063883822) (lf 134702859493557) (lf 134702859493557)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 68727060930637) (lf 1130504671069667342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171532423) (lf 3178857) (lf 8707691956389057855526) (lf 118208171532423)) (node (lf 1564827) (lf 1135019264605519939) (lf 1564827) (lf 1564827)) (node (lf 12691792317210438565960) (lf 9371729701549977747484) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329300533) (lf 1130512371275055172) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15369347237) (lf 10939269136) (lf 1062968273274765400) (lf 15369347237)) (node (lf 117111747322053) (lf 15033171984) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338135) (lf 7822338317239982850094) (lf 6510338135) (lf 6510338135)) (node (lf 136905641238745) (lf 7305739390291907379208) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1597573) (lf 114852565098911132447113276) (lf 8560262102494514708488) (lf 1597573)) (node (lf 100617059360903) (lf 13087506460) (lf 1062977063327989864) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 1135001672419213328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 1116991671688085556) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 109960357789828) (lf 3326231) (lf 8560172033800502018062) (lf 109960357789828)) (node (lf 11142328850567594819598) (lf 783715955963707422) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 98967589650476) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927719) (lf 1144030862041055310) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3342663) (lf 7969822184643240591382) (lf 10134659219)) (node (lf 65425170161703) (lf 900819991971561526) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007206549) (lf 13422690376) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826572574827) (lf 1130493676490096662) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 85837127663780156267462668) (lf 3506547) (lf 9002893914660080746552) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 963886881576763476) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 8264961087021922041886) (lf 778333) (lf 778333)) (node (lf 139104664330421) (lf 118761215164443) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1409392645) (lf 17114800353) (lf 1044949472155336716) (lf 1409392645)) (node (lf 1908873) (lf 1335360) (lf 1908873) (lf 1908873)) (node (lf 48933166964745) (lf 109955995140112) (lf 48933166964745) (lf 48933166964745)) (node (lf 827427) (lf 100063074959414) (lf 827427) (lf 827427))) (node (node (lf 42334217707533) (lf 3326245) (lf 8781623034677966864398) (lf 42334217707533)) (node (lf 1466419) (lf 1116999920575774750) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 109962840309806) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282160193960349040712) (lf 882790748243132424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182981059645083369476) (lf 3408215) (lf 1044949472826425366) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 117660831105088) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 16643981390) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 110621361574202983892762670) (lf 114360216412196) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14966579351) (lf 3219847) (lf 8560181070686570725444) (lf 14966579351)) (node (lf 8523341855) (lf 1135024764781297750) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 819749695416352812) (lf 1728715) (lf 1728715)) (node (lf 69826975260727) (lf 1130533264412213352) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 936831195394785294) (lf 7231862348606289805445)) (node (lf 1417261) (lf 14362001475) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1135043453861691408) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 139646433083456) (lf 1990851) (lf 1990851))) (node (node (lf 918828892453707914) (lf 3391797) (lf 936849887495389204) (lf 918828892453707914)) (node (lf 93089501971846011145191444) (lf 107213927350316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 117659824472116) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906726091) (lf 1130494775330652172) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836371463) (lf 3375457) (lf 936856485638996004) (lf 47830836371463)) (node (lf 516147) (lf 954875276826345539) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 1130537658029604902) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368227) (lf 13086867491) (lf 1062957272118689860) (lf 1368227)) (node (lf 614467) (lf 10469212176) (lf 614467) (lf 614467)) (node (lf 8389369885) (lf 7527091332868290822190) (lf 8389369885) (lf 8389369885)) (node (lf 66528440164409) (lf 8707529810309797806088) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 936839991487938574) (lf 10134610055)) (node (lf 11611185293) (lf 17046683683) (lf 11611185293) (lf 11611185293)) (node (lf 99740291179273090748661770) (lf 94568603549726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241477) (lf 1135017065582559304) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 3408193) (lf 936838892513165334) (lf 783713206178758790)) (node (lf 134702859460757) (lf 1135002774548742190) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 139650191573046) (lf 48933972254741) (lf 48933972254741)) (node (lf 68726792233005) (lf 114359612325902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963857191810515078) (lf 3342697) (lf 8707745999584586399782) (lf 963857191810515078)) (node (lf 2056371) (lf 116561319460942) (lf 2056371) (lf 2056371)) (node (lf 12691900407449987481672) (lf 7822338307344378200092) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 112434528969722038816768052) (lf 972885282054144068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99517413499013) (lf 112163272884240) (lf 1062977069367787624) (lf 99517413499013)) (node (lf 125907571875973) (lf 17046683664) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376054863) (lf 1116988373153202222) (lf 6376054863) (lf 6376054863)) (node (lf 16711884985) (lf 936856483759947784) (lf 16711884985) (lf 16711884985)))))) (node (node (node (node (node (lf 548869) (lf 1040507) (lf 936857583271591944) (lf 548869)) (node (lf 10846928735012479320070) (lf 123156241842192) (lf 1099008065410072684) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 1116978477548142608) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523603999) (lf 7379517383576880857140) (lf 8523603999) (lf 8523603999))) (node (node (lf 13356032135) (lf 3457297) (lf 747675611388231694) (lf 13356032135)) (node (lf 130304812884133) (lf 783715955829489692) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 109961766567966) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 112157702864972) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3547567) (lf 7305658333195195957270) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 918833285130903604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 14362001472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 130307900154029) (lf 1130493676355878932) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 237595) (lf 3211631) (lf 1062963872409681958) (lf 237595)) (node (lf 4362575925) (lf 123151745400899) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930391) (lf 9298113862040845713436) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664576213) (lf 1130534361507938372) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1204363) (lf 2089087) (lf 8707908112678497615880) (lf 1204363)) (node (lf 15637733541) (lf 11543273516) (lf 15637733541) (lf 15637733541)) (node (lf 127008023044231) (lf 95665028186128) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101321425) (lf 100060793143350) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476770955) (lf 3490077) (lf 8707754993589701623822) (lf 11476770955)) (node (lf 12819226791) (lf 918823944785068062) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 11543363628) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257863) (lf 1117015860944175200) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161436819) (lf 3490125) (lf 7969876227838769135638) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 1008913531129298998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 116561923440716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826572574799) (lf 138002669158422) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14832607389) (lf 3162487) (lf 972891881070067768) (lf 14832607389)) (node (lf 1135011022027194524) (lf 116555749425219) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 778315) (lf 7896125284738862252062) (lf 778315) (lf 778315)) (node (lf 9150688575524852891828) (lf 138004280246376) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4630814725) (lf 17047716064) (lf 1062926485793112076) (lf 4630814725)) (node (lf 7181017131) (lf 13423370312) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745161) (lf 918844280247222288) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925349) (lf 1144014369366868022) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136196747268) (lf 3326247) (lf 6051207677487115059220) (lf 81000834017453136196747268)) (node (lf 12148170899) (lf 819749701120606252) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879339946054) (lf 123156980039726) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712016103) (lf 138002669043720) (lf 16712016103) (lf 16712016103))) (node (node (lf 117108525670533) (lf 3277145) (lf 8707836062781040951318) (lf 117108525670533)) (node (lf 1405189058732695604) (lf 138549404860480) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 122610110881991) (lf 14227996756) (lf 122610110881991) (lf 122610110881991)) (node (lf 131407344877742) (lf 1130537657895387172) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1294492) (lf 3473789) (lf 972891881875374148) (lf 1294492)) (node (lf 17114325167) (lf 123158389456992) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956932425629850) (lf 900814488709169196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 65427854778423) (lf 1130537662727225452) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 675618017350172686) (lf 4764803079)) (node (lf 59926403915789) (lf 15033983072) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 100066027552796) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1135030259721961536) (lf 7852597349) (lf 7852597349))) (node (node (lf 17043571204103) (lf 3506487) (lf 1071971070456479764) (lf 17043571204103)) (node (lf 101716973740197) (lf 95668450885678) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 139650057355316) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 1130531059214909452) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044239291965458) (lf 3514795) (lf 1044949473765949476) (lf 10256777044239291965458)) (node (lf 94905178124558540946620442) (lf 1008918473160097859) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526963769431) (lf 138555109113976) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867123) (lf 1130522266074546232) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 55528894341157) (lf 548880) (lf 114362497810502) (lf 55528894341157)) (node (lf 1728707) (lf 12214255632) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 1116988373153087534) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164280) (lf 6789140484234552836104) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 548871) (lf 2056435) (lf 9002902895471056437256) (lf 548871)) (node (lf 88859811120685952352403462) (lf 136352529055760) (lf 134154378199156) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 819741997224149008) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321375) (lf 900818886755680308) (lf 15101321375) (lf 15101321375))) (node (node (lf 1188959098322862084) (lf 3195157) (lf 7969822180245194080270) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 85767142006812) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285601153092) (lf 117658348077086) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1892455) (lf 9371900864724097204300) (lf 1892455) (lf 1892455))) (node (node (lf 149534722326536) (lf 3260741) (lf 8707610882799672016918) (lf 149534722326536)) (node (lf 31339772796967) (lf 1008905283517022260) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 16912449600) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127393965) (lf 1130512368053829652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269907) (lf 3408241) (lf 8560262118987189125158) (lf 1269907)) (node (lf 4094074925) (lf 13087146062) (lf 4094074925) (lf 4094074925)) (node (lf 136903762026697) (lf 9372080982320913285148) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104933028053) (lf 972886381565771846) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1597587) (lf 14093884496544902398014) (lf 6789140486433576091660) (lf 1597587)) (node (lf 12416508041) (lf 12080930868) (lf 12416508041) (lf 12416508041)) (node (lf 8486466154191170060422) (lf 98960341893136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 900819988549009462) (lf 15101272273) (lf 15101272273))) (node (node (lf 7453250302387237781643) (lf 3473695) (lf 1044949472289554446) (lf 7453250302387237781643)) (node (lf 16040452239) (lf 107212987547678) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132676) (lf 11543642156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 138005084799003) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 3440975) (lf 936857584211116054) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 1135007172595253302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587207) (lf 136353133035596) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826438324271) (lf 1130537656955863062) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10551816850382935736334) (lf 3309943) (lf 1098992670636671032) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 1144030864524427348) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 1144001175227056158) (lf 1827037) (lf 1827037)) (node (lf 66528440377431) (lf 13959610395) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 7969660050658608447502) (lf 13221568645)) (node (lf 11745468587) (lf 639043) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 1135019264605519888) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 112157702848576) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3522861) (lf 936831195797438484) (lf 95118293049477)) (node (lf 16308920467) (lf 918841537910636588) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879339913230) (lf 139649654702126) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15638241481) (lf 1130522262853320712) (lf 15638241481) (lf 15638241481))) (node (node (lf 954848892909928580) (lf 3391835) (lf 1044917584841736214) (lf 954848892909928580)) (node (lf 16711622837) (lf 963880284506996808) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 123159664394326) (lf 122609976533143) (lf 122609976533143)) (node (lf 1657386792662171752) (lf 1130512369261789222) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1835164) (lf 3383707) (lf 114362363592772) (lf 1835164)) (node (lf 1441187619047702584) (lf 1144037461594194016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 8265060173910305767468) (lf 8389402717) (lf 8389402717)) (node (lf 113039213249465437307715638) (lf 138004547944556) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 2617434119) (lf 3178761) (lf 7305649321597894688782) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 1597552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560226109437932765320) (lf 10469621788) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693637) (lf 954873077803106376) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789811215) (lf 3309881) (lf 9002983966861419020308) (lf 43432789811215)) (node (lf 134702322573477) (lf 95668451000366) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 12214452278) (lf 14430134419) (lf 14430134419)) (node (lf 68726792478765) (lf 1130493675953225742) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118208171532435) (lf 3228003) (lf 114360216109092) (lf 118208171532435)) (node (lf 2056381) (lf 112163273179212) (lf 2056381) (lf 2056381)) (node (lf 66526426865737) (lf 783712102304301084) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727597867093) (lf 1130537659237564472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88255274414894044026257412) (lf 94568939094032) (lf 1062958371630317638) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 638992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 900815590502498350) (lf 14832738461) (lf 14832738461)) (node (lf 16712114409) (lf 936839991085285384) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347516) (lf 1071971069651173384) (lf 1138821)) (node (lf 12282290311) (lf 139646432993296) (lf 1062968267234967640) (lf 12282290311)) (node (lf 56630151012359) (lf 1134993975837704208) (lf 56630151012359) (lf 56630151012359)) (node (lf 1843297) (lf 9298059832039456702516) (lf 1843297) (lf 1843297))) (node (node (lf 1188989885118226436) (lf 3162391) (lf 7305793436785970806798) (lf 1188989885118226436)) (node (lf 11142328850567594852390) (lf 1134992876326379548) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249124504285601103884) (lf 138549069316126) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7047274535) (lf 9298167931624653324364) (lf 7047274535) (lf 7047274535))) (node (node (lf 5570207763) (lf 3211591) (lf 7231952421693516349462) (lf 5570207763)) (node (lf 65424767508503) (lf 1116991674574110772) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 116561655005256) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298226494919463764140) (lf 1130534358286712852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478020865789331144716) (lf 3539313) (lf 7305793459875714990136) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 138546787237955) (lf 8389107757) (lf 8389107757)) (node (lf 1117012018962530504) (lf 7895990176750040891422) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641074869) (lf 1130533262130511942) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1409359877) (lf 1148555359906676926) (lf 7969822179145682452492) (lf 1409359877)) (node (lf 15637880997) (lf 12214362166) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 954863182198259728) (lf 57729259987013) (lf 57729259987013)) (node (lf 843877) (lf 918834387058524214) (lf 843877) (lf 843877))) (node (node (lf 15944059559941) (lf 3227941) (lf 114358739714062) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 1008913529518686238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 98967723868206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642341) (lf 1130493675550572552) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801122309) (lf 3424597) (lf 9002902903167637831702) (lf 46732801122309)) (node (lf 855785096552431766) (lf 5235040320) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003847) (lf 14362001486) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826438094895) (lf 1130511269615927332) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86441664369572064459407374) (lf 3449251) (lf 1062950675048923192) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 1008923977362178134) (lf 8523341879) (lf 8523341879)) (node (lf 1827027) (lf 7822230229749414133804) (lf 1827027) (lf 1827027)) (node (lf 66528440279095) (lf 1130534362850115672) (lf 66528440279095) (lf 66528440279095)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 6789077437138304417806) (lf 11074183301)) (node (lf 15772016811) (lf 14228676692) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 139646433083408) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 123151745400896) (lf 1990891) (lf 1990891))) (node (node (lf 774704907278172292) (lf 3506479) (lf 675621315885056020) (lf 774704907278172292)) (node (lf 64325255864357) (lf 1008900885470511148) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027423944) (lf 112162266251316) (lf 14027423944) (lf 14027423944)) (node (lf 7449976939) (lf 1130537656016338952) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3539291) (lf 936839992964333604) (lf 1237015)) (node (lf 499755) (lf 1144024264971190339) (lf 499755) (lf 499755)) (node (lf 972895731106496662) (lf 139652339056726) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1990771) (lf 1130531060959739942) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 3506559) (lf 972885279571116100) (lf 352291)) (node (lf 1597507) (lf 138549404860528) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 9298167914032467279916) (lf 6241820701) (lf 6241820701)) (node (lf 66528440393785) (lf 936825697433911304) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 6789149494732342476814) (lf 10134560903)) (node (lf 15906218155) (lf 16912769148) (lf 15906218155) (lf 15906218155)) (node (lf 1663051) (lf 136349911810076) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 9150548940839411433544) (lf 6778560549) (lf 6778560549))) (node (node (lf 81604190059559036492267526) (lf 3473723) (lf 6789140491931134230550) (lf 81604190059559036492267526)) (node (lf 101716973625493) (lf 1008901984982138926) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 12214730806) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727060930605) (lf 1130511268139532302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782210711) (lf 3211625) (lf 7305793449980110340134) (lf 118209782210711)) (node (lf 2056383) (lf 1144026466477916236) (lf 2056383) (lf 2056383)) (node (lf 12691900407449987498068) (lf 819740899323330588) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727329169461) (lf 114362363895876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12148056197) (lf 4496818192) (lf 1071975472529522776) (lf 12148056197)) (node (lf 125907840344261) (lf 917520) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338127) (lf 8265060175009817395246) (lf 6510338127) (lf 6510338127)) (node (lf 136905641107641) (lf 936849886690082824) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1138823) (lf 16980549869) (lf 8707836055084459556872) (lf 1138823)) (node (lf 127005875364007) (lf 10940039198) (lf 1071986461606002796) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 819750793317302288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 193520556818524) (lf 1135006070466002996) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1138699) (lf 3375389) (lf 8781532962685419290638) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 783713201077731358) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871693) (lf 100067101294636) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798663) (lf 1117010363385823310) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 3293515) (lf 8560117995003019984918) (lf 12013707411)) (node (lf 65424633159703) (lf 918834384642531382) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 136352864600136) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856929871) (lf 747682760361295894) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10537312397) (lf 3195253) (lf 936857586492817464) (lf 10537312397)) (node (lf 16980091061) (lf 1008922875703066708) (lf 16980091061) (lf 16980091061)) (node (lf 761939) (lf 9371765731446508404766) (lf 761939) (lf 761939)) (node (lf 134705544077493) (lf 118761215713368) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483134469) (lf 16980582625) (lf 1071971069919608844) (lf 2483134469)) (node (lf 15637880969) (lf 548928) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 5235015696) (lf 57729259986953) (lf 57729259986953)) (node (lf 843843) (lf 1116992771199713334) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 3162407) (lf 972855592757166094) (lf 42334217805837)) (node (lf 3691421747) (lf 1134996726899245086) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556239) (lf 112161863598126) (lf 61028197556239) (lf 61028197556239)) (node (lf 13282196222757368004680) (lf 1130511267736879112) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516339626131) (lf 3424599) (lf 1062963871335940118) (lf 99516339626131)) (node (lf 66524279136309) (lf 123156241842240) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 16912449614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 138002669273124) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12819095695) (lf 3375485) (lf 8707755023276515573828) (lf 12819095695)) (node (lf 12819292335) (lf 1135024766928781398) (lf 12819292335) (lf 12819292335)) (node (lf 2056403) (lf 8264961094718503436332) (lf 2056403) (lf 2056403)) (node (lf 65428660084791) (lf 1130534363923857512) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1105927) (lf 3326211) (lf 7969669057857863204878) (lf 1105927)) (node (lf 24741897609229) (lf 14362894422) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 86871887822876) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 116555749425216) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707908) (lf 3424565) (lf 9002839851673342902292) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 1135001675037114412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 15906726059) (lf 1130504670935449612) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447049751) (lf 3408225) (lf 7969876235535350530084) (lf 47832447049751)) (node (lf 516139) (lf 954875284275494988) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 139653010145376) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662515) (lf 137999850324006) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 116561319460899) (lf 972891882009591878) (lf 1400995)) (node (lf 680003) (lf 10603446288) (lf 680003) (lf 680003)) (node (lf 15101305045) (lf 8264961095818015064110) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077785) (lf 6124994647185017716744) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 7969741115451901263886) (lf 11208351879)) (node (lf 15906218149) (lf 17046986878) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 95668115193886) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 1144024264971518024) (lf 15638241445) (lf 15638241445))) (node (node (lf 86871016292486) (lf 3440961) (lf 7969732112650693017622) (lf 86871016292486)) (node (lf 134702322458773) (lf 1135014320159031342) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 13422362688) (lf 64327403610133) (lf 64327403610133)) (node (lf 110016382146554406048989228) (lf 1130522263255973902) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386419851410) (lf 3195245) (lf 936857585284857894) (lf 963870386419851410)) (node (lf 1400987) (lf 117658683621454) (lf 1400987) (lf 1400987)) (node (lf 123709622509781) (lf 85769423798300) (lf 123709622509781) (lf 123709622509781)) (node (lf 112434676557187076642734132) (lf 972885279906660420) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 125906229502117) (lf 5235040272) (lf 1071984268622545000) (lf 125906229502117)) (node (lf 125908377247941) (lf 819740897712504848) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604055) (lf 1135002771931119662) (lf 8523604055) (lf 8523604055)) (node (lf 136904835801273) (lf 7969876220142187741192) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 90119) (lf 1007731) (lf 7969885227341442498568) (lf 90119)) (node (lf 10847144912193109418018) (lf 10939662352) (lf 129756331688044) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 1134992876326060048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 105785658228184424395685918) (lf 819754093462863924) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 7305658333200028598407) (lf 3490065) (lf 7231952417295469838350) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 89620667170844) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 112160789856286) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547813) (lf 1144026463994495052) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3178821) (lf 936839992024809494) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 954862087988478004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 15033172032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127590605) (lf 1130494775867523092) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 253979) (lf 3244399) (lf 1071971071664439334) (lf 253979)) (node (lf 4362575917) (lf 123158389325902) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 1008892085954936860) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576181) (lf 138001863589956) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1335435) (lf 69826438225983) (lf 9003074032256896827400) (lf 1335435)) (node (lf 1515687) (lf 11677319203) (lf 1515687) (lf 1515687)) (node (lf 1035945575462789314) (lf 1116988373152940048) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1843423) (lf 1008906378532094006) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3522845) (lf 8781541969884674048014) (lf 13624254603)) (node (lf 11745419407) (lf 918841536971112478) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629957) (lf 116559775957036) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257831) (lf 1135030259722092640) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3539277) (lf 8560172038198548529174) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 100066497790006) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 117661435084876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826572574767) (lf 1130531059885998102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8117414155484147122316) (lf 3211639) (lf 1044949475108126776) (lf 8117414155484147122316)) (node (lf 1564735) (lf 116561319690324) (lf 1564735) (lf 1564735)) (node (lf 778267) (lf 8265060166213724373022) (lf 778267) (lf 778267)) (node (lf 9298262528114529304756) (lf 138004548681836) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9463472261) (lf 17047683296) (lf 6124985643284297842702) (lf 9463472261)) (node (lf 3154468875) (lf 13690830915) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614661) (lf 109956397858832) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990885) (lf 1144024264971190336) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3309867) (lf 6124994653782087483412) (lf 95118293049483)) (node (lf 16308936883) (lf 94568939257900) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423038629232654) (lf 11677859886) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15638257865) (lf 972852292208517128) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136348821) (lf 3293529) (lf 9002983967960930648086) (lf 117110136348821)) (node (lf 12416639157) (lf 138546787147840) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881943) (lf 136353669906516) (lf 122610110881943) (lf 122610110881943)) (node (lf 139654017663150) (lf 137999716106276) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 15033680028) (lf 3506557) (lf 1044949475913433156) (lf 15033680028)) (node (lf 17114325151) (lf 1135030262339436640) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 7822320301741961707564) (lf 1810525) (lf 1810525)) (node (lf 113039213253971786519593046) (lf 129750291808283) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 6125057700878335901710) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 917539) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 10469507100) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 1144037459110920256) (lf 7047258181) (lf 7047258181))) (node (node (lf 25839664226311) (lf 3178809) (lf 1098992668220751892) (lf 25839664226311)) (node (lf 101716973740181) (lf 918829992434565166) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 12214337590) (lf 16309199059) (lf 16309199059)) (node (lf 68727060930667) (lf 1130533258238197772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10256777044238822162438) (lf 3539297) (lf 1062963872275464228) (lf 10256777044238822162438)) (node (lf 1564861) (lf 1008918479804039244) (lf 1564861) (lf 1564861)) (node (lf 66526426882121) (lf 139654620758136) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306159701) (lf 1130531062167699512) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10773132750418740527108) (lf 1597456) (lf 8560262136579375169606) (lf 10773132750418740527108)) (node (lf 1613893) (lf 524304) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 1135002771931004974) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466033208) (lf 936838891573641224) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 548883) (lf 2056427) (lf 972891877848842248) (lf 548883)) (node (lf 12282355879) (lf 138546787147792) (lf 8707908156658962727000) (lf 12282355879)) (node (lf 56630151028807) (lf 86865713807376) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114587351) (lf 7822320306140008218676) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205138888510980100) (lf 3277077) (lf 8560117990604973473806) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 1008895937198424092) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249052438445024641036) (lf 123155906297886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449944167) (lf 9371909871923351961676) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3293509) (lf 8781397859094644441110) (lf 1204243)) (node (lf 65425170178103) (lf 1008905279020490804) (lf 65425170178103) (lf 65425170178103)) (node (lf 121510599237829) (lf 17046683712) (lf 121510599237829) (lf 121510599237829)) (node (lf 1135037413930598604) (lf 1130522263658627092) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269899) (lf 3457393) (lf 8707836071577133973542) (lf 1269899)) (node (lf 4094074909) (lf 136350381572174) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930377) (lf 7379472335485979164702) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028021) (lf 1130522267014070342) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544365527102) (lf 936838891842076684) (lf 7158066364012550996100)) (node (lf 1515685) (lf 12080144436) (lf 1515685) (lf 1515685)) (node (lf 1035945575395639430) (lf 954862082686615568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101272273) (lf 9150485880549023481910) (lf 15101272273) (lf 15101272273))) (node (node (lf 1155085) (lf 3490079) (lf 1062963870799069198) (lf 1155085)) (node (lf 131403384971431) (lf 954852741804097566) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 136350985551916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071984270166769830) (lf 1130481580922486792) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 46732801122323) (lf 3457359) (lf 8560181045397803286550) (lf 46732801122323)) (node (lf 855785096552530086) (lf 1144014371850010678) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65426915254343) (lf 138552156323916) (lf 65426915254343) (lf 65426915254343)) (node (lf 61030076637231) (lf 137998776582166) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10551960965571011592206) (lf 3342711) (lf 114361558286392) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 1144030866671910996) (lf 8523358271) (lf 8523358271)) (node (lf 1810643) (lf 9371909846634584522782) (lf 1810643) (lf 1810643)) (node (lf 66528440377399) (lf 16846028918) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 8559955861018387841038) (lf 10000375941)) (node (lf 11611234443) (lf 1597518) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 7516831760) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990887) (lf 1135019264605519936) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3359023) (lf 7969669061156398088212) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 94568939372588) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 100067638165556) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712016073) (lf 1130531058946473992) (lf 16712016073) (lf 16712016073))) (node (node (lf 954862087519248530) (lf 3440987) (lf 1062931983351250966) (lf 954862087519248530)) (node (lf 136351858475188) (lf 109962102440008) (lf 136351858475188) (lf 136351858475188)) (node (lf 999917878962176198) (lf 14362214486) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 202317723713644) (lf 114360350629926) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1335331) (lf 3408255) (lf 8560262135479863541828) (lf 1335331)) (node (lf 175926223028284) (lf 1144037463741677664) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321693) (lf 8265096202707324796972) (lf 6510321693) (lf 6510321693)) (node (lf 2039929) (lf 1130537662861443182) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 936838891976294414) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 16644333688) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262138234951729288) (lf 116558702215196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 109958679609416) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863553039) (lf 3359035) (lf 8707908119275567382548) (lf 43433863553039)) (node (lf 134702322573461) (lf 95662746656814) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 116560447045686) (lf 16309182611) (lf 16309182611)) (node (lf 68727060930661) (lf 747682759824424974) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 118209782145171) (lf 3309923) (lf 1062939679932645412) (lf 118209782145171)) (node (lf 1564851) (lf 1117004868713644108) (lf 1564851) (lf 1564851)) (node (lf 66526963769417) (lf 783712104586002460) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727597867061) (lf 138001058283576) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12148121765) (lf 98966985670672) (lf 1098987168649347142) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 14227767312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353181) (lf 9371846805035894243374) (lf 16980353181) (lf 16980353181)) (node (lf 16712114393) (lf 8707610875103090622472) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 1204357) (lf 14020088513050675216444) (lf 1098992667415445512) (lf 1204357)) (node (lf 15503646887) (lf 10940022812) (lf 1098997064253997144) (lf 15503646887)) (node (lf 98531217821735768226848834) (lf 900814488306286608) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1585320401457348696) (lf 9371846808334429126708) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490004103) (lf 3277079) (lf 936856484162600974) (lf 13490004103)) (node (lf 11142328842320922066958) (lf 1144003926019784732) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724082885) (lf 139648580960286) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986864231) (lf 1144026463994773580) (lf 7986864231) (lf 7986864231))) (node (node (lf 3422740499) (lf 3260743) (lf 7305739397988488773654) (lf 3422740499)) (node (lf 65424633258023) (lf 1135014320561684532) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 117661166649416) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135037413527748780) (lf 1130537656821645332) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10478164998020038606868) (lf 3359091) (lf 936856486981173304) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 139648916504654) (lf 8389107741) (lf 8389107741)) (node (lf 1117015867454570696) (lf 9150368773764572102686) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664461525) (lf 1130537660177088582) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483101701) (lf 17114833145) (lf 936857583540027404) (lf 2483101701)) (node (lf 1515657) (lf 13087719478) (lf 1515657) (lf 1515657)) (node (lf 40136939708425) (lf 1116992771199516688) (lf 40136939708425) (lf 40136939708425)) (node (lf 942181) (lf 9371864823832450269238) (lf 942181) (lf 942181))) (node (node (lf 24740957921293) (lf 3260709) (lf 8560262105793049591822) (lf 24740957921293)) (node (lf 1433773) (lf 89620801781790) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898083468) (lf 100067235512366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642313) (lf 1130494775062216712) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182836931262867980292) (lf 3539285) (lf 891795197510860822) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 116559171977280) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 65426780905495) (lf 15033172046) (lf 65426780905495) (lf 65426780905495)) (node (lf 110621361578709332567834670) (lf 891802896575283236) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671546511) (lf 3539321) (lf 936857587298123844) (lf 10671546511)) (node (lf 4228243487) (lf 117660831318102) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 8264952087519248678956) (lf 1827019) (lf 1827019)) (node (lf 66528440148023) (lf 1130537661385048152) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 7231799294908138962958) (lf 13221666949)) (node (lf 15771984011) (lf 14362001443) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 1117009263874179088) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 136347495546944) (lf 1925315) (lf 1925315))) (node (node (lf 918820095354028164) (lf 3522863) (lf 936838892378947604) (lf 918820095354028164)) (node (lf 64325255864341) (lf 1008913530458210348) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097868) (lf 12080234548) (lf 15034097868) (lf 15034097868)) (node (lf 7315742795) (lf 137997837058056) (lf 7315742795) (lf 7315742795))) (node (node (lf 47830836371475) (lf 3162463) (lf 936849888569131044) (lf 47830836371475)) (node (lf 499739) (lf 112155421147203) (lf 499739) (lf 499739)) (node (lf 999917878962077846) (lf 15033303136) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 417827) (lf 3539327) (lf 8707908145663846449220) (lf 417827)) (node (lf 565315) (lf 1144050655733727352) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 819750793988456494) (lf 8389369933) (lf 8389369933)) (node (lf 66528440295513) (lf 936826796945555464) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 7231871352502177021966) (lf 11208302727)) (node (lf 130303739125925) (lf 16912449603) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 138548935098396) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 9298122893429356281928) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 3350935) (lf 7231862349700968775702) (lf 96217938911371)) (node (lf 134702591025301) (lf 95668451278894) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 136351656640566) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722466349) (lf 891797947900542990) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145159) (lf 3260777) (lf 936856485773213734) (lf 118209782145159)) (node (lf 1466539) (lf 1144026463994478659) (lf 1466539) (lf 1466539)) (node (lf 12691900403601495457864) (lf 1134992876326354972) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434676557187077582389300) (lf 138002669535300) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15369412773) (lf 112161125400592) (lf 1098997070293794904) (lf 15369412773)) (node (lf 112713432342661) (lf 16643981328) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523620447) (lf 918829989012013102) (lf 8523620447) (lf 8523620447)) (node (lf 16712016089) (lf 7969822176946659196936) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1204359) (lf 16980549853) (lf 8781623031379431981064) (lf 1204359)) (node (lf 8486322024707295297670) (lf 10603749406) (lf 1099008059370274924) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 95661806960656) (lf 127008023060679) (lf 127008023060679)) (node (lf 193520556818520) (lf 8265096207105371308084) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1006739467) (lf 3391773) (lf 936857583674245134) (lf 1006739467)) (node (lf 11745452199) (lf 819744752982736926) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301381) (lf 11543248940) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798631) (lf 1117015860944044110) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 3375437) (lf 828744802727559190) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 100060793167926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 138551887888456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856929839) (lf 1130494776001740822) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12684861589) (lf 3277173) (lf 7969885253729721565240) (lf 12684861589)) (node (lf 12684992669) (lf 1008922871206674499) (lf 12684992669) (lf 12684992669)) (node (lf 761931) (lf 1008893184392560670) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 118761215451224) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4630618117) (lf 139654890193120) (lf 1098992667683880972) (lf 4630618117)) (node (lf 1044936279761125512) (lf 1597504) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745221) (lf 116553870213136) (lf 57730333745221) (lf 57730333745221)) (node (lf 942147) (lf 8265105215404137693238) (lf 942147) (lf 942147))) (node (node (lf 80999653353768227677749252) (lf 3211559) (lf 8781695092272004923406) (lf 80999653353768227677749252)) (node (lf 3557187603) (lf 1134993975838007326) (lf 3557187603) (lf 3557187603)) (node (lf 61029271330887) (lf 11677581358) (lf 61029271330887) (lf 61029271330887)) (node (lf 13282196226605860044872) (lf 891797947497889800) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117108525670547) (lf 3490135) (lf 1071971070590697494) (lf 117108525670547)) (node (lf 66524816023607) (lf 123151745310784) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038389123694614) (lf 17046683726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203773452463) (lf 1130522264732368932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14966579343) (lf 3391869) (lf 8781541999571487998020) (lf 14966579343)) (node (lf 12819292319) (lf 1144031966183538774) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 9297978762848117375020) (lf 1728667) (lf 1728667)) (node (lf 69826975162455) (lf 1130537662458789992) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 8559964868217642598414) (lf 1006706695)) (node (lf 59926403964965) (lf 15033172003) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 94568469331996) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 1135023662652096576) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3359031) (lf 972891878654148628) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1135014320024813612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 12080513076) (lf 5839167571) (lf 5839167571)) (node (lf 16040943819) (lf 1130512367516958732) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832446984199) (lf 3440993) (lf 936857585150640164) (lf 47832446984199)) (node (lf 516123) (lf 963882476215304259) (lf 516123) (lf 516123)) (node (lf 48934106603593) (lf 16643981424) (lf 48934106603593) (lf 48934106603593)) (node (lf 16309182643) (lf 1130511270958104632) (lf 16309182643) (lf 16309182643))) (node (node (lf 1466531) (lf 117660831105059) (lf 1044949476047650886) (lf 1466531)) (node (lf 1614019) (lf 11543085072) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 918829986595995694) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077753) (lf 7305586267904576503816) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 8560036925811680657422) (lf 13355835527)) (node (lf 12684992653) (lf 17046683715) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 98966650126366) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 9372062992111659581512) (lf 16443613413) (lf 16443613413))) (node (node (lf 95667109314694) (lf 3473729) (lf 8560027923010472411158) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 819754099167117364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327672045637) (lf 13690830912) (lf 64327672045637) (lf 64327672045637)) (node (lf 110016824868412175078228012) (lf 1130531059349127182) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 963870385950048390) (lf 3244397) (lf 7969885243834116915238) (lf 963870385950048390)) (node (lf 2056363) (lf 117653516173379) (lf 2056363) (lf 2056363)) (node (lf 119311441764553) (lf 1144000075715428380) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104933028083) (lf 1130522266879852612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 125906229436549) (lf 116559171977232) (lf 1099005866386817128) (lf 125906229436549)) (node (lf 117111747289221) (lf 85766202163216) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 8265096203806836424750) (lf 6376054815) (lf 6376054815)) (node (lf 1121530463204868280) (lf 8560172030501967134728) (lf 1121530463204868280) (lf 1121530463204868280)))))))
set_option maxRecDepth 524288 in
private def p39787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121c2d485a506c20d6c045806100c61f9446e832311be23844358861131626643a986b30d6a1f743ac923491bb0ecc1d483b5074e019402f87d70f6e1d4c4c5886b1252133438c8d0f11b7202c9788834914313ec09d8573259e22323f2c06100c6019402f800d000219b41f7890910a2250c2bd832311be238c472886b10c6219c4d8892d127e133429f874b0ae613e43f2457b8f5e1ed491a42e185c24b7a187c35d06a2003400380011b3d0b866c6830f0116121c961857b09f213ec23c85a90b4a167c1d4800d0016001c00088db05c219b437a83ef1212242c487885110a6216c474887d11720d1406281e911410b86045857b09f213ec1b0835b06a20184032805f10364b944de89c3099a21ac43187211272265c46e853f0eb20b8246dc08b06a20d6c1b083a90b4a16a424384792586363418788db1b4e4bea46dc57b09f213ec030806500be262c4c6886b10c224a449c899711b6133429f87590e420b862bc9235128e19d442d82e111da0d126d3c08b090e15ec27c84fb0b5216940308065001a000433683ef1212242c428885311d2250c4bf83450af21bfc29f8265256d367e43d8909018a0fbc33a82689b1b4b7c1ad85a50b52121c23c92c325c619c433686670b3e0d841a88d8d2496206a6c6c35b0b4a16a4243847925864b8c3368667011615ec27d859f08ea0f9c1d483b506be0d44057806500be1d4c4c5898d10d6218444f81971b3e369c6c6457b801a00042bd92d107d94bf64dd8908a5c7022c030806300ca003400083ef121221444a192e30af1369e40583b3076a0e9c49484cd0e324b2c41a860b0c26369a6cfc6e525fa0ecc1d483b5074e019402f8929099a1c64687880b106a182c3098d9ea5c74b8c3e287bd24694bf6435898b25f71d3c3a98721258d4be600680010cda1bf497bc3ef12fe26a44854d8d9ca212d496b85ed1b194bd64ad92f3939a24e295bc2e1256e24e2978c60f0c263232977d28f12b94bb6432892ea5d7270446452e990d6256c30e52e7a4922572972c36106a2022c0308065125224b44358863137a24f440d853f09f24b4a971c32325b614fa970c965127d4b0e96192df8752342296ec86312794b0e2cf92c310d6256c1e952db927e259447252c38b3e4b0c432896107a54b66006800b000219d41f781eb2593243c4ac88b8a587022c243859f0b4a16a423c92c300be019449484cd0e424b1c4cb893906c20d6c030898f25920c3c29f92d309f21d649669234a5af17ac25a52d58d9e11ca969c00d00020fb42bb92d192124b3e4dd894291430d7c1ad835105c2065c46e89b5114148d6006800b00020fbc3209235120d4b264c7808b090e167c2d285a908f24b0c02f80651252133439092c711be0d6c030806306464b24966c66d0ea54b2604584870b3e16942d4847925861c84963871908ea0f9c1d983a9076a0e9c1b0835f06a202bc006800b00020fbc4838909109a21444b489430c821ef43ab857709f64b24372861d12ba218444f89bf032e205c9658e51101620d430786131b494b2e25a85ad0b6617ac2f688351b194b264c78752a58f0034000866707de1af4962c909137625d2961c36106b60184031806500be003400580010ad618741f6895b12c2241c4358865109a237c4948997131e25a4266872125821d4c33686410f5e1d643f08322a5831f8c3eb832290d302dc91381090b36167c4448869098d4afe3b78391102d4af636c8710a577272c3a752b991ba26d44e152b7939a236295ac6790f42193c36852b38c9e19543a052b18c8619143a052afa452271a956c72510524aae3a889cb939627344c552a990ca263a93cc39324f14a9e91d89bc90532014300872510514a561c79294a54b0cdc951c37705694a860ee81df070121a64348930a46720143929232a53f26e4483529d88fe171294dc80907421c3441152659006499294cc01501f94a5e03d80fca52b200c2ed876f102d499e1d49266a52721944428108a52323ec947c9c1113d4a3693683caa5172404084888790ce221a944c8fb250f270446d528587c60f942e252838ac2137c283528189be14f293fc0d103f60a22925d24b0ea549f609487630a4549ee37a826ca4f3176c37a8818a4ef0b0c9394d7987160e246bc52758c064912939c24d07320e02938c1850bb6065a937c80306821dbc1e5881524db492447d523990060e5437a874f131626344358861125226fc40c859b247149ae1a08cd2a4d30e640f782889bb30eac1d48dd8a4cf0af419052658bb6205a931c685080d4986458925f937222f23a4d22f07a11d1e3a3864d0e914976076923e8203040400e8102a4b7275c1e5925990d2240a46bc86911ad495e42689690c81494e929882ea4ab26444e9525393a6234e4c888d2a4a30a644c588cf939a233a927c4e50a4549363a7881924972634924c9c1137d491e03980fca47f201491f5245830e0eb41e781b3248723e4920c9cd115148fe30181870e4a0eec41781b3247b2754457c965115d48ee4e689caa473167c265523792e648d64dc8968a4670ebc300882f24630f3c917c9cb139a23e2916c3ab24570e240c283cf016e24040cc922990ce2292913c185016e0664912c109113e270444143d38bea18721e8c3d306a20f42911c1870bf20eb40d852218e521d42310c47d0959187e310859b0c3d) (ReplayFast.packedGroup 6 0x48d622890c38d4a360a09cc4fb0116003400480010cce0fc44868857111e04e40c88633039922a602e8985015e1ab46c18451056e089c4548485017202ec26b8c5f193e32942f181c30312069c63d838324e9424e2a4844f085941c608e8380a09f015417e8150930b06dc4c2504d8fb24192754c68f0cce002c000857b1ccb1af405d897b03d222ee42f88ba9c9f063c0564da7801a0004333868f0fc6369a726c6671b4f1af496283f09b4b15dc9698943137602e444681389b3f15dc96883f09b0341641539104915308841548d81127e423482688a920e136066c0908f1152413a49fc8db218624fc8494d8d931225126c4c0ab01f9361e1f084289b0b416c15391069b070f84215492987c224a26c0c2a7044208ac83948a985a64b620c1c0250305219e43388a89363131c4ccd2ed1159263e34187129027200c409498581fa00940bc49478bee201439284cd105e24be92a892e927f1f8c2bd49398db21d0246dc7d70d224b1a003c08b00c2018c032805f000e0ecc1d883a9076a0e9c46d8c8292170a9c82b48db9216236a495c80b043e1aac41a49298d5a10aa485ccb91a1e184c05d890b19fa33fc494818b03820a9c8838447220924a630981b7114a427c83c84a104424294132906c914b202c22388a520f5242e68786131016242c0db88a520ed242e0c581c1054e440a470c1db043d232608d8178800f0ecc1d883a9000e232446dccb9056e327a464c0b70fcb320c0e18c66800f1f9400388a183220732435c92910cf27344ad4007800e0ecc1d883a9076a022c057806500be21ac2448d070bea219a435cc831a1e32e4309818b074e0184031806500be01740068009000228fc68381cd19fe28ec4358d0307da243442b888f027222840e088c9208e046c0a2802f04a611fc05648c9901622961548834914306dc07b82a7218e227e0a2813f005d21f632a87a090d70d841af85f50b92131c494892b10d621844ad894d0c3213d42d548698bca1482433c4c725d224a2432c3e1085d214e973861c90370f84356842e800f001c3f2c3a91a011ed60ed86ad043d001e243847507ce0ea405780070f6a24fc67f47b58752341a29fc909137623a21a2c5df099e12ba191c719061f1b943a742e183863692003c2e108f2121c2d2859f07620ed41b0835f06b60d44045806100c6019402f800d0012000430c895b12ba2584435886110ca237c494889f137e263c266830f000e21a40cb834525f2206c338850107de241c486884d10ae260c447873702761a5c16b8322868b003400480010e42499429f850107de48d4486876b10ae1f92003c30f0b4a017c032859f05c218644ad886b12521334030896110ca263c4ae8861137e237c23c848708ea0f9c1d883a9076a0d841ad8351011602bc031800d0002001c40c88170dca19b41f7890712122134428898311d21cdc34b8323068a1db43da4345868a1dd43dace4d096a17b42f28d82800f121c2cf836106a200340038001103214fc37a83ef018a242c2d4c9a910f90c3e2d2805f00ca167c170861912b621ac49484cd12c221944c7895d10c2227c4cb88df090e02bc18792de8af71a3c963430f8e3211e42d4859f06c20d7c1ad835101160184031806500be003400480010e420c3c43481970f6a14fc1f7857b246a2434191875910ae0cf43b387e5911e04ea3dac4790116003400092fb0a7e2382187c5a908ea0f9c1d4836106b60184031830f0a7e15ec91a83230eb21f7c3b387530dca33fc25a92d70bda17946c2453f8cce4b32187c47507ce0ea41da83a7258e1d4c37292cb19fd0b8623c84870b5216942cf836106a2022c032805f25860b8445087e5061e21a497c853f10320ec41da835f06b60d44030806300ca017c0068001137a271c435886711be24a44528323099a065c3da84fb0e6e0fb494f89828a7f16a42d2859f06c20d7c1a8806100ca002400087db0fc20cf440b89bd138e21ac4338939114a14fa187c08b0b3e16942d4848708f24b0c17088a10fca0ea4726805f00ca018c03080af01160f9c23a859f0b4a16a424392c305c2228423c87e507620ea41da88c9127e251c4de89c510d6219449488db1196133419e92d9061e1b9425a85ed1b0d0c3e1ae8351001a001c000830f04d22144062898510fa1cdc429863512160fba4a3c59f08ea0d841a8881710321db437284b50bda17946c048db87660e9c1ad88df12520c8c26687b70e32236a3f2c36106b60d440308063128e1f9440c89bd137e21ac43088df131a4b043a9494786c20d6c1a8806500be1f8c3ed87e1102e26f44df886b10c224a44cb898d099a1d643a987210cda48d2464ce670bbe12bc2678e46914302bc04583b507520f9c23a8487258622844648947127e355a4bfc9cd125123264648e5091cb262444748dd935225fa464cea90bbe12bc2678e7c91430b84961848708ea0f9c1d483b506ba0d4404580af11ba1f8c3ed833d25b2228446486e51332251c72848c98ea6263443088c904d2343c4a388e5133312c425a92d70c6617b46c449479c9620e472748e591ca24fe319892d8bbe12ba472ce650e1a370a450c47906a2022c032805f001a000443488a10ea619b4470d2f70dfd22862d485a50b3e0d7c1a8806100ca0024000898b131a21ac4308939113e14fe29f88a1032d237617092c308f2)) (q (ReplayFast.packedGroup 6 0x33d46738c9d19f63bde1c39232906b202c41a48a9931223aa447c3e1115104e613e8712800f0c2c045806100c6019402f805d0016000409c8007111e44b482c9121220a0a9c0ed821f0c86193434686a70442089c89b912f21f2445c33487d90d7a25d442888b303d2096c13290492261223e185806100c6017c02e888f220e36143da488f87c20c2c030806300be017448591031e3a414c78f844708524b2c6c186430d52443c88984d5221a223c08180ff037e0054055909c9deb1394203488f80c6018402e92352216022c145888f0fae431a485c06100be017435687b5208e242a003c30b00c6019402f805d000e3bd484f917d054e4b0277ac0071dee3bd285ec3df03b201640174ef580c6019402f8ef520f1428625084d6a13b101c84dc4e50b893bde00381390616022c032805f00ba002c00081db1dee087c321864d0d1a1a9c83990952152428c110822720da422433487d90d7a25d442888b303d2096c13290a5209312843894ef7800e04e4057806500be3bd484a805f00ca0aa4853830b00ba42748508ef702fe046c82482272136422277bc05f00ca42741858ef72179427622c8ef98c5e136277bc05f00ca0aa4853829f07be3bdc0ed805d21423be42dd8123015a00bc02b909b20913be6032805f213a3be411590a2a13b1894835c61103953be602f80652142017483582a9214e3be477b808b0b8a125c110909b09ae41b48248d111192046c02b82d10386052a84dc08b00ca017c1158221214641b484cc2d31a2141ae314849f09ad3bd6185805d1309344600580010d1e1f8c33492c2948313cc2bb400782720c2c031805f00ba001c3da8a4120e641ea520c30b0f6a41cc83b8ef11dde251e22383e11b0610a4321864d0a9a152c96585c5092e120c00a8404800f04e4185808b00c6017c02e8007128e261483d4947815e261483b8ef11dde111c52082b72596346c65080b7017631a468884a121021bd41328d1f20ce0e8c34480590402069c17e8822914b1a04253840889ab128426a40078272022c02f86ad000e0a9415482a70456088411390b1212e422c856906f0cd21a3c1f0806300be017400580011b0610bc224854d215622943f186bd12ea2144459927503d5001e185805d0d5a04e402f89850456360c00384472135001e185805d0d5a017c0458139130a089c11082a9054a0f840038065001600044868d83085e111c295854d2132427477a908720d620d43f1868f0cd21af44ba897710a2215c459894503d615e419d8d0f1a12251c68049a190b62682965c629093e136a961c6bd03d644ce95b8974a08f111c6c149698d120164202488f8d2e003400586630e961b5435e8973109a25a44c186410f761cda09cc30b01160184031806500ba04e4823913300c2018c02e87b5220e223c863c90d2211223e031805d0f6a018488392352216199c045800d001600042bd9101111e443c354874505721b64117825b221a43cc24581e925920fba6d3c959121d15ee030806300ba441c91a910b0116369c863857b221e1aa43a286d9253f443424588db2225369e031806100ba441c91a910b0fc60f8404584fb1b4a369c295910f0d5210ba823c1390616022c031806500be0174960904720f2076c10f86ab0d4e088411390a9214e428c836929f2111411e02e830b02724b04031805f0f6a411c83d52c1836e05e401280faa08f0174185813907c222a402e898500be018c3da904720fa08e483f90850fae4b02823c05d00be018c3da9047119206dc83e9075210a1f6c960923520fd4b06045806300be002c00086670d22236c35e848b017625d48408851116607a4833827d057144ce88281db043e1aac3538221044e44dc899912f21f24a7c88b4da589f600240008da4a56f26ec459529f8fb23aa2823c05d0f6a0f84045806300be01740068001246a41cc83e904720ea41fc27d86670fc6369c1f8908312121aa44a1c851085e250c2958576a0e706dc0804d818116017c15482a7216242ac1158221044e42b48379073211504e6185808b00c2018c032805f00ba04e46c28d81246a243485f905320be417415490630442089c828907320a942fe0308063055a0a9c887910b111e4422486c62f089e1362447c08b00c2018c44790c70af6440448690bb9d5208bc879490d8f9e1f741a782f7222115ee045806100c61f8c6d3857b1d5213e424590f3222244340ec80550d0609f417e8200911f1a3c333808b00c2018c0068009000213ec6d383f122022424486885110ae25d444786bd02761f3c847c2d1069d04e618583e700c6019402f808900ba261409c909f20f60f843568d83085e08ac2a4847282730174185898500c6019402f813920f20aa4853908f0c5e136423290a3217642f61139088a177018c032805f20f2022c85487d91d520884836508f80c6019402f9079011642841158221044e428c836908920e71f8c754413980ba0f8409c88a98a92113c214413980ba48d418589850116018c02f88a920fa41fc3338139208e046c0bf852b210a1a4446d87d7127f121435e897710ae135c4a286150af122a602e923507c20c2c4c282a505521ab4454842f11920adc11082270a9a4954839893f2176423485e87d90af541ce8398eff217e423c96c883524eb0cec6878d010e4a342292ac485017202ec26b81c318bd) (q (ReplayFast.packedGroup 6 0xf1441a40ad8cf61002045c66903d1002e1f09092800f01840318065015a001c882822b225e089c88b800b0fb244da005c0ad00c2001c0328063220a08ac897800b0d2244da005c0ad00c2001c0328063220a017c82c82a7045644bc045800b0002088483d90f8800f02b4003808b00c2018c02f805d07c2135482d91071b0a1ab43da822b2276088411390fb223219a429f810301fe10bc6c181bd002a00942bd857f08920cc489182c3026e0544866457b8a56416c0df81bd223244ec8a08e4d0d22215c83690cc8a7f1f648a041378016002400082d325b207ac05c88b9026e216c44844d5815a022c030806300be017429f9053246a442c26a910f0d520ab46c18745089e111c36c9109253e440a26ac0630a7e02b4030805d246a442c26a90c70fae444a26ac0630a7e02b4030805d00be414c91a910b1e3e3c741f084d5020603fc0de81bf002a02ac2bd83351b4a440c22392cb1b0610a42e286431de915ee056853f1a221354003808b19d2018c056853f00c244042278447221215ec88144d580c614fc056806100ba017c829923522161a3c045828b0556236c19a8da52206111c26a910d0daa1d2c3318d8122261b043ab8973222221344c18737104a18cc754c7f1108d36960308063011642ea46dc90d11b53446031806100ba48d48858007011608bc8798ea92206111c67448db80ba02b403080630a7e48d446d9103088e242e31984d891b70184031805f217e414a29fc0ad00c20174356853f0456089c688453f92161ab4056808b00c2017c02e904d045614fc831905f1b061d1422784470db2419482e905720c2122c46d453f80ba1ab402f8061015a242c8268227044208ac3da83e1000e022c2178d83020603fc295844f088e06f40df8015004a02a4726853f219244546d2911a8a7f393482a90ff2286449c29f90d0a0ab3934295905521fa452483a90cea0ab14ac1988e4d06d2415487b912b219641d6348885720db0b4c1a15055815e369486990d511b64954828c7450db20a22826c2a70552418a485c6ad015a018402e822b044e242c688cd83089e344488e91430fb64532688cd1122361f5c88f4d118fc61f648a4490b9216088411580ad0116018402f800b0002344482f90510d1e41ea688c05d0d5a089c110822b015a022c0308d83088e344488a911d1d5243d2688c05d121603fc0128015020606fc0de86ad1b06111c22783e1085e089c110822b0f6a02b4003808b00c2344487f9143224e14fc8688e4d8662154c16184e502a1344629580ad0116018468891251d5243f2688c68f209a393487b86691a221af4168897722420542726c68f127e393427981c30299413682690cb213243da826cda51d524312726c68f258e121426b490b815a018402f82a7121608ac113905f209a4152485c2a7041e02b4045806100be242c115822120be3aa482840ad80c6019402f805d015a41b484f8e4d22f9145e28585170b8941b6056906d00c6019402f904720f141b6056806500be01740ed907520ee429c15486ab0456087c851832b211242a434887d920d941de056806500be41d483b822b2146089c85487d9211141de056806500be41d483b822b21461a3c836c06500be08ac851808b00160004110906d20f719a435e897510a222cc84e81e8a0ef083c056806500be41d4003808b19ee33a43678221056e428c8368cf5193a3aa43a580bb212a42942508ceaa0eb0174726c1b71c99419e27984069c9b0a9c081485791ce23ac4268857134a25dc09cc7cb0c6e1af2056c06300be0174056813920f639347a7c1b71ddf05ec732c02501f939367a88f4f0a9615340db8d890b8a251e0e585e3038904e6056806300be017482381390f9e251c732907f1c9a41f4317844f0b2d39363eb9084928f152483e90850fb61f5c83a823920fd24fe00680011c9904e6056805f00c6411c02e893f1cca41fc7778ef107c2022c4a3842f20ee190c326868d0d524b1c841848509163aa4840813920cd24fe823806300be02b4842854920fa14ac7778ef10116017491a894720fe41dc3488667127e236a823c1b7208d4b7e1658380a59b179425952758f2a1ffa732c3e108a21a9421642a585860cba0e4c62909ae17b40e440ad87c2022c02f805d0016000435682a5015a0cac966822b04424b7c2a4842d089249d484590b5215a41bc84b87d91cc949d60db927501f54b7e9668221045602b419582a50116017c00580011df641cc84590b5215a41bc34886690d7a25d442888b303d607a416882d505a602ec859904b258e046c9619096a5a7015c0a852cf87160f3a966c20f01594b0e02b92378a3a054277dcefb234a469c3eb91ae9df73bec8f887db24013bee3f187d923f123a695b88e89b031a3c006800b0daa1d2c3318641246e1afa056c2a503b60f84003808b015e017c02e87b5054e0aa414f822b0442089c15b8efb211642c4856906f19d233d464e874b017642bc6758d81212e112424c83f7215602b484c802f0236412a6c0c2a500ba1ed435683e11b0215242175275804a05ea898c9b912e544862798857128a15da84ec25b05710a9635683e100ba0a942174e658cce1a4473292c68a7f19d4006800109f60b4c1f8853f0685412608d817e854b153402e82a50f6a05d4823c63303950a9600382a9054a20d410782b719da) (ReplayFast.packedGroup 6 0xe498d53538a36207c3cf535183a61a7c18e820a88bf015c22f534f83a61a84105534d84564552999c031007200d486b915b0a260f7c33d845f88be101a984c1b720dd440e48c9331041141f60ce804f1de9240e1ec869d0a5e106a03bd07d00ba240c7f3807900ea01dc039915f21f64554881906f261210e48b1931322d64ccc11b934ba206455487d915f22ae0c4497c88c511ee26bc8b685370eae1f2a9a4c11102c14c269849163262645ac89789b912e61af4999c7df265f08dc8ab512f83a644ba984c3d90a62106c9978918920741f49848431087a11148af9163010a020c03f915521f641bc083902f268a45ac99990d7268e240c3e8916c9207455c8b187fb12054c3698688c49207458c68583d10c62240c6ac890512ce187a9a3c3110fbe0b5c47392f8a68b004c01193358d0a4cae2888406a61341f402e9309010a020c03f915521f641bc083902f2656435c01a9338a657004c00f801d1e7a3cec0ce80d7093612a40e681c5029a18348925309a0fa01748af930901221a4c1ec805d10ee21d447b89591236230c8629335265643ea99ac05d010201ec8aa906f03a64cd29a1c86d01214cce0ce9332a613457c04486b10026007c01a930721ae0674999916308e24d0c0a5834d261234729a1c69307b21ac402e91570fc644dc4b989b91226106c29890fb010208fa999c013003e144c0a6507da666456c7f384430072017483e80850106455499c90faa68318c42c95339812221d4997c95911864ca213fc27f04e60e0283ed15f0d261ac4999846d26721f3c8ad8fe7088600e41eb805d265e02048aa933b22c645b483e89b9120e18c41f884f30b314cfe3188596a6771f5c8b6532fa2be4ccc8b3933b22ae456c02e90fb044e4cbc8aa5339a2b64ccc7f384430072459c02e9339010a455434a930126454ce6999915b1fce4ce48af533ba2b63f9c99d933d8fb245b299dc44300ba4ce48af80850106455487d81d30d2a0c4499190a304154ce6221803926054cde17b8150a66b03bc1045333a2b601e48af807722aa01d487d805d265d4cc64ac88c2a65f10d41eb9329118a4cb647b891b26574c148b65329a61e45b2993c28301b21214255915b00720fba992c013003a198c8b386670506456c25580d8a647198c35e45478a8e150c2e253218d7a4c7e8318972a63b1c4432a879ea6370f5c33884f907e141fe16b813a8eab0f84226907e8b6b1a443e583430eaa155e16887a48aab15542da8556a6330214494531789ca154a98ac4fb07e14c4e34285112101498e1ef9262a62301840b3800301214c3e18e92f8a61b23dc4bd86b8a61710c422486bd0cce456a984c7e30fba455c17b916aa60f00dc019902ea60b1a7429b841aa60744dc032930192f24bfe048833592b221d2199c33306de0cd2826c1d120994bee3cf82c70f454be60e992cea5ef074c189820b21461afa978c54908594ba600b801302f14b96009817aa5c7074c10492d998660242967c69500da082a94fc3e1084d49560e981110622082c0b39253918249364c48896a29b01fc215430983ea0524182c30906d20c124d3c6410f8e25ac4dd89a69b73116c33d86d083030e2c1c283871b7105f60c0801f02f91ea608d814a8f471ea432387a2a293133c2ef84b6a287200c2eb80bb1b021bec13689c51197264446548cd920a233289bc6930d7944be45e8913041203bc863512b84860a62893c6890401449628685c4a247028c06a5121877e0f0c10f511d87be1a24100813d028e00bc0648408a22b0ef41965113823605ea38bc68109561c5a888d1a723561d2c8d4510f81de1ca4858510da3ea47c43a591f2a2170a644029252a21323dc4bd51038d261a548be41e983a200f413281e8a203046c0a850ff828e0c0a87ec0a301f543e605180d8a1ef202c4048842a1eb03fc12780a3051143ce4e888e3936a238a86ac80b2541434e2738760933b26ec4ce50d1814603f2867c1dd049e00ba84cc0652131432e189820aa193008432f50c78d4243161ec8418a17f0f64038841aa17722dc4cfc989133d42a602b814ca14f076c355865e9867497c4364c2fa14e30cc3b68c2ea14f1dbc3b88c58a14b023c459c8b3137621ba851d25f12e542661ec8419011e42564899093937221b2732c01f1cc942267b682d31e2d421628189c3126b26d449a508390064932840c3df08c241fe0268406a0fb0f640e988bd1226082c3db841aa0f70cfc67c507986ca23e44e688eea0ef162442449bf87560f2a4d9c9bf10c321844ae861a90c7218c4d9507587162052836c3d707dd41961ec8416a0c726e4489485f90be2442830c1d103d120564018814a0bf01d404d505d97e22f940ae8bdca0b3200c1c888148eb720343ad50578e8a41561268380a0a709d41c0475b8eb61712826c2d30cd201040f54f1d8cce10fc35e48e7868622f44dc88e69deb046c0a640dd87861d1a06dc0db002a0372448c8910c3539362f283f3095d36960c383b701e606ca6cfc3ab259d36163cb87850cbd36061ca86fb103134461c585cd0be6236e30e8891879e12564b1896512011246248859f0929216e2e485690c2d214640485e70f1a208a0a9c5d70de649320a7c14f002e054a427c05708052136437873780222144427457b8dbe120a29fc61d105e135691d895a826f00340008d9e8207)))) (q (q (ReplayFast.packedGroup 6 0x1ac411f91571fce01948b2931f11ee21dc9965363a05e4c1c9afc107011d4cb60328091006a4c1c9b190d6a63f02040ed842b0d260f6448d897b135e10649ee916d0fb24dd489b93230d7e45ac31b86610cce459c8ad8511263e087c32787ef26bd4c7e18582170f924dac3929168a2cb10ac8ab8fe700ca0f6487d932d012200c401c8035260e456c86b916522da1f64982931f27354f7615382a920de4ef48b453279fce10ac00e9325264e01da9cdc3df08561a4c89b93230cc24e6c8b3532d9fce43ec03283d9265a21da9edc69503a6082c46288f7027325ec4d78138a7b323dc43b889b26214f5e0ce814aa7ab19943ee9136a5873c7435e915b0cca45ac17b92c2a7a700d404853d18a62106a9e7c08308594ece0418428929f10ac042934522aa4d1c8b5493d8a7216ac49e89b5129d4d0628a9340a75701fc432486190c224ca9bac6650fa244da9b1d16520f94b663429374a1271b6c2e2487fa12621fa92ac085103544268848876a2cb10ac21e83d909e6144c9bf915b00724e2c1f849a998660232215d165047210aa4bec3e113511fce036925488bf1794291442b88be459435292d908620f843f9807908551fce9b1915522ae117c1f092d9086245947f3806312fa1fcc009808321f60c448b6869f0fee458c29984410ffa49548ad916b21ae19ec9bbc51d080d26a6218842a92fb4d8c8aa915708be45943f9808321f60c444be867922d645b419987d519ed25f622f91650d4a25f496c47fd80c61a7c3ea93768fe7117c96c84312186459229fc5f70a7d117e9d989a908be0174009802322be4b642189165087610dc8b1915b0ffa1fcc33d907f080e455c8b6916b21ae0c142c082d7279a336c8aa8537010243ea4d4d3b308be01748af92d90862459421d843722c6456c9a2907f22d6435c9d586a722aa45b49e689a922ad4f3616b87d526994eae8af92d9086e456c8b2867b12fb10c4368488d937625f222fd15f25b24594446845f0fee45929adc6710a021dea9a6c31311ce025222fc9a908bd4cce4dc887e935308e48b249879352261a22fd15f25b2459422f888da2c610ec9d5445fa2ca4eac8af936322aa1a84038915707b24b642189165086e456c33d907f08be41bc36886a322d245b42618095118a23dc48d841d0a56223494cc5110b2941fe33d935a88bf457c9b1915508be43ec8b292d9086e456c33d83df086245b40db888d0a224a64203488da1ae4d348ab445fa2ca4b6421b915b0cf6455c99986a100e24edc45f89bb111a41fc22f90d724aa14dc8b649a3918a1dec47b89a2a79706dc0bd535d80e24d729e3c04d01354d6e289845e91df27344778364a69b0c148b582d70faa3382449c3150a2241fc8b588930eae1f5447b89af0f9541fe27985130a22435c8b5811120fd4b668b292d9269a08e4042915500f23f9c04190fb00ba008c8ab935b278d4f26365865ea78f0c440e986a5041622f446089b9131221b444b8091262200e4295915b0896109a9b7c6a526dd42069bf908122b54f161518380a78713f42bb534da2ca4d3496c53c187320c1a9dfc0d302994d3611c934ca7730e6c1c0534d8476455c8af8fe7269a458c115939fa2aa4e448b6534da2ae01749a6808122aa4ccc9cf534da666455c02e90fb27724d329dec699098643129ddc6550e894ee60488c33276f0c449a753b58092026a9d9cfe7047645929d8c81d0e1d4ebe1f086a508ae10aa9bbc0950eae14a63e593771189149629285af0a514e460389390a75b435c8ab916b060a0b5c66952d9a2ca4b649d5c23b1fcd4ea61ef8406a74f19143a253a58b7616dc2a753a3a1fa41ba9d0c04701354dc64dc8894a5b3459496c93708307060c07d539f812221d44ac88c326b918ee31d8635273b0c44105539b895610229c3c3df00a64e1a9bfc5130a2a4dfc8ad539985ee14543d242f185e20b9c1c0539192064cc404ac1d301294e3e36a86fca6c3067406b53578222059a96cd2d900c2017c00390fb20de4e3c81752d9845645549c8915f22da4d5c96c869f03a64d829cbc19d03894d5e35283e126ad4e560db80fc9ddf06dc34e80651ddd4e46032916d045645549c990fb272200c401c8035260e4ccc8ad90d722c60674481852f1dea244c279851d137245ac4a087d30aed4e468b68065045645549c990fb03a61a749c8902f020e41bc0db8eef12322564461934f04120c2c14592c09ddf0f6420d852b1ddd4e4e1ec831d260a4d3c998d33112314e468b6806501221a7443b886d11ee26e448d912f20de0f6498290fb271f06dc868538d80c602429c5c90913764e264378090a70f12ac20253858952126c2e2536f8cf64dba9abc03926ad4e0e0db90fca7030a2c07f4983a126260a9bfc67122d54df624c85c4a6f701944815361a6c2082a9bcc81d10814d861899360a6ef23dc4d75077937625ac32048218e1e1c4c41090529343207483b879e921f268448749a5937226929bac51d05ee1e929b9c0a301fd4dc68b2936122da024c43a8959118608ac8aa90cb83a6018c04ac69f2195024e049800101294dbe22586d0a6db0f5c01c83f0a6d71b643a253698d461d129b3c52b26cb0c2c0bf53638456459222fc3df08bd4d8611c9156a6bf20743cf535da6ba0c4c8b6535d83a6082c9adc69f22d94d6612a8380a6af456c225842aa6ab) (q (ReplayFast.packedGroup 6 0x21b49ea93d322d6435c98091371e3a19848ad83df00ae4dda10fc039012104e61f7852b04e6458c7f3842b22ae1f8c5a6832b00ba018c030805f22aa43ec83781db0d5a0a9c8b6821f061605d409c88f710ee024c00390fd205d0cae8ab8b4d07c209cc8b18fe708561f8c1f7852b224a0cac2a5854d22da1a44897915b114a25dc4bc898912b2251443a8577012213cc83e9306914b015c2158f3d1e761af499186610cca459c8b5851d081222949be52c3810a08fa195c42b04e6458c8ab8fe721f60cac8b65125a2ae2d3413991631fce10ac3f183ef0a56435c9e9887710ea23dc4ac894912f626bc46193c30af245ac30a92c30a9a020c8b68691012a04e435e932322aa0c2c31b916703b61ab410f91250206207442252c387de14ac13991631fce455c21587e321ae4f4c43b88f7129215e430a886d1372225487d811102c642560d481ca969b09cc8b18fe708561f8c1f7852b0d62457c23883d90d26019420d912f1232244c8ad8959137225e443686bd264602443309167270e4c1a1f7c27322c63f9c21583ef26124c2c8b68691212a046c5a68083044e41248aa830b03a6018c10588c511ee25ec9614b4da12a10ac8b6869126164c241f7827322c63f9c358915f08e20194481852f12322d3473a8959069625e48248f1d0d7a4f54009915b0cc24ddc8b5509587de3f9c113915500c64c2c7f3827322c645b486b909522be020c1f0842b0d224c241f793d3225e21dc8ad88f712f61af499186610cca459c8b5842f0852193c326881d0fe21c3c1f9879e8e2f207438b509580ca240c84a93d2a6174c2413991631fce10ac87d8061261645548b68533063a4f6a992d29107914c2e11383eea61309cc8b19301a67610aa8b4c3d927a144be01c93011e3944960ed82a90db2087c3a1830b104a1f22833c75b0b8a048c278471785061c5a1f7c42b0d620fbc11f432b8a660caa777c19d03990fbe92a83ee9283047c2e2485f8a3244921f7c27322c63f9c8ab842b0d62457c238916d00ca10ac34987e3120614bc48c8913169a25644dc897910da250435e8f1d012215dc330915b0062419a194c31d265909ce2158fe7065214ac139916d0a9243ec1959157044e4554987831d117a23044dc898910da225c988432b8fb20c549ec81398d2204e2194cfe706520cac031932c86570ca41398fe708563bbc87d83ef10be45b4348832b27a6435a2cac1d305260822195c08308564124185832b22aa074c10588c511ee25ec35e930b0cca4dfc8b587f50b29217e1398eef21f6020c1948fe708561f3c8b686910fa245ac113915503a64d0486b912f006a1aa48b486311e9e165c2c9906f089213cc149915b04120f5c33388c510be0fc2897ceef21f609cc041886492d70e6c0e643ef84e63bbc87d808307c23f9c215886f10ee21d489789bb11ee25648aa896b121225ec46181d30d2a082c185904902fe435c00b803522da0fbc35e930b0cc21994333916b2656456a1f7c3e108561ebc3e8916b07de456c224933487df10ac1eb866707de190435d84850da61ba48b3867f27614a661eb83f09ddf0ca4139842b264a455434a916d261e231447b897b1dde1af498586650cce45ac8ad87f525313bbe8b68fe706524c2421587cf0fa245ac0488eef006a193c321939921ad4c9698482730d5a3bba984c42b10ea2564461912f26524552897c2270653455c194912f1fce018c8aa806121f6017402f906f054e024c0039383205d44be215915704e61ac489791658d5a08fa897c3291ddf09cc1f08fe70856024c0488039006a4c1c8ad90d70892144c427842d09564c9403b432984e60f847f3842b10ee0ca447b805d00c625ec8aa86ad085a45b434887d926150ca613983e1085621dc43a88f712b225ec4618329010645b434887d9012a4c2c8aa86ad085926860e9820a865321d44ac88c310ee23dc4bd827307c210ac87d82f3064e455404286ad085a45b4348930a864f074c34a939c85e74cf421542739fce10ac8af83d90d260194193852b083624644898959137225e44368273226e1994333916b22b614441949307012109ce7f3915f00ca4594215869307b20c9c295841b122626e4436891912b225e44618f3d1e761f3c4d0916d26ea45ac113915503a6082c104830b05160d3c17982e90c62072c0db81b920de0e049b18273057126869ee90fa88334c9c0d480eb27450c9e8af91651fce0194215916d27ba43ec9ef93e122aa268420c830b064e4d3c3fa88c522d623dc4bd937488333f9c032817d1dde24644ac897908324d8c9844eef9fce019421586931dde41bc9b1841912e626e4897808f007200d48ad90d70a2641f220cc42b26ea44dc8b5866722b61444194c05327350c9e215869307b23cf479d830b06520c9c9a788c511ee246c4bd89af08324dd489b86bf22d618dc33086670f92456c41287250a2245a43a392b305461e7c3d293e3873a0e024d0d3e122aa074c9ef915f22ca45b47f3806508561a4c1ec887710ea23dc4ac891b12f6230c20c9375226e4c8c35f820922d61984333916705161ca43fa915b22d214449b585950c9e26829f0d15f044e45929efd16d08561ac43e787d122d618c42cb85930a2211b2777c07b1ddd4f768b6915f22ca3f9c0329393265b089c8aa510383a64ef41499102a63f41f49b151658856) (ReplayFast.packedGroup 6 0x1d4195898502ea083c080432b800604dc8af807700d60cac83744178d260f649908416885313942a74137865204dc21487cf2602458c2a4933e885304dc19484290d5a000c03a8d8288530ca409b83e1000601d4214854922c610ac8aa869501360134024915b21ae106621f841885e7211c3c68844826f000c194845522c64c0409b9155045a455c2a6811b00921ab4179842b089a456c333843107c201d4217916d0a561a4435e885712ee0d0c4c482d1128a29040a8454d800611548b19301026e4554356842b089a456c21883e1065201d486b84fb11da250c484413788561a541798003089a456c333845522c610c4194916d0a9a012408d894911d614ac09b84f309f205448b582d105ee455c42b834291d70ca408d800300920bcc215844d22b6199c218807502fe1af449f897709e626240a888eb05a20d1c1a19156929310ac333820a8a9b10ac34a8003089a456c22a91630862106486b420b8d2a074c1f7820a86570cac19442f38856000c226915b0cce11548b1843107c20ca403a8f3b1e7a0c2c2a6915503b61ab43da822d0132455c179842f22da14ac34886bd083225dc86b8989023623244a2802f224215dc12984f309f23bd40a8916b033e24ce17783808a9b10c4001845522c611348ad842b065245b43eb831322ae1a54185866700ea153486b80490236412429586bd12ee26244a2857709e613e4499454da2da10c4001845522c611348ad842b0fae1a5420c4329800608a42a6832892674cdc8b5492980da074c9ab9253259d224e1f0852b08510ca600190fb22aa01b421583290862224c8b1843f22b601348aa800300da01dc462c0790135224e87d915500da0ca4218833322aa455c188842b000601b403b916d0fb233dc03c87ef276a45ac9a390d68653224c8b190fb00ee000c21591570fc60ca48aa81d30d2a0c4496788c511ee25244bd8f1d0d7a456c330875509e615dc299916c922701e46c148ed80862d3245ec19d0296009406a4893800608dc44948a58d52360a449c42b000601dc8b6869108aa224c03c9157080e24a48aa47178d261c5c898913691371a049c34897877a49da44ac2d102a1224e001842b0cca199c8b5931322b501de001807705e64cba213c8f7118901de001823722ae457c03b9163085610e4213471783a60f6445e891304164d9c20d40778a9a000c03b915f0e2e10c4215843522b60ca443a9313269645aa43ac04920bd1f1e23f84b28e2f0ca48aa87170a9a455a38bc71708561a4c35e8973137222f49ae4717800610ac3308667210116d600a80fe815302a407f4579a1461aea03bc0770a9b08dc0014077a2be01dc8b1842b0872455c213c329273d10660218f1d258a2d3203bc07721ae455c001842b22be10d48ad931322d60134218832922aa4d1c82f90fa80ef455c215915f00ee456c333832922aa10ac349916d080f1f6404a83efa1461af2195c0751e9d0ca6114800280ef000c98984612759000e7f3842b000610c4221843d088a456c8af916307be01dc02e806300c2455487d86ad25e101de7f3842b0006110c8ad83df088a458c21e915f08620cac03b851300ae101c321868522d6109c295854922da43ec34883290fa21d5c3e589ab1312230497c932c80ef0cac7f3842b000611148b1843d22be10c403b85490ff64cfa03bcfe721ae00d4195842b000610f48af843121f6044403b852b22da0ca40b388971312230497c931922a901de2158fe7000611148b1843d22be110c8ad843122da0fbc03f9345010a41bc8b591550cca01dc98743ef88563f9c001843d22be10c4221915b07be10a203bc8bd137221b40468077020e1a049c3902e86573f9c21580030886456c1ef844522c610f48af84310656144c02b84070c860fbc87d8549279d0fbe7f3842b0006110c8ad83df088a458c19585130862015c203868522d6190c21e915f22ae0fbc295916d062a1ff48aa83f1810a360a1f7cfe70856000c221915b07be11148b1832b0a2610c402b84070c8610f48af86b1258610b2195c00308623f9c215844322b610f48af844522c60f7c195854927650cae8ab8fe721ae00d4001842b0886456c222916305e643ec088832b0a5645b434883151126059c44d889911ee25644d788ed0f961d5c8b586850fde16d2195c003086210ac7f3843d22be455c86b844322b611148b190fb129e0f7c3589165085909ce281813992ba00164e0893280073f9c87e915500c610ac87e91550d2a0cac1f083ef0a5609cc8b18fe7260204e486b800321f6152c2a6808322da4f6c18588c9000a456c452897712f226244ac894510ea06dc837936320fa067427981cd0c2a15c2002c42b07ae199c01c8f1d12ea25e44dd8959121221d40db83f120de13cc98f40039fce09cc8b190fd22aa4c042158695225e456c00186bd264619948b3916b0e2e4c1c99c40038272435c2158fe704e6458c1f790fd22aa4c0434a912f22b6015c0e9852b12ea25cc4bc89bb137225644848895117a21d4104809101260a2c0028003260e10640b141399fce09cc8b183ef027243f48aa930108561a5429593d310ee23dc4a4897b135e4f0c2bc86bd22d6185431b916d0f8e209475450fd844e04e25a6c3d70cce4c52195c3ef0a5609cc8b18fe708561ac48af847107b21a4c032841b1232244c4ac89b912f2))) (q (ReplayFast.packedGroup 6 0x19d416981eb1162497c11d921b0d2a0c9c21a8209229e47b4149800b0d524872230c461046245ba230c06b21e210c42298237236a4c4c90f82d702b2430403480410ce607ac458925f08aa08ec90d4455a78e0c9c03a914e88a710c40ac90c100d201ac87892150476486c21c869523da01e411b8231236a45bc82688b124be082414988a5243901ae22991ed00f201ac90a84552769114e0359215009208a48c98453276a08dc03a823b046246d4199914f243645bc4ac8669117e4adc2308435240e476c79e8513243e100c16a84a303d600f48224461862233a2229c06b08ce4852035c04902b24304229914f00ea046c23091ed00d6026c218823b045208dc118921b232646d48b787e30cd21c5a230c55b00ea0564114809b08c2464a229c55b00920564114919308a647b403c809b08c310c4226845724a6486a229c229046e156c0aa840b0aaa14c48c991b506660c44678415980e608ec11482372436464c8da845308c2476c8b48159087e10d4903921523da4ed48788d870f6a14ac3f9914e82b345a423091db046245bc11d921b24ee411401e8669046e46d40ac804911da481a8b4c43101320562230c23122de08ec90d866908a608dc8da8229232601cc93d843108c2113490a91ed0fc6499c038820b12e60c448b4914f004a1c5a93dc04d00e6026a472c8e5116d114e34a929a82b301cc04d823b0452486c8c981590d2a0094233921524ce25cc8b491ed08a6481a233c467240d05669039277208a08a411b823122de00f433491930d2a46d4039809b08a6119c8f6921500e249ec0ac87e30e2e453a476d0f1209a22e46d3906d11da121490a862d09b54a960128150a4ef481c03980470136028c0399277243a1a3c218845308ce47b490a927b22d24a6e1149192a4f725cc93352798946136a93bc2ad01fd499e11b8231236a45bc3f186690d7949961569372a4a702648ed9215218201a43338695046e46d43f190d308321af418890f112ea453c97e92b7023608c48b78895808a4a640f584f31129489e2279206a2db1a5410444b780c64f4a258c4b10b6212da8b5d25f22d2250c012936482b31a8403881d307b2497c83191691286106c04e8159109545a6350807124be4e0410448e185661aac470516782d603ea8b2c3bf06614496168814ea0cb4494832516380de45a28afc61b22b7231c4ae515785860bfa8aac2cb111d453612a865ea28714cc3e551318a3a1022370c6e1014a0962897cbef0ac22fda893c3c1070144966c68916a2431aa4432511d80da0c9a881c31d0a6624a287ec56517e143ee0ab873687d74b441f550d78bbe12b2869c6670fc6082a863c141024d420633287df0d7941f63389298a0df144c9d450678cf61012462c04d118940be16281269fcf17947a7c5210b7612ba360c6c10c6a1afa79ec51d24c53cee03c8d8693731f644dc4f378c260702754c47f1c9d369679b8f390b8936061de92a49a2f159468b4b4da48206c2520c6670d7510b6354842c939b4cc44a145978c621fdc2cb401191ca00424e0c6ad0859208633f882093774a1483349b98d2a4bda4dac06325c526be21e93029357076488e41539006054a4cdc393244d22f602788bc880f1a5420349978d32440a4c8c063269926261ca9142930b01ec960497b80f62612495c1db125525c61ca927a826f0f7c09b496f88724f523fec3130ff925b603193cc8c7701b431d496580e24e4a4b1c3d92609256603893b6811707440454957900636020cbc185032d06b60c381ac8367061c0d941ed83a207b20f3c1d103cd07ae0e881ea833306140cc419b830a066a0cac18503290fae1eb83ea87db0f5c1f649558676499a0dac187036906c60c381b0835f061c0d7420d83a60832102c1d30409106e1ec841a8413074c104420783a6081a415c805105520b6402882c92a7200c93c490590064afa40bc803102d10761ec841c9033200c40c482f900a20ba476c43f11d9229e48288a69113241444448f192ca23c2492c96512c523de4b2892490bb23dc42e487791ee21da23dc95908f521664ac88589233256448c489992b22262491c991124522164c88884823326d408c48c79382231a42ac9c110a924864e08920929b27344a648f3939a23ca46fc9cd11bd25464c489aa90f726ec43d46079372181a425c9b910951d664cd8758929b265c3ac464192e219024a5c96f0c8124764b686408c0f255c30345ab92aa16aa47ac9510b5523ce4a585aa91e3254c2d548c7929a16aa23dc91d08f50d964798364911723d41b2485591e20d92125c8c704950466445811880232154008484b9096004242cc8590021217642e801092d3207433f931c929f195438849498d524a7a4a2c06b2779250e038934e927f10ec9bd490987c24532475c1d9224d223e40690d283d319bc0f4485780e2431a2bdc3e30af5213e3018da490470f7c42747b58106223a056c3df0159002e041800a824f06340934761901a1d8212cc1dd04b1120e1f18482834f06240d3420183b20802201c3df080510261ef84088dc7203c371442d87c210b2167c1df059d13c61f284f08383062c0e0454d9012208a217c39724c910161ef840488030f7c200442b810a1ed2195c3df12d10ca62f5929a826f128c202407786ee0dc41974003826e457c03b807122aa01ac83780030652) (q (ReplayFast.packedGroup 6 0x497c4d4921b22da0a2c839426389a612fc822806b2052098c244c0070125098e059914f09a601ac81484bf208a00cc0478107240e411c86040b389a601ac81484bf208a00cc03080910166481a08bc22f22dd02ce19a897910da418c92f80b322de01ac814806109a648744d4921b0d1e045c90a916323da239413184890d7d098e27a91db088e098a27ac33512f248744d4921b0d1e122478e42639352486c90e833512f221cc6c684d30d1e1a2402c93a904c61af4244c7e3090f08bc8da426389e6134c4d4921b0d6a224c2bb425d8a2206ae02c93a8822f21bc97e862f1352486c26c811708b223b208bc4d300d640a425f9045006606aa059c06b2052134c25f9045006648744d4921b0d1e19a490380b323da045c437886d25fa418c8b192150c5a06ae26b84d9090a116483691da822f134c0359029097e41140308033012102ce4d4921b0cd20744035902900c2134c25f9045006648743478fc71f96243490a809110de21b419a92fd256e25e404581eb0d761af412e826305a21f3c3f187dd243e02cc8ed84470a1d02ce1eb8da720da4a642438489016613d42b585611096045c16f88d911e6253447792570356209c38e86068a1f01ac81484d3097e4114019809110da497c47288731b1a361c6c184d90a56193c32186150f4a13cc2b944d39352486c913914f09a645bc334850e89a701ac8149227229e018425f9045086226a490d9207087a47b422292150886476c26980331f9a3f241958497093e206c0468d8710da497c47252279352486c0359029240e10f48f684450f6a4852287c4bf208a10c44d4921b00d640a4903843d23da111490a844323b6134c0198061011a01ac81489a92436110c8ed8445242a10f48f69207086212fc82280331f9a3f24437886d256e497c0f588e5244e143c40d84971b06190c3268405002a120a287c49f0a1e1004411868521e20b6490f48e59352486c90e808500fe2392913c06b205226a490d843d23da10c46c348e5a3264cb4860481b8a8a15042e244d380d640a47e68fc9020e430403f862f1b0e4b2c26985450a82125c2e244bf9352486c0359029097e10c421e84450886481c8f6921523b6014c25193290656100c33086430d0a45bc27985130016487c01b90f1229e0b6408888e503d512fe0359029097e017c8608063232601741539372897f26a490d881b22de19a499584bf23da4874347806b20520244437886d066a4bf495b925f12f2022c0f586bd04b6481c9939193044e46d416993030fc643c490f9215009e4c74913862d23b6136c242906ca64f26a490d916d21a30a2c15c481ba65601ac814881b2182017c048881b265e430240dc05103b24cac25f91ed07c226a490d806b2052028c03f802f021e43440d4881b012221b492f9371264e14ac0b68163229d206e035902900c2018c8a7919302da206a993c07f01fe219414586ad264d4cbe035902900be26a490d921d10da497c1109193265b0a4c8b6532b897e47b40359029006e00e48b791db0d124ca490349ab93560352994c447026d12fe25f803100a6014402791db22de43c4035902900ca4ca419a93d2a65326a490d8667118622e494d808b236a096c15c822705164c9e8b69192897f01ac8148065243a12fc8608997128a464c48d8877264302440359029006e4c7e110916ea63b116479e53018a3a48544b7921e897f01ac81484bf006e00d48b790f1033a09ec89144bf814601ac8148065243a26a490d868f097e476c90384a311ea4d8490a90f127a621b4831930122c6464c8a7807d272923d622c862f24f112fe035902900ca4e2c4d4921b0cce01ac8148065015e48743478fc71f9602444369063218a106c25c84bf11e94c5633d845b026d4c4e02b8f3c826f014c09b48f5a53241b42e884df0926248c47a53098cf64afa981c2d526054be633c87ed0da14b16035808d205126a690e806b20524b449629045006608ac8c9869b25f24c248608107052626a4104530b8106430a984d30923da4b04903530988624c1e03590290876481c77c9214a5f3487411591930d3608e48da806b20524b14822803325a24b0c86092f926854c1633a906ca5f3497c104927b25f14b0635292c0a5871a6c019810725854c0e33981eaa603497c831820922c64be614592f7a0e6453a978c47d0dc54b8e161833091d323a41a152d180d640a4031822b23252396472813aa59f10c4229446588ca1362962d21d0456464c34d806b2052018c119916f047246d490392c5041249ec1458293229e430403d9372a58b01ac814803711860cd4048843108cf3be490a844123b6014c233509da13a079a961c293011e30cc10452c188a2242291ad235240d4afe2258404a537010c16981eaa4f701b418889a0a267011421a81eb226644da93bc2c324cf0ef419852538b5a154a8b4c6431b05369e27d929891db199c8ed44678cf604da230c6a30da1114e33a906125924a62035c06b2535056603c93ae80d7056490a845300d643c411d82370462486c8da916f0d2a4134899926682b3119c0ac445583d645ba0acc237236a114c0ac90c100d201ac878823b0462486c8b78695209a19a402088b111724adc92f8da712ea115435e91db0f9e4a6427985990c5a481a229c159218201a403590f1240e114c11b91b508c2476c021823122de) (ReplayFast.packedGroup 6 0x82414580f123da020c0bf8549242a0c3490d828d02c503c6061806b2052430402f80c123b600e4089808f10da497c1f8919304120a2c437887b0016426490380f10572096c31981cd09ae3bbc0c88485018a41121b2c28b0e8d0c3634a87e31e390b068da80c300d640a4860805f0182476c01c8113011e21b492f886f256e0fc48c9914f06220c9c31d82050523486c1458162851b03048ed86750cce45bc119921a8227481c319806b2052430408390451dde002a061c06b205203048ed8441242a481c2188ef88183030482280c3242a23d490340c38182411406181132435030e06180c1208a002c03590292182017c2229207033a128c06d827b0c0d097690f82fd0a3a06ae10084090233034c0a740c387e2464c03590292182017c436833524be25e412e921b0d2a111406189a1035604648da425d81824114089d315240d030e19a897910da497c06090450016015c1f8919300d640a4860805f01663f2434a844522da268435e828b02321f3c3ee91b5243e1a1428e92d90812193c32a84a909361d0c418875a8183002c02b83f12326430403590290186486c34a81131e7a487c33280c1242a11143ee84f50393442435e40c18186486c005805702263cf490f866507e2464c34a806b20524304083809f00be02cc28993a90806190c3228689090a45bc06088bf04120a2c3a240c180d640a4019887b256e03040f581912249044e089921508b2481a089c3f1232601ac81480c324361a54860843109ea21b492f805f13420cd44bc8119022646d20c9c64f277504661f891930d2a002c02b83110fc6453c35e811b0cd219948b7921f05fa48da089c3f1232601ac81490c100be030c90d869509ea21b492f89a106160cd44bc800b03561af43e787dd069e0bdc90f40c38186116c90340c3801641fc90a806b2052044c8f6843b07e2464c35083d90cf64304083809f0066015c09481d300be3f1c7e58405090a13d4437886d10f61cdc92f906301860304104894322c6106c1c9828d05220b04296811906c9044e33d800b20fe02cc351805708964ea428681130b6e430c94f80830aa5044e005867b00ae112c9d48519257e02cc35180af1f9a3f24259885f253e182426c400ba40e002c31c863521e201ac8148113236a0fc48c9803503a6430402f8fc71f96072404889b510de21b4145828d052221ec95b925f0572268412d830d04ba45bc13d81ef208a027c08380bf0e6e064c09588ef185a23e41e7425d85a6079a0e4d0f1001601ac8148113236a00d4860825d2436119c437886d04664adc92f916f03920b4c145909c84bb10c4330806b2052199c3348665088a476c8b7921f04ba4852005d0f100d640a401a90c100be481c260921b001602340488107088a110c822921511ea476a005c3f12326130490d8695240e43c40359029022646d401a90c100be02cc38c8fc71f9621bc436833510f64adc92f8979209a45b419389a122de0a2c1468291229e0c3415c825b04f6411404f8107017e064c44592a9001647b421e874f0d75002e05986a90106002c4be92150fc61af2260d20721e201ac8148113236a00d4860846710de21b495b925f02c60a2c0e4446780d640a402f92c50122041c2188467208907261f8919300d640a4860805f04120814350831123da453c228930a82c70ae4119825b20c245ba089d0f10472486c0d5823924360fc48c990c100d640a402f8113242a111425b8035066a25e434a86bd0f9e045c34a886d24be2684185886f256e423c0f541138472486c0359029006a0fc48c990c100be044c0839045240e18bc0e6816323b6135c3338443090a034c83682b9120e0a2c92f916c82c7116493c41138ab608e490d83f123261a540359029067200d40e990c100be21cc047886d24be4dc48b689a105160a4408991ed02c6481a0d5c669022d045634481aa822700d402f808f10da418c43783d92132106c26080f10e6e044408a811306424b6c29e4163816601ac814805f1f9a3f24354844f00164a7c3a2914f0a561b7c0888163103606a40e4487380d640a401a805f016610c421e920723da1aa4005929f229e14ac088808d10da4dc40b181a90c5e072a413c6751129207e3ae82ce8d7f014c201468f889241ba2bdc68900b2102225fc0a70af50fc61f8822b24350fc605986ab218201ac81484bf0d1e10c421e83f123d91a3e035902900be4c82303d16f09a700dc04844bfa63e21bc95b80b305521aac0359029006e19a40f582d1044e46d4981904d243e43c425f91ed010a25f405982a900d640a43558669006e21bc95b81eb05a2089c8da9303243e413487884bf23da02144398d8d09a515ce28a87ef0f46207c2e2881b0eb6047c27844d3816621946c187450e8e14ac32a86450dbe134c28792150aee13cc3d288370f4d143e28a85870f49134e7e68fc90f9e1f8c9a9881b242912fe19a8979016601ac814843d226e1f3c3f192150e8a1454131c6550c8a1e92059c4bf232602cc8608263044e46d225fc06b2052487403184d3097e411496190c10167481c0599047229d098e4d4921b04c645bc33480b3229e134c25f9045243a1a3c035902909ea21b419a920720c625e44a286bd23da1f8c356800b242913d6019805f26bd098e059914f00d640a490e82212326018c26984bf208a4b0c860826310da))))) (q (q (q (ReplayFast.packedGroup 6 0x25f63b1842e929b0ebc41648778c0221da4a2c3910eea205a49bc603077621da49ac727105d246e1618302923316dc2594917926a11d428183e7095d243634093a891e323c44e348f7a51a205a47ac215065923b61e588e9a4da2062472c5bb09652386111848c91b343cc41648d788ee1232468c685080922e691d882e912b229c49b488ba4b226da43bc725105d21ce3d8882c8e6f07bc180463ba5521d4231cc4e50aa118d63b183028c0f11dc26545738e4e15122abc76d0ede383a2a2d2bb105d14f62b2861e8a5b0eec4168519a47a06ca287c92f0989143639a882e89eb4ae416f44c1905e24bc265419b815e066a254c5d30eda205a247c5a50925121e300832688cf1db42174455a54e205a227c7c310590c9e1da82f58f6620b212ec25d091d0a7646b893084bb248c4514235a5c22752111c8f7138d058e24185c48233020c6c34117910a22b2082c105022e01c40378fdc822f04147f5806d1fbd0416030806300ca4412059cbed17c203cc5ee409da6060b54474406b808a4c0c964931a8017027400582392369002e0058117044602cc08c8105013a1a8c0359029012221bc95b930325f2487a005c0b300160464089930723d9045e059800b0232044c8f6809d0d4601ac8148117086e10ec8ed9215240e1fdc6dc4117813a45bc11a91b500d640a4059800b0232044c8f6822523261a84111810502c626d4436828b24be418c08b411988620414035902902320244111c09d00d640a401b823322dd06ae3508208826f1e943cf82c327c50466436906324be027408c844b23da10c4082800b016608ac1568239232646d4350811792b2250c20d8117229d046604e86cf0d9a10c405986a3001601ac81491db00720ab411c8233236a45bc33a87450caa046443792fd256e4a6498181eb09e6155c90f4119820a058a08bc30b0a56060a082d2d1013b01ac814813722de027403181aa813b04dc8b7809d23da486c05986a9001601fc4be806b20520414878803502c621b492f82ad045e08848da9193064e4bda082c09d23da02cc354800b00fe25f40359029022e411401992ff243604648ed8667013a47b408280b30d52002c03f897d026e45bc4bc86bd0d2a06ae1109192823302748f680b30016044c2239206822f02cc005807f24c9041609b916f00aa002c04e91ed00fe02cc35488650226486c7e68fc9020a46d43f187df242a487c224844f0a8a15fc34382fd209e143c2b980250caa120c08c84b0820b04dc08b40c1823a0b3a04ec06b205202740188039006a00cc8ed90f1208a06ac90d869300d640a421e809d00664114082828b0016028c09b916f12f203fc903807b0182453a0d5c13722de1a240359029243610f4349822305ea06ac2899300844704dc8b78689243646d4840825c820b002c0359029013a00cc82280a30072476c1ef803521e200c490d843d0d2604dc8b781d90166041420d891712364934213887722da464c03e8489005e0c2c08d9311229d0416005806b20520274019904501660414932411982320802082c06b2052027401a90f10072476c018921b087a1a4c09b916f0016007c03e807b2326453c8b6853124be48544b98513209e054490f82f5210246d204ec06b2052486c21e869307b204dc8b7800b0166058c437886d066a497c831937112f2106c22a9163242a0a748b6919300fa0acc1118489236a0c2c840921f001602740d48466813b289c0828c7d013a43ea14ec13722de01ac814921b087a058c436845524be002c059829d061612248c98959090d122603e88e0853b04dc8b7806b2052486c21e816310da418c349845522c6485492f841b218a0cd44bc937110de0f6400580b30e32250c8c9807d044646d4840921f053a119e9a4816121e2043c28a904e853b0a2c06f81a9109e055c1db8105115a0274469873703aa0a7222ad21b0d2601ac814843d02c621b4831841b0a56497c005914f08aa464c4a1916d06160a2c0c1c1b700f6060a22ac00b00f601ac814921b087a058c436869320c6106c29580b311c20acc22a802522cd1156005829180f64f2a0b1c06b012240a209bd21b0016037c059871900d640a47e38fcb006e058c8f68065087a0a4403e9193012219a401b886f10da4adc92f808b03d645b41c68243026d0a4603590292436058c8f6843d006e1154148904488ab002c93280b282c7002c059807f02c602cc354800b00fe25f40359029006e0a4614883f191720cd4160c48901210a4690d806b205200dc045825b0166002c146c2ad057104de34a806322da268415e83b1026d058e9329044826f21544688298822701fc45240f180724e2c98d40c38a0241f2060c06b20520cd448c809122c600e4019921523b641143448459026d002e07880c300d640a4860805f0182476c01c8113011e0cd44bc886d24be0fc48c9816313420c2c146921b0cce1af43e7834f01e2030c03590292182017c06091db0072044c047886f256e002c16882f508a90a3611c80f082c703c41f891930d2a08e490d40f1818601ac81490c100be03048ed80390226023c436925f10de4adc1f8919301e20c2c4d082050c6a1a5414840f187e2464c16080f10d421a548f6921b010648d2078c2c10016046c8da80c300d640a4860805f0182476c01c8113011e0cd44bc886d24be21bc95b83f12326) (q (ReplayFast.packedGroup 6 0x1b243c981f70d152a3e56a92a126f60e6c5474bc197822f1432f540d8e320adc1c588492812054c6e686f52106174c74486cf0b1a49d2a05c6f51b99502674889891ba1501e25a845909652ad655a94070c062e1a143c399028e17a40d382870609501e1c58b87273e2ad2a02c2c5005d18ee31d88fea8070e6493992a1058e197aa00c5e507e64e1c28f48af909e0edc457413b872a176c09d937ea7b74f6c66e53ff8bda069a9fec763060d4fee4438900a7f33a244ab8dcea7ef4fdc0e586131069096623e847f04b14fde1e381caa29b4a848a683809b370eb41d48d9a9bbb0eac6ee53f5a5220f426eec3a91bb94fce1638380a7e303ac0d953efa6ea0c1a9f6c3812542094432f53eba1ea4fac03f8470a7d701cc87a53e980a610229f3c02502fd129625284d6a7cb01cc79b53e38c26072a9f0c47308d201e443253df881611a29eec15506414f6e1a68848a7b30fcc25653d581da180c0d953838bca4e0a9e8c719279f184c1e38834a79b174c37a8818a797051c0d353c791f649249e1c38b277b355c46a8d28a7771cfc32f42e585ca0a229dcc0ef02154ede05d8eeea7670944978537d8b1a4df29d8c3a925194ebe2ff81b2a75b49041d681b2a74708bc144539f81da49129cec73d25e126261c58957131227241ae939ba4b20f3a9ccc3bf07014e4e0ae85ff03614e1e2dd84aca70707349c0c399028e034c0d348d58de623529bfc5db21811a2e1fa868aa6fb0fcc292537b92a6176c95790c0a6ef197c10e832ea6eb0ddc144537385d60a229afc1e104d54d56044810ca6774ee40e652f7919e23e28b2c2c322c944162f691048ae70ee42b949ab80b226aa29fc8050a7d4b6621a92d8a5871a5497b48ed871623b2433c5f510cd0fc621d92c2807b00f41f84f3d8b923cf2899c6752265434e21f90d29ef71e547bd50fb8d0a43ea49ac3b912694a062f99280a65b199499d53078cf64c1a8b3c60122cd14b6302852c8e6f0e6439b44b7888a12da68bc0632659114e0228452900f15bc68b4759900e1d62125c1d5049511ee1ed847aa4f30e4c93c534b8c0a4d7a227c3b5089d4c161cb934a92c7011498241ab80e206aa4a2c5d31289030e22093548087010c061468f80ae1a3a037c06f12c549be1c5926ea6e34a3482c411d85de0472898c6852261270604289c091d7016447553698776490430281b102aa154a9b3c1a7262642629b2c5cb0c393f2e7e58266a4f3176493c53638c66136a9b0c145034d3dee16181471ef54d7e1dd882c8c6b0e5c2ed928f2492065c31a842e889f17f4227535d870e0f2287dc4010bda43ea9adc5d521814d0e3029241247606c418a882c9dc717649a14ee18bee186a08bcee31dc2171201dc1b3022e042a008c09f007600429abc61b09ab135441652818aba4a029a9c4950c394d3e1c584a8a697176c0cc534980ae217c48653458c2a072a9a1c0b903313cde1e38f36894f126425385c4a5a319fc96852d98072199c3498091135e21bc43692fd20c64a642b092d8a68306f41e28100823b047440f516d80c645b2413d2fd256e209a898c05722614cfe03a9048a67b1aa43a0483f8c5a20fa99dc6910fa21af299cc0131b054cde1178302a66b0fcc23945798af208221f7c3ef04114cbe188820a9f133e247ba84331f39265e0388996a657011433a9060a193008c864529b8cea4a6a993cbe302662f6a98fc447263d4c864298818a63f1284195490f921e4d6a98ec6ab05524daa98ac18d031e195c32c802ea62301240a648718b5221c2983c44b08c1429633a8045214a4182980c2ad02014bfe30281b2a5ef198c35d52ef8bb60e5c40c52e1a4860f3296dc1890316071209dc8a713922062008c01102754b16354936a9b2b4b146ca80ef1b514b160758cc288bb1a04026845d25893e3636c9368838f06240c581c690fb21f43884f7b86920c0a7b8cf71087610dc7bd4f719ee211047c6521580aa48523d4c0570f510b0601982c0a5b3019420d52d18db2429a965c3df07c211ba964c6910fae1af2962c4a108094b0e0328090a57f193438a43f187e207a295dc48b088641b295cc06126ad4a9e1d683cca4f302f40cc52378d0219fc28f48ed8b9a23b291ac61102ea154a471c3cd11c623f2913c80f0dbe171290fc16d02e600ba90ec5550ab213942cc521b89ca15fc290521585fa41f2903c3df07c612b28f6c5cb1ddd476e3c387990cbd46d62fb82f509aa186a8b3c24301de459a8c9c64f0c861e928b7c47308d61a94432516787721cd4885514f8b9e430217ac3b505e944962fa91158b9e4304977861c90cf03b40d988670c3d442630f8109111322244b35105834e4c4c25850fb8d0a4c4c9d490f3819e069a878c5bb0b6e154a137c8670c3509ae137835504d543061c980b7033142761e38846a1331364258508fa38e404421b91dea0ff12fc2e24f1d870e3c7283ec687040141be26f88f2a08f083c19950458e6a0a62814d22f10593fae11382b49fbf13b40934fdd8e4e3f361dd8605105d0a7614c829d099518d6094863491ab175c40c48af853222bc46a4fcb86c60b727e4c8cf0531185e2e4856b0c2d3f1e34386830a990bd62fb82f49e7b15ac2834f1d848609b24abc5d712ad3bbe23b84929c1f0ebc6d3c7250c021512513c60b106926de10d911493530ebc439c5fd10e5) (ReplayFast.packedGroup 6 0xe640e685ef08a615340c488090a8a0d340e5909d20a60e641738de38506069a2a2c31f073207342f784530a9a1c0c384818903de202439b81df06de0b1c1618545108e341ca0a83d111fe22140e5861328b24a1432f9477047e022466293b91a6d15162f7854d0dca20dc2a286e51257355c6ae8e0f1a6d15166f18e631c4e399c1d887270a8a180472a4453856e0c7c3cc87870f361e3c0e685ef031220241cc84530e1a034c9ff81cb24d20bdc1778143027a211c84e81dd0c264a14701892b28f1114e18f81cd0bde0624404839908a60bdc17481a703963a7c1e3827e9d3f0c7c3c788469c8722140864453863e1e643c3879b0f1e07340c481ef10120e6422982c305fe4ef409e81cb14ca380e1df88f5219e04da229c31f103a341c18f878f282a07342f781891012211c1e888ff11fa4aa443181cb08a61fae309928488a71e3c42394150f321e1c3cd8763031207bc404839904b6072c84e861312564a84a3c837705de0a240668e4308124f9411f86b11c061fac9e784610862135c86d9197000613ec2294e038d621e3c7528e0324423a7aa3cc613078e06240f7839905fe4ef41c0942f027a197c86793e5047e51de3518834a8eb03bc084543f871250faa39c7470d5d130630084c0a8e3194432b87409dc70e5c771546f872e49c218fc31f1a0d51b6275946b8f062a3aa1bc3bb0c0a50dc7e65469886a40129f2c07527c9519e1f491c4a8bb0e5ca2e5403815e500aa18c3970bb650c2a32c07502f14e062f49380a8c71adc3a8546189e21712a2bc3b71bfd0bae1758380a83307ec18245b78b6e0702a01d22926094ef61cc81fb02860bfa721c0cd1c854e9ea2b8ea380ea05fa744c01702fd390e1cc819d018e501417f4e0188621af26ffc72727e248f47e648f582e223d218fc31f1ab537d61e294029bbb13f440b482ba73627222d3d2331a6d0c7e15b838b039a0e646ee83af079e23e447d923b24923a8c19c81ef069a0d1c18f923311aa20ac2d38e3890574e9c7018df5269e4e046ff45a78e4e20ac3d98e9e863f237c91d83af0716200c7008ea51c863a2419387b3028e166c2d3882b102e0c7c3b188ef05760c1a9b3c5fd12693a8e0e6838b1bba0ebc1e788fb249207bc9de4e899d4a4d3c7514ddd839a0e64168830f03de377416183470e6e0bfc0a3838b28321d8c40b88150b8e175c2e986e51d12034c9b34ddd83de0e2c0e68ddd28c20ce41e788fb24924ef2a30cddd07160f2447d9249039a518c1a69460a8c737741c583c911f649240f781cd277b4ef406985ed2702350c2e98819102e1b943b1940da81a49a2a30c38b1ab24ef49a785ed2702350aa2fc3c324e551460ba8330a79717a49e541fd858607f444b880d28a15176938842f27fb04a49fe54538252514aa2dc1730aa942ee85d877aa8b3184c1e3892aa8af0b1408d82fea8ab0e2c40b5453815e0652a28c2c3112e0ef44079376a89f0e649ba82fea89b1cfc08154038e7e1cf4a01544b86aa0f3aa16c79303ee0c1278ecf1d070e4baca165449a7aa03b494953f9a7f23b8a9eec2bb27b9511e0fa82fea88b1b9440e826903c20c02495c92b279d510e124871f053151061c48ee2a87f17540cc450d8c021432a1ec20f065d50ee1d693d4a87310842aa5437a47a06c2a1ac5af0b7612d2a19c1df280950c640c92af260924662d68918a85f203c128838083fb0e640fe879306014e9e2f685e9274d4fc630293f0a7f74fec08553ff81a64ffaa16c8fb079d4f6e2ff93daa5274a4c456542b887a469a966c0af25990c7e1b1828f063d50a61db81b2a84f06341629272a84b176c1cb941f032d4cee07c933aa77f07bc11f422392ae088c9df5423828643ca9d7c0eb076e4ebaa10c07d01fd507e957842e9197232c451541d84f60c1283fc1a301a641faa0dc0ff1e6d50664e492591b3e3312a0bc13d028600ba4bed24912f950566ac833f19e54fe694883cea7b317949ec53f7a4860f3a9edd3c3079d43fe1cd90fea787490c0d953bf8bae1bec9db430f861e21229d3ce93269e3a22187cd5d061e4fda345c14703990c3e345830f262b190c9d3430f9aba33749ed868b061e0ae2495c489125602040e052cb91aa37349e693f8861f20cc40592cb0d9e0e2c38c8d571bba0f3c47c897f11f6492498a88ff25520e643ff858d03de1cdca068305058a4f0c9df830f05114efe02793bea62b1d8c3ca88170b3e166c2e98dff1d324b4607784caa5970e641618331065e02040f787370d9e0bfc3c187ef25a208a496552d18d56076c968865f04a20e04144804f262950463b18795102e174c751540fa4be081a345c68b27ee3572a06c37706d60c0299dc0f7005d366e07c8211056925ae3b1879512d52ad62e988188d171a2c4244a8f858e1d824b5c815102e1bd42e98dce8d17357466e93db0e7a0adc1c5868b0dca1c4433f86830cee0c143ff85870b1a25ac15682a9047e4cfc79b8d9b079e23ec92488190ba6350a4b5c2c312d60c02345ccdd27b650343458a8e921f243c0214a8f9aba33749ed873d0e7e0adc1e2880b1aae503ca0886cf0ffe161c96d8a8f055a0a8c99d82c7058a432432f817f1e6e2ad2a09d2a911fd50461c587630f062b5c37a92db102a2a3c4e4865f24b22c941d483ce95af2b5456b865ea81f0f14161832f055e202c96d933a8d17))) (q (ReplayFast.packedGroup 6 0x1e9a4b5c96b1d2a375437b8ea692d725ac379940a92d725ac6e854e986764b82a73c3a1070153961a5832e91c70cec47154d78bca12d4a6b84b2a9c7009c01080fa8e471c8ca70c6b30ea1537e3db85610fcd537643e8380a9b702ac24154d9804a007c07f4981884e2602a6bc3f309b1535632287a0a9a717942e2849b0a4d1d763ae87a09dc70e5c77154d18e8a4f3a16dc12905b5533e165832ea4b70ebc92d44ef89de1d82a66c7ef0ec1532e1c49232a993194c32c8740a66b163499a4169870a52ea0b2c389079d00260b4800902c94fe61c493f8a98f4a3c85054c587222352a61d0a1255e2512a60c611297952fe1e79291214152f62c0931685370a6c47c54bb875e52e61a083cca96f23e491d8872a5174a2c1e854b5894e147aa59c3c1106952c6352865ea95f004c07f54a581be380e1df8e02a91f083c6c0548786ba25c29aec1b706652c961cb8b2490fb13a427382ce90bb0ea49ae4131825604c442e429f8cfe21f203bc29f00ed0a6e9208e26852f0a6c1ae8296a83726dc2dd8e4ca727229c4e4929491c7238c4aa52718f221e049dd50a1871e17540998196a08b0ea41e64ee39dc64abc46a4e4387664e4a6e9c6430f41370e1da8876964b4a3c924927105ae10ba495c6790f411df682283c88ef3009400f941a863f1e4432f430f87ca0f7c28f41bf8efa18dc3bc416b861e0e74404948f039a06242f781cb07864a840df82c3068e23d49338381288e06ec0b582531b8506fe0e68189061e0e74404948f03960f0c95085ef063e521c2a68e43034e06fc16382e71256211c5928613250a4f3c9dd87070cee135c8d78dd3235a1f448d34e3fa0663fd4083908a9b874a1401741bfa91e0c3c40481cd03120e740e583c3254217bc72181a7027a050c0df93cb290e15341c082531256211c59286131e6e4a1490f947f0b264cfc71f8239214211c46e18e629c7f0c0411990a108e238fa850c4d9214211ba495c1cd061e0e742f794870a9a1b9441b892b1a0d52361d7887684d30e1c1344e43861e0e740e685ef290e15340c48809291e072c1e192a1063e0b440ce94a5108e184c9429337058e0b14a5782ad27763cdc38381f70cee1a0426b8e43097e000c0bf85c5291a151c2a584691b8647dc8fc91f1238a47743e89132a95f072ca5293cf108d4cde99b8306a94b0c3c1ce81cd0bde521c2a6819d069a0c7ca4781cb07860c0c1bb880903124a841629495037e0c1411082b50e32078405786e5195609ac975898d0e9e355aa43c1cd061e523c0e5878f290e211aa49d3e5047d521e0c4839d10120f0c95087870f3217bc3099285279e4eee39e93baa82b0e04a04c2a3279d3a267218e8901b14f1e0c488090bde184c942839d07860b0c9ac92a123b61cfc9e7535f870e09b2749d2eb04d9374e6e98e93017640ca9a1c3a90f66180497fd02907a14b2e11082b49d23004c0a64e63a15640e4083900e9c970c0c02a8300837f06fc942933a9c87007400980d89c7f16646e191a49c7318141dd81b09c670e743cd85e70a9938ae1dd93429c4f0eec97f4dcd8f664ab25e7c3ff029221a25e2c5e5096a16ec2934b87979e2f143928b869b8735646a1856d1a3136f6948935c964b5054683430f90920c3c1a4948f077a298610782a492d71bec748430f9ab621246798b25291e071c0e581cd069a0f0c18f82d11a0e0e2c1d483cf11f223ec47f92f325d64924954896b1b7a2114412880b0c260c3c7218cab0382055469b8d5714c2346437a85fb081a20643a9859d088a14ea6dec38b07360c7ca0492cb11aa4f2c0a38dcd015e0c1437a935e964b523c0e381cb039a0c7c1688dc31c4e36f45918b25131238cc2f69423108a20944058613061e390c71c8e2b2926136479b94ad243e398c71f4dc3a91e071c0e581cd07360f0c1688845104a202c30992a11b8612142f69423290e390c79b94ad243e341c187949309b2046469b8a611c963462731c1191c9710348024e4387860e6c15094a49b870c7c6e1838b07524f1c1e74dc39b86398c72583950176235472189c4a94b52941c054ab883e11c2530d42314ca29846a694ab036e487ca56c25301923aa2a55c3c30c22070407c80f728465294017813d1fbd52a62bf84e5136f0fcc434417182e226daa53c67f0e215296162837b03be1214a119487267507fe0a181ff0609496e92d882e8a333f341dd86050a31528e3418710a9430b0c3c9878326ed4d664079358a93f13942bf85e507e6147aa4ec0ed2526525aa4dc64d0e2152660b8816b005d525e1d993d486330ed4302934b063206c29f9c80d27e5525602780510609426e2f2909aa9270e6ca488143008e069aa48d3e50135508e2f6839b2845523e18f82b8a8a30f1ca28548d89ca149c291857f113508d611a8538a91713b42e254478736050ca235411870e0f3a87fc79b21fd25ae4b59410a9130efca284b6396c62d9c017548783124a142f68b66a90b1e5487f54798f2a17a4a3c548385fe1a1c1815481877e0cbaa3fc08302fd23d61df88f4a8fb0b0c87f539985864e62a3dc243115d51e60a39052a83f232c1365269875e0f3a829c581249d4116936842e9d4b0ee407790449d3f0b0ca284e678bca12b272ac6b70ea5380e3088175038122be39488ae909b21340484545a83e4dfa229c5bd0b66148218fc2b7063e) (q (ReplayFast.packedGroup 6 0x23044a8806d06261f6434a823113721ae421886370cce19943e58ebd1daa14cc08a85111d993cbe40788090e963b44720c27d29452566987925f12e61a54118880f101a202c0ec95b91d7a199cad886b91d820f8432f86831da21d2c3a08ed2820b08cc11881051dae3d7403189590d1a3f04797911d1186497c19a89732b923e1cae88431088a04547dc85130a223902ae4c443043d256603183e1101e20340ec95b90cbe198434389591f823cbc7e987df265d25667e084431f0d041611982312ba656e4ae481051dae3cbc7ae95d512b244747c955d591860cd404880391f0d574e7ae868d046204141198fc11dae3cbc7cc843d223a230c92f833512e65746160809121023bac01a8fd304f6485478c55cf886208c47678eb3086a1fcc75e8eb10a260452ae6c6630e961ae2ae5cfb1087a3b32ae4ced71f3210dc7c355c79e923c847b089651edd5716adb8ecd1f1e10dc7bf55b7ab6e3af421d8f72ab6f10cc2208ec09e2f57147d04f038a2a1e7a720cf19268e3f4a704d5b71c823c7c7a68f071eb60c5429b82d71c1139063ec83131c823cb47818f230cca0b5c3ab89a3128539063ec911d1182254472085371f2e4d1c7864e41862620243f98e411c121f2c3b58f16ab8b10fc7bb468f8d121a3aae1c549023157063eb87e31edd56fe1978984ab7b161c2a755bb8fb21f5c7b255b9901e20340ec83df0d12197aadbc6930d2a3d32adacf931f0210dc76755b38de64c82ad8c667086a44daad7c6950d7915e634a8578a6af0ebc2e69356ab5b1c9c29f55ab875a17e446d547b81e651eaad4c3950dea4c826fac80b1be9569e1de8834ab4b0cfc82255a3873249cca178744ab4322cc98148e791ce250aacfc47d0965567603d9264a17f1a8485f519585aa472a7f9d19f232a11047f941ed808a07b2814c3af0bfa40a4a9d559ba51e51baa8ac5f72a2a2532accc5dd0a3d565e9ea8d38ab2b16ec2d8851e87d70fac2bb44d58bee1352ac9c5e50a3d3a4600f8e90a6e30e1437a9370ab23178c0d3524f8bba15f492753ef873207bc9f742e587320ddc1725093a46e1c3c407909285370a6c1e8558f8bee0e2c1d7861d12ba259c9249259102e0f343b1958d86721ffa9abc38b1dc24d5c4ae896724924964a2a87d50799562e1c586f511d25042aadc78f2ab5562639283d32b0f1d3c9548960ab0b0d04abd55838f6247e2ac0d50b120155fe352929eaafb1c04978557baaa214f2abcc7070f2e1532a5cc385297155de2f985650c3555d607988ae836b0eec0da42a586920a926cdc3c31b354b6603292d8a73b1fc49bc43f1806e0fc27bdc255273914361dc850c89df0e6c7bd42cd859a13baab9c03700051c5e0388716a2d701ec8b54fcb871a3f2a990c5cd264155c667e85691a05559e1c49566917317dc45c861aaadf4c4c17f556d872a205aab5c025029955a62b185691735559e9928198aa8b19ecaa255658a220c0a60ecc1d181150a60759428aac7007400980d4aac3359c2b78d20a7d312ac9f45539aa722fa2aafc2570dc555068e79540aabb0e2446d55419ffa550480d555b873a1532a8ad51513a9135626a861c917322e44ad52f58c364bd429d55598bee2532aabc36f06ce0c02aaac5f7075e236aaa9c61f2aa312541e840d9804a005c06c554f858e223aaa6c11f0299552e2f7854caa930ebc29f53cb87364f2a863c4e9218d54a61639528aa8f110c8e2539983164e62aa2c053275154fe2fb861ca39f54fc8e7843723cd550ea9f8ffd2a8310d4803553f887a110c8dc4df38b9617246f9553d8b9a17245d5553b871649a2a9cc56917dd5256a4a90f8aa6f19ec9d448d98b9a172472f432591b20c92a9ac3af112154ce917894caa63340c2ae8d04aa5f0ebc415552d9a9215746a94d7b8b9e172c2e48d7aa3b70e748ed854ca6af17dc9ab42c5858a0dec1639460aa570e6ca19830306020764a0b44ad8bda12b2137c15504dd431e16290c6a57f190c95f4c23875a0f3a60ecc1d1c86308aa94c789111d43f687e8bf6a7db0e649f65527a3ba47c421e900ea7d31a049f4552586de0d9c18355238782533a137c5f904de06c29e1c3ad2785547ea8f85650ad63502893c80b0586449aa90c5f30c35547e6a8855d1a8d54761bb836b060d546e30a81ccaa330e1c1c58adcaa2f0e6c0c49405a54250141c05515924a1872a89d26d07a1544632786430f3d20ae1c5882b28a9543e9a7838b25193a2e2e685cb0b923a2aa86cd030ad6342a403c8071aa2158c68e550b924a187a9fdcbf7067e2f9260dc3870716306a846d3fb07a140d62f985389fef42347fb810720694f9e00e93e6863f1e0418f5509a4f24a44a0854eb8ec653aaa83c63b07a14af633b92bcaa0b0e2c92254e38d0e1e8207dd4e301f6197aa16c34d2859540e2f4852091c70ea447154af802a52ba07ec015002603f207dd0c9005203eaa77c60101de53baa80c5e70a3d4ffe1cf93fea6c317a41cf80cd26c100ee075803aa7e30ee49f849999332181aa7fc611262d53c637a94f0a9fb0e1416f54fb8dea49ba74cc9451d3153b616494eca9f30e2c40c54f789d6153aa7ac4ed024e0dec2e243e989be0fa428154f384860e3442a54f18ede2052a77c7350c0d53b61a59266a9d704a416f52a5802a4a92a05c0cd034d3a9e1de943c9d2b168c40c4dd18eb6) (ReplayFast.packedGroup 6 0x26ba22cc6830a3a15e2049c0932b72202433186651dd23f1413d84ab257d024e31686b1088e11241b2868308b210f4032840b2b721a3400484072b5e25cc4bc925f20c60cd41048857012603bc3578eeb2b3a3c0222ccf5308b200cc76d827b242a3d6c4b7897320c624fc7ae445988b226bc13e8665242a3d6a341c6831ea63c1c3f180351d661162341c6830fc61f647dc4683887a0194adc868d10161a244d78091136a198c43683350516418c4bc88570d821ca43a386828d1310f401a8f0f27223c62341ceb31f8515e621e840b2b721a3434480590d6208c44068809081204543cf87a708e21f3c0f782fd094612842bc845921a226d222ccf570cc626ba1b2c447089210f4344862d101a20241b284590d063d6a22cd5b91eba1f64346866521021d5c4ba899d0d1e045422c8f508d1f13cc289877b05ae3c1a2bcc033006a3b621b2c447089210f4032840b2b721a34358862d10161abc2bc868f1fa60d94840468f8d12203440486828af3202c3ec8747056e2592224c4470d1208c4316880d10123adc22485790d0714443f7879e8af301c41188ed50cca1f7c2bc811509e6144c75882d71dae02543ab89a28af301c421884b7880e3b5a224c2311d9a10e49c88ed6888f56e434682310c5a0dd4405837b088e3adc76086a9065e3b5c76987d906263cbc7598e451da257344b9925f040e1cd471d4447896e111c7598f94888f12dc316844708923acc7ab800b1f66018c22289b888930db41bd868f08920454288933711d609f47ab8683001512de316844700122614041883f2b721aa434480830cc61a3425b87d90d761ae47a98979088a0cd41608edb26523d4225bc6632b721a347ae8fd11f72018c22295c1264615e44bc8293066a3c0425b82c11e32256477549858cc618b422395b90d1a3d3435d8f9892b309ec05189aa8d771f6498690ca888f0f9c75984471e9a3e5403186630e963e642038431088a04544ac85130a223c344b68f96888f56e435484471fa21d2c0054447ab721aa41f384471f863d643318063080e10c4222811512b21a3c2888f1512da3f3a223c68907ce1d2c7918fa721964ca422388c31dce045419a80330c6e3ecc34785110d073c4c4b68fc48c6f11149c6462d801208c41ba837b1d723d243168f5f2b7218dc7b086a50d520cbc7b78f671ed6345cadc86a91ed61a947b3868d00c61a0c35d483f8a9211246c346bbab721aa47b586a51ece1a344c28431088a04547b18f65263e14447b486bb1ed918de31b82331ecd18de3168f5f2b721a341188eb91e92018c004843d0c6e20fa4c2d2c3130920fe21e880f101220fc9618e411ed120fe21e8063101625cc92f90630412106c145852b0e8e3dac4cb916b1de518de346880b1d663da43a58f6b1ec63dbc31b932306cb25cc92f8365041118de404880b0f9e20fcadd462d8c6e3d841198f6704623ae496c8f651012202c7b1862d1089224e6f787251bd918de407880d03b20f8431b8f670cfa52c231bcf49001208c475c8f6f0d3e0dec1ba832f07c2110c31b86a91ed6224c5208d178e9626167598f689127018c341c97324be082468b828b130a3bca31bc6670d3e08c475c83d700c6074c407880d1016076432f86830d0e07dc7b48f6d11261d5c4ba897320ee497c36a82091ed60a2c3a1400980123dbc11880091d723d240318f2104663d9c1b6837b261e230c92f833512e618dc77c8431088a110c21e8f651ebe3d8434788eb2aca045277cd32d1eda48549e98f0891272034404866708861af499687cf29c63db231bc23300123d9c7a48f21261e497c4b988bf25fa1a541188eb904fa09ec7b48edd020a3d7c31b8431088a10f408a8f651ec214447048f6d1ed61aee3e895cc8c6f198c7a48f21261e497c4b986952b8e1aec704874b1ed504160198663257501be245906c801308cc118880f101a0764082863700de3d54793806306261a7c86588c11186493419a8ef91f0200e404884312b6a0f8479482d111263cac0f980090cbd3cae83e82011f7e190c3fe852b253d224e00980551e22224c3f94f299012202c4c88eff8f9e210277cc2331eaa432c461833511824934189880d10121a24adc800911d60b444c887cf0faa1f6c7df8fb10a221e7a004c2331eaa018c405827b056e3b9401982c1011a10c40838eff28e6040403f81a91b0e14ac004406f820a0dec1ba832d00de3acc77c8f1f1eae0c543a58cf49df33acc3ec86910c6e018c86588c324be0cd44b995cd13220b4477c95c91f053be675988eb04f63b9c1608431088a3e9c77c8fb292cb25944754f239ea23d2c7a6931f1ead01be082863706f60dd4196806e92cb0b444c8406f8fb21a4475989651eae3c7c7ac86631e521af44b9906300de3c8a794c43d1e4738247a649659d661f643488063012a497c4b989651e563ca4991843d1c123c8a759c80f101239024b2c063012a497c4b988c3066a1f64348899105a22594203809105824c8c3308031040209f413d8ee692cb1f644c882d100c6025446183352b9210c4222843d12b225947048f85022a1a3c2888f15268e3f3a704c80f10164cf24b2c5b90b7a15647b9811509e6144c2888e0892b33e3c7bf8fb50d5256e231bc23304623b3c75b8eb30d2a1f644ac86371e5e3b4c3548ec112ca14dcae784391d9918de987925f12e6)))) (q (q (ReplayFast.packedGroup 6 0x456c42d40a187aa02844f089a70e3a2e62050c3d50e4a1c6c42d89db155a252c4ad924111e606d4050847a8e2710c426846c18c921a3c1ef83e10cae0f944ac851f0b5a179c387901d0a9e1892347c11700b2195c32483e107be0f94219868f0abe256428f85e70e1e1894805468f87c2045c219900d07be0f94347851f0b5a153a347c11709f229522afd569176a157c5d0462596c22edc3798bbc882b183c20a411788620f7c7fe811707c7136402cc3df07c2571402c81170c4a10cc21d8ebb07c51a1e21f90088c4b016408b83df07c257143128ebf07c5189602c811707be0f84ae28f7107c501661ef83e12b8a016431483e387c60f94312466d8e4a407a314d00f07c20f7c8e2843723b901661f083df1ee23b22014c029114218c41f083df00b220fc3198f8880b30f841ef863300b1189631486250b8913ee9309302822f045c1f083df09f5188e221946889f73fec0c1c4332009045e220866c81af1c4ca37403f8bb623849774029807e2994318862b003606440148a450d0e035c49f86230d8213ec45581170d1e27ec0c18721250a1a243068b7916b22a9c3b2c0ed1c4d1c863198f9c8d1f02e44f34623948a1a1c347872116b9045e1f183e5022e188c81c472194023b8c5d3468f948a1c842c4868e8e4300fc532441587c20f942a7403f8bb61f7c4b28a49127e0f541ef895b12ba25844bf928f24921b04954946f260a10bc9778129015e00fc3b186710dca241c4888bc513ba2e9c5008b7b26f61b9c05885f515a21d9420a876b27de2c2220ac671121e495c098872101d210542664765974e2dec4ee83d50eca495c39094e092cb24fc4b2895d251e4924982848b25dd25962ed87de84bb02e412e49598bca0c3a49fc93f11411f7e3ef861c927f18cc1ef8f771eea20fa468c12928dd1a1e26786868f6b1ed430d4857875e0f32343c5df0d0d20fe313862b25091f7e2fa8a4e8f6b17d42f98b808ef729cc2b28a5c8e2b29542b58a728e274abc97746c1a51e4924a378501085d1a3e1ef83e50bba1a3c29086bb8ec604a4a12468f87be0f94acc46899016182c942468787c60f7c90384af0dca1a0e057943089f713e427d94248cdb0f841ef843b236d18de321864d0e250236083808c8c5b01842694579872a1bd42e68818896f0134931403f8cda00fa22cc52111a2148a229c045253111268b18f20884f16e42de854f1d6e3b5c7608ecd062614bc7144407ab7657047dc422f889a3cea110c631044101be1568746807f00fc03742218ff643da10fc80910160836319884483eb01c420341f383e61ca439a8e7c83e739cc3938e6e81873e2c762843b1f4101667bb8fa108663e2a021c1d30eae0c74320842704190026110822f06ea0dec004862d0086030c1198f5506ca1f3c1978fc1043e3e4c0f9805903ea114c2248f1083eb3f0486588c3066a17042d98809101609f413d8ee5006607d408a832b096611642c5884488b3202c3ff863305e507d6218938c83e70f847e08313101e170440685b3101607647c081f503e609f413d82b70cbe3eec25a8ee50d52122c6ed8fbd1c6e1c9c71a41f58072020c7e090cb11860cd43e78063101a20242298f1112da11240488fbf002e07d40fc84410f4e3ec42c0817e88a7046c90a87ff0a9251fa224c96d13223efc168907c843f18b402182331eaa030c1188fc12196230c19a8063081611247c095b5043d11261198043018618b47aa83650816202cadc86af08920adc3a344499f821f3c4b2442d9cca0a421b2c80910162102186cd1d19d20cfc67e41838c663e82082c9cd217d030e021823104663b3a049c80f101a0f84a5840438c5a0024118837506f6024c0218eb71d7a1a5433380c31d82041400080691d5e0cbc76b87d90626060cad786b908623cbc0898ed2830708c476b86670d2a2034404897512e64bf492f89a5040e0a2c0c1852b0a921f2c7668757087e106476a92991d621a1c22c4105846204144b9925f012a3b5a082c23101863b0404186670d2a0c3476685491dae1f6420386b908623cbc2168ed28187199c1188071086a12da021c0930c5a0d9402180c30072199c4d740c3887a3d2c7c390cb2146030a021c365012618b400480431e963dcc7c390cb24be25cc06184451eee1ed47bf40c38d2a4c8c7598f8280870d9431680090cce110c22980c300864bf44ba810480870024316836508a6030c221866700860cd44bc8105ab5e3d72021c62d06ca114c221810508923d6c0218f06820b199c01c844320da12149b684f3001218b41b284530186203c404805502363d74031863704160c2c0a8814d03ee07bc38a85791f2a06740828ede8af351fc2a48fb88187110c333837506f61a4419786bd12ea25cc97e925f21963d347ad80830186010c7a98f070a924122229c4430cce00e4407880d10121a1c22986910d7a25d44b9897925fa497c19a936d20da432c27984850f4e07d40f787151eae04140488edb00be43e477844538d0e110c333880f101a07647cc83e10cbe1a3435e8979066a114a22cc4f305fa1e9a229cf5d0893018cae4436581261f3c31687d90fbe3f4c406880929c60bf434383650f3d111e9c5936c86cb114c3e7863121ed024e316844708920d9422c80930fc61f7c7db40938c5a111c224836508b2024c2bc86630cca3acc7e245798066) (q (ReplayFast.packedGroup 6 0xdb4404837b0cf21944495465b8faa0c4c705464989ca15f428f4629834e148429180530d0a126c20245519b3e490c9f844ff86ee0dac17f44a59012202c3fb884087c354c468343d5802e4b92187d1f32072122c8e241f58a1a48f442740598fde0ca2016c3892b49006e2a888a1143628fc1f08615061e156c1ea80590e2a13fc01681f5094a54f400d9555150112961c58385162d07d61d181f487c30c3c2ad83d500b21c5400d8a810bee28fc1cd83e10bde15343728a6d1c1e129430e85c916f512964b08967255249643a983d10d6256321f0ca3f061e1c5400d8a8109fe156c53c953d0d9e563a0fac5ef0d3a15340d381cb0c2212940fa43d5861e156c1ea83e10e2a051c39043e18ec628fc00d878f0f2a29e4540953d0bee214ca2a43d58ec6192432d83e10c521a741ea87a68c530f843b1830f0c2a0f5452a855d20d629721f0c30f0c92196c3bd87a112de1a743088a3f061e156c1f08a3114420e14953862911f10f5651f830f0ab6006c1ea8a8114f21734a97430f947e228450d830f10ce1f3c30a896514f22444510430f861e18542f78a810fd6072a187c9e710ce187c2fb895b248248ec4a682f5061e28843b28a4e90cf28fc4508997133a18545498a0d12ca2aec1d688671721267600d8a80932f209430f895b2476265a450c615114118a692086292445215e1c48856932f28fc5368a81291a293a4b7ca3f14e60d0451849659092211c309869c864b0af419243e58bee24d2187c30f279e2a043d883e4912b0ee4ad644ff8ab613fa3dac3b90e6a03bc260468980ca42922a8ca650c62154232bc151034d194678182fe8c4b469c8cb843523390f961f083e5146e297430881750ab1157e917953a89a30eb4a0843df8bea1862187d471061e157c1ef44b987560f3a187c30f0c62073220ad5870c3d0c3e2a881cd0cae1944187874087bf299400d88310d3a2122187c55110160c3c26b93e311290c3e1f083df09fe11ac0b2c23b08d101662f4830e80530eb40b2401b947e00a400d8615039a01649a286131016185444a84d7148a07d632883df0d9e4f82014d34514da1fdc9e787eb0b8e006c2ad87b512ba49244b088852a3618542f48591082a0554218880b0c26225434e896724b24aa44ad92f3119e1c641f083df00521d3c3a8862503ea135c2368089021a08c415b80030972099456f41f58be6198c1e8868909be4a0429d81f509a20eaca25829489a32bac3798afc882b202c9a28613112a1a741e3861507c20f7c0e080df09ae11b4044810b005327ec508896f11a9008e1c588d4803720dc0149345082a161c4058613112a1fdc30a802300361344522809b12c926161a5904692df0e2c41b8a1092231734488496587c20f7c4b2908f086a25b621e8ffa92cb0f841ef91b70c46477a4acc92312c11a263448baa927f0ce4a3e4911871656aa24ac49507991fae0c587ea921f1c6426248f7a5da258430c4895831217b4942485b8bca149a01dc3b700751fae40587ea907f1dc494147fda1421f7e44a85068eef49b49534713875e1c4a390c3df07ca540a38ec3a3034d1c6e16183c106611c4e1c294b729751c3e1c588f68daf0e4494689448d8314dc8a3469d901206242f792848d1f4a440cb468995e62ce4ac08d9e8cdb0d340f783048053286c0148a788c5305542aa45f192ba49244a242a587820a922a8c55109fd157e0c485e30d1115462a8863307c20f7c11d846a8aa30f7c1f084ff0c6611a227fc059148913ee304854e897312e45b686fb15b512e637986f5159908963048550836b1a6c93d4059803610c4011809b00b1045ea8589c6805b00b400d83df07ca045c0a840a1806e4c0c33982d5116e267c3bb40598c920f7c1f080a108f6194421886d1036a1fe402c80a107c20f7c8cf8437233106d602c83df07c2028423d84310ca206d421b91d5045608cc8bc915d219600dc45f92b726064be48e941b587be0f84050847b0ca210c402c81b525f247a20dac3e100b247ac05083df237200e423d822b046645fc8b084fb219501661ef83e1014211ec02c84310cae1944324843b08821b443e784b91fe64be48e191c1044a13fc2af83d512b21c3c0da91bc89ff195c32883e107be10545c38741237d08963ab844108760f841ef85630ad21ff48ba822522b200dc339930305aa42ea25cc3df07c2028423d84310c9219443fc86d088f7473c21d8445088246ea207c60f0b890f8e21984391ffd0f563c683d4822f147c2f4814a814310c432883e107be028408b954325f2406a08bc0a1022e0f842188651086610fc97c9008836b195c32886490cb62f045b386f31795028608b80590cae194432483e10cb6028429581b50866158c2af8bc112b20f545b3870f17961bcc80543d587be0f94a8041b588620f8c31440a1822e01641ef83e108621944324868f2a86401c810901b0ce21b4436080a1176a2e6c27b81b5170217d4207882500b22ed42e489df0f9e3b1c76583d510b620dc811895b12ba2cec5de8757134e23cc924838b0dae20620dacbbf176e195c3288b810e8219b2050c6c10c921944218868f07be0f84aa1901b0da21f3c3149021200e3b1c765811700b2195c1f28713090a408c2a785550be2183c30881550e82407c5c380a116f62e9c3928bae81431d5c34e867109ee13fc0508b8d0972) (ReplayFast.packedGroup 6 0x3cfc7b2866906863e3c203913712ea4adc8268f0f26263edc981803704523b32035c317040e030c037806b1efe4c640048f3f0cd220344048f8f080e44cc89b82d1041625d497e92b708a6258c99584f30f4e19fc2528fb280d70c5c10380c300de0d0c1ba8669080e01ac7b9913712f20cd41f882291d7901ae203806b1ec21a4c33492d9226e106475c897512e63c241bf9063089101ae33487e300d608a422e92d91f2e109c0228669101a202497e92b708a6258c99581eb09e60b443d3867f1f2a129637b86fb1cf51176334880d0b7220242de8ec11daa44cc89b82d112ea4bf495b845312c64cac27987a70cfe3b442a78ed70df614bc73b442792ea4b247cc437f823601244134375801217042dc85b30b7a3cd46d292d904523ad21a1d319040d0c5e0618207062e4c647c786b10452572a18bc44508724c641148ec0840f030c358806f0012081c11f421f86764112103c0c300de2024405821f06fe19a418b8875040e101c1a18f5d1e923c1c348904d083222dc95b8f4b1b1a25d402686850d7a21149d484390c2a13cc7a684270ae90d0e18b887506fe081c34a83430e2a19421a1c37b06ea0c5c43a800906da0bfc197837f040e0d0c22e87150fc61a5440685b3101216f47858521087e434c96387a71c6238b433f86f31e2511761898f1886871f8c34a8669209a0b4c20c88b7256e22a44ba83432b5e0c4c21c8f991f5e3e1c22e8e09001657347e8420790ea3d947a98f0f209a22c492f820706263ee2103cf530d2a0dd41bd89a1040e01a414595bf1df90c5e404880b062e08347d0431786ea0dec196837f094a3d2478f87e309a63c1c9898f4b087e0c5c67444d3a09a0b4c45b88a9062e0d0a252c37f094a3c842698f0922063dba328cf0900120dec1b682ff0b6620242de8f5f0a421c8420c44d380924c4c7af843f013601e4ae344a59012202c252820d1e4912963f186690b7216f4036911d265e22fc21c92b7209a154c25293131e763c32252c8091016083478b437f80123cc434a8f331e7e1f8c1bf8f1b10ea3c1420c87151e69109e295811886ff1a54004831100da434c79a93131e0a1fcc2998f46851f1ffc709421f80de030c358880910161ffc420420b9eca0b547db40f19f2e0b547b040c3841608ec105806f018603c47668eb9001220341b6837510120dec115821f1daa134c97c82ff0d4a4c4c19795b7084d087e75b8ecd00123ad475c880f101a0db41ba837b0ec61f8416a83011dae006c189832f15fe0a3c70540f180123ad475c836d06f61fdc328822b06023b5475b869d05aa196c76b40c384161294105806f045600240618f3f043e19940788f44843f00247988f3306fe0dd41bd84410876000c79a8f392582382433d80931dda0ad47a1832f1e8e0a4c1898ae281e3002479880631e6617042dc85b30b7a03c479a867b043e36949c88f46843f00247988f3306ea0dec049832f1e8e0c4c58d40c3841601bc115803701861994396821f1ede1bb47ae421f806e087c396837b06ea0cbc004836d06021b2c7b28f5305aa0c4c70246cb8d4a00241bd836d06021b2c3ed871f0e870b544c8472d9eda3d6c7e9938d1866432a38fcf5b05aa01ac5808f4b0cf6024a365c0371eda3d240319389003619cc407880d10124bf495b931b20c23d7c12d867b0636197c7b48b4f0dea2d4210fc21f1f423d8c01b86cb1f2e3d34376d30311664e32365c03700ca0fc4437886d256e418c98189031fa51996105880910161fb442040c39012202c061820b00de202440588410d96024c352800906f60db497c83011012202c332880910161bb41068faa8ddb0b5451640c3841a030a332c20d1ec5134e3f6892a85af00242698f331e8a0b5c78244d3a1120b5416c8f08863719dc3884317862a3d72147c6c5279109260048f4705a63c62110c7ff05aa384a105c809101608347d241d3813601240d3406f843e0024405874300de19a43318665273a3d02037c7eb044e08843a18f5100c6002403781d312f20cd42698f4683a7202440581d280df1d0c11382211ea22024405806f12ea074e77f95ae80df082c0378743044e3d4434a81d3049241da105c22704421d0c3f5820b1ea20c6c34a83391012202c5aa8b530f661af4598897307160f2c92f88f922da48ec2868b4a80df089c11c806f04421d0c3f5820b1ea20c5c18d869506722004404880b0eae1ebc3dd86bd1cfe3a044b987f124be3ab47e78e4722da0a3c1c5907907950926113823900de08843a187eb04163d4418b831b06722004404880b0e5a3a04723838b079623e447d92490dda372c15b8def1cfa092438f8eab11dd1bb612286ed1d2a23ba396c6950f661af44b9925f22da1cb47d4420b8fd61d0c110820b044e3d42105c00900c6000c404880b0cd23bfc10547eb846e3b123a1c2391f49088611c82210fd50fbea7988fa80df2024405884104421f3c3f8823700de0fba332c0090cd219947a243ef90160fbc061874705163e944298ec487df0024407880b0d521d0c14587eb1f4a214c76b8eb51d5e3adc348866900d20fba429c8530cd2219c4b9925f22da3d42433d5af0d7a1a447ae485380123cc47a28f4722da428c99647eb9f4a08dc76284451f4107ce0f988931bd11dee03c93a08e431f3c3d14715809a417a34ec37506f60cba328c009101a))) (q (ReplayFast.packedGroup 6 0x73c53789d914b228741d685ff12c62aec953950f11420b4447c88fb02ae056c920928f0949258e5378339067e258c5194abb8bb60e2455d89c91222205a55dc38924b24a9c50e4a618732298250dd51312a5280650d8a0128492ab60ef81d927812986511958b14d11fd618387f505fd280e41d84868f5f0d1c530448794ea29f424389dd0f5e0ce450b81d90bb654bca9d871f8ec623ec38f830493f752342868af693e3077c0ec86bb86021aec17f47af890e277450b87af073229d44ee8a7d0e430ebc39047af890e27743d78a1714b227ec53a83af0712176c1e688f92476113c562922b13e127ee5ec8b2f15c2284c1d48dbd26fd1c861c481df03b2176c3be93fd0e411ebe0ed834913f5121e50b848714de076c3d7833913f727ec19947af94fa0ebc50187af1775280e53e83af0712077c0ec85db155a1df439087630ede04a4585830707322b4c32d8a02955b0ebc3d74487942e0e240ef81d9090e2f645978bd715760ea4016877d11f61d8c3b7928f163251bc094830707322b849bf8a12890f0ebc566885711f248ec55688731642121c5be4acd94de0cfc5968b210f6240a255dcb2f067e2f5a556cbb9089e2caa553ca6f0f6628ca54fc38b2762205a3bbc38b06821ddc4824a9383b6077c1e094e495031734a2a4a3f831628fa53cc3ad07522a7a539c39b149d29b69198b8e94cb173430d4a5da8de2956094924e949f077c0ec8147060d29262fa8b32911706f417847e78fce222c1e84a4587365642520c5cd105528fe40583c7254128065008a50946f0eac4484a31a45e52ea38ec5ef0e391fa61e6888b0fd125de4bb8a3294432c0c3b78b6e9437286c583876d1629286e3b78775175128465e386f515a928365888bd10ede2f52500ca2d0266285a4fdc1db004200ac0ef817b290205fa4f3caa511aa2ada4cec99d1581278656c895716d1277e19d83d0936b2a844da8b4893bb20f453a8a2d072228ec534883b14fa48cc52549db94960eb40768877140d27360768108937306a40e249b59682497459949ab8a1a2aa24d3c3ad075e2b024d2c34b13471b3c3ff499d94264f545cb49978f1a414a4bcc60f297925de516833b147525be00c802b03be076418082ff0f2a05324b2c18910120e8c950496383b60cca495c8f90b362d32488ca6f145a1dbc53a4903a7860f42474c6a52755116e26b84d908b612d20c1c47b2a4e060c459c3e31ff122a606185b30d4611a2450d2e10361227e2ee83f3068a16242dd85209127176405c956690cf0eb49fb942890a717ec20684cc904f0954abe42878f360a1c71948018ac6187a3fecd9f2486213a3f9c88902151fae2f984d28fbf13b40b685528f97009400f801a8f5f21cc91788568f533a8c00b905e8e5b02dca0f914e8c330e2c47483ce8a0f0e8c2f7814521e504e62ae84df0c3204e4283472187121a3c42b471f8252566a37dc5230f52147a376c44b0ffd1b2e947924928de49f440b469d8fbe065a332c5d502661ff2142c277050a0e0232fd3030eae22c44d287ca842f19341a482c30c9e190c10b465ba7ea4302328c07f1b0d16ce36c86a9018515de3ad85170f4d023602f8033011915d625888eb000515c61c58c2289a7172430d44a583660046a378011260911761fb80cf095d114e26f85f30a750db61bd880906da002417f87a688531824214444980a64fa420486850a99006e00d952a884f006c9f644178036476a203c01b28650fc600d940486ff006ca8b43758036505a18fc01b063d0d0e00d9498864b006ca50431780364eea16bc01b24e10a3e00d933a8493006c6fa4221803645320fec01b03f9085e00d93768427006c90f420b8036227a103c01b219d03c600d8d848187006c32f402f803600ba037cd830c9a120a035c51325a500060008809101618c44224037809a100a000c207263200dc0358317040e030c358806f001217042dc85b30b7a101c0008da50d26082c168801b0b7a170400485b90b66369407881db101e2034404880b0a9e39d473c87ff0d0a429c32f87a71e86084c2798deb0aee1cd4832420b806e00042de85c1001216e42d98da501e201bc061840700d60c5c358836d06f6153c73a8e112ade1ffa078c0090a5e3d1a000c01b00de030c103840700d60c5c0ed8009101e20341b685b910160dec2de866901e21a14989865f05fe1a3435e854f12ea4adc0008e171c2207ac10b80411c0a1f0c78c40018036030c334806f040e101c18b880d101e076c03580f10d0a197c34686bd12ee36344b9906312ea4adc404800906f60db498982ff0f4e13cc2de85b90a9e1d8c01b880b04160884481852f000239e473b84170ae2022c10985cd2ada37ac4de923b0a1908867b082d31e19082e1248f6e81e3006c061866900de081c203803700d60c5c0ed82030d620024407880d06da16e4405837b0b7a0c0410586810cbe1a3435e854f0ffe25cc73a8e7f1c26418c2fe821701e2458c717852f076a0c92105c00906f60db403783010186101c18b86b104163da41108fc4841700241bd836d00de0c040618669040e101c01b806b062e082c07882d70d2644dc02b897512e625e495b9063066a07a48b1828f1dba3c8408d93d6851f0b541f88f2d1daa020404d420b80120dec1b6806f0602030c20383170d620a3a01bc06b062e081c061806f0012) (q (ReplayFast.packedGroup 6 0x196432980fb13ba25dc3d0834f1222424440a84870dca034c56844a587160f3c47d924902ae186441586e50ec62b440ce80d3155a277450688d514410fbe15c81cb147e0e7c0e641cf87de073c0e643ef857206241cf83ef039e0f9442241cf85720f940e782ad038a06241cf884107df202c1e092a0855b27a451d41cf857227741a482ad073220ec1f281cf038606743b98ad111421c841c583ef09491c8657d8abd0e422e4a4cec189073e4a821f7c3ef134e0f3c47c92412476267471389ab153527a60e18156936b1dbc41541db83b626d415c49e18b9a0f4a4dac3e5078a0f0c5098b4917b22e5c56083198c0603b4a8241db904a076c4f98ac71666459c57283c31369076e15c83e52a320e9c1e788f92476490440286590c96076c0ec83c3077a1c444f08add157a2cb40c386051c5606c49a58319063a23bc8a9825f22e527861e183a706ce27844f684a5140e1bd456649e187ca54641e788f924764904457c8af149500ae4f0802b11aa1bd456444f58732449a1adc341071649bc82c835b09e912960ef81d905fe0c044f8876313d206240a389ff0ba61294a9783a721aa284a252c38b079e23ec92481df03b2174c4a2934f105627bc5058763069a12941804ad183ba07641cf8288959b27bc9378a0b13ba1dac5024ac589ca15f42a94abb8786278a55bc31f0a9b17a41059052880f17ac2a641fb83f6101a554c0f901ee00bc1a194ec954f56843164aa5a8a626da550c4cf1ccd2a5e1d1954a8a13127c24b85090b89111e01c84469517005c009817e950b0e54a89881892570eb4a08892b2b150c961a4832486db20341b644538aba114a142c009050911762f6845c9507062ca2f43e388760f8a4cbc5e7132d10a62be84288fbf18443ef47cb802e1f2a324c5dd0c911c6e1a4871a94fb17acabc41ed8cea07b2537c705276529b60c4907e94c34f9c7444325877a0c9252ec3ab1e390b161bc82c494b30e34a7848e3870a238a52ac33f268507f61a481fc94670b2c3b04a2d8a4a226c38e493189d2148214ec3ab0b36167c265829d12620d549cd4495892a186a4f1c80929cd0f961f289e2942f0f141c0402b8032008401581df03b2009c40a94f90ec617342eb830116c6277451044a583b20e6c2528a1694530eb4a748e428e931d247ee49d786760af4a7e49638bea236a3b9c77313ae2b921f7c3ef01de03b454d43ef95da03ac55443e592c620241f783a107ca071c950477d8bee15ca1f2c963039a28b41e183bf074e28cc52a8a2907ca1df252ac963108d28a64b18b2314662f340b58b0d167a0e1419d83c911f248ec5144a5186720f42527c38511b528ce1f783a1147e28b2514cb830a1a2bd24b2c54d0fda211a1f7c96312ca0fbc5168963074e0f0c1e3909d14660f9451443ef945a258c52783c707de4272527c96312cb25940e64a33946617dc5278a5115062a2c8b38a8494a3173caae4a4f950e2b1c8928b3294672b8454b9125172d28c61c385c92aa928b64b181ca94034d4c1e849639476258c4b2883d145a0f0c1de83c514020f4447c923b14fa2874553934a945b258c0e1883912c625941d38a6914fa28a46ff8a1c93f70e1451849d985ee0d3a4ebc3b7154125be1ce939892c728ec41e8a170712258c4b78a6d17a125be41c8a170712258c1d783cf11f248eca6481c503b607740ef8a4b0c0252344fd882d07860ad43d981b7066e2c9a4b1c83914f922be9ea948d156d0fbe32c86530c96197441e8b3d17822f340b58b0d070a48cc5c143e592ca0e9c1f788af07ca29a2457cb412b5a2d221f7c3a30b3617241f788510dca22bc5a08573169122be4b283a30b920fbc1df878d149e25dc2e585a30b420e9c1f283d1164e2da458888fb06520af4a798ad887df2cdc5d183e5874617bc1d589630b3616842d185c90b960fbc1f2857313ae1b9492c88512ab60f3c1c28b0687df25941df83ab165e22bc5d68b7516321e341c282bd06520f3c1f78ae092c70eacad68a7c915f07643c7834d2aad1df61e18a288ee72b944f98b41154237fc5a4476b8b9a1862390c603074e0d9c0ef81d9109e03cc920890311f20ce41e78d9f06aa0e144578b1117aa2074180471f8ee61dac32042ad83be07641cc82fe839f0e641a4896e82af285c39082ad14ea073c0ab81db03be27644f8896303b21c7c5628a1b164d1c7e1c483a9208a1c7c3be49d993b22806537833f146527660ed81df13e2258e1b3832e82af29d41568157142e192c00c802b0cba258a0e7ca75055a055c50b864b003200ac32e896314ea1c840e78a169143076c0ef832e855b2774390896f0732285c1568a748e43285c39089d914e91c860ab8a170c960064015865d0e421e840a5924f140229d2390ca1702ae0ce41c4872114ea287453783ad254e543c3be88fb14a21d8c4504721942e0ce43904a0382ea53fa390ca750bb6278c32d8a2307321c8451f8a7c93b320ec4ee834913b127de3b18a5493b30ce42ed8a3314fa0ea4530872092c71e840a5924f140122869478a5c894b176c1c483cf0e3e20aa243cae7154a03ac4fb41cf873227c20abca03142e29d42438157147e29bc0e78341145a0e64156ca2314d24dec4f141cf94ea280c50b848702ae28fc2ed81cf12220e64511865b13c5073ea89842e82b74f3c1568f3682af00ac010817b0712) (ReplayFast.packedGroup 6 0x2b124fcc56d14a527d63cd832893e300042e249ef94d6279c53f883b14e1279e4e58a4c93634a7c6c386430026101201fc03f14d526ae0418d8283672afc0d98b9491c30eb40d9487394b6159c53847738806100400991688a5b0f5c1ee89450eea42120d9c0ed0365143e1d583ad153900fe287803f075a14b4526450f82d221ca12ec763152d00fe12e803f07ae0f6c2878773157d143e55589cb10722b0a12ec25d13c90eee8f891dd26de4712015c9b100560eec51e8a09099e2dac12e81c315210eee01584cf147a0f5c1ed83bb13f2143c50a8839141e1dce1c585d70ee5143e4fe86010a1d0eee4d8802b099e28f41dd8b5704ba070c54643bb936228f44e583bb11c220e40e18a9891c328f401584cf107227c21ddca3d139626c40c5802b099e23845b98b77101627bc544937b159620ec4d589f3160a279c6cf802d0775279e2ed818510060f741ed88f911f623cc94792490bf651bc2178b5f02521d8c92789e693e74a541a0951293df070c4d848e1947a26c412e89f302d30e2c2eb88e0805705a40158a1e93970ebc296402b82d200ac4e589f5107228f40e189ef153127d655f89f383862a524f7ca91075e14b454643f987f2486a4e5c9ef1072272a4f8c38904ba2ddc5b5923316ad272e51e8389139629fa4f7c02b14ed277611c823708e5272e4e58a6a935709745b84873935629da332c7710cc908d61ee83d90bfa1ec411a8872805700ac2c4858f0ab628f452989dd14e100ae0158a3d14d60e2c4e5d233149900ae4e5802a93db0b0ca44452d90ee24bc29648e187ae0f6c3b9c6f311c22352015c02b136200fe0e18a18805700fc01543bb963a225c574402b947a27940158169143e29c453f818b1016294c9a7876d298627242a28a2f144a49646cf802d077500fe3418a47007e29aa341c3f30ee61d8ca0095950dca1a0c726402b82d2287c0e18a190bb600ac3008a4c93d70cfca87402b947a061401549db8eda42124d8c169143d14b630083d907b61c94262403f87ae0f6c01f416993b620e40b4425d87ae0f6ca2085d904b906ce1ec83db0c0626c40d9416994fe05a44f243bb9456225c51a416993b620f41dd83db149a03b42608b4317a607d49ea852d15f249043d988f9165205a41de87af1625130639284c08a1f0f641ed89fd13ea2824a4687250a1d27a63b1877293b729dc51e83ad07164fdc51e83ad13b627924f3c38b29f2279c3b68b5b0de62e924f3cbd311aa2dc201fc6f3007d27761eb83dd0eda174c842934e93b74f5452645ab91f254ea015c80307ba0f6c01585aa939720ec53f49ab907229fa4d3c6110c7101de107834b077a01dc15a499d81de0eac2fa829d11b60f4c1aa8fc912b525de0fe81c092830ee465c46e1a79e084c37040a5a796051c161839b068e511c17f8009273202944a0828f218d25061618347288e23d401749118f1a2a5c9be8a2c915f125c4a092d28f6b0ee42cf87b491530f6c1ee88c691434c940ca47738bca50942178129138e500c7a747018e02030a390c75113963f3232fc33f067a334232ecce10676342a32cc2b30146508222ac3af07164d5c2e683cd0fb61f8422a955887730ee439a853e8ca7172ca9f464b870e5552315c5330a5e445a2d9c36f2545153648089250bee173430e40218de60082252d117223e14bc88d448799a631a40998d1487df0b641f744178eae1f4c8a143efa17607aa1f2c67f0db6030a00cc019156d0dd600c854c868700645544325803216ca18fc0191151085e00c82168127006404943178032105a16bc01906e90ab600c831e851f00641a1422180320c92109c019062d082e00c82d683fb006414741df803207f20eec0190425076e00c820a81e3006407840c38032030a017c019005d07663ea865e838f01b49a841a5870a555207dc3b9221500ae92c953a804f1bd42e690828043175c30c401980320f9453a4019803200ac07d8b41056e2b1c52495a8803300ac30a81cb005618541f28845034a03ec1e1802b0c2a0f9400c81dd0042009c405837f133a071c5498848839f1bd484141c78b9a25dc1e888fb1202492449283d3159e15e45c441a5aa3600ae01581cd0056071c0ef865307ca2114405864b0cba03ec1e28221140a05ac5868bc7167a0e2c4248659178206944ce819f15ae28445498b23067621741d486d711fe4dc45ce92a90ec6414c5d88a291562055e9e8874e80570f9453a83e5039e21044ee8a3b02ae27a44d3802b094a174c0ec8bad0f2a29ca0ecc3e5094a166c1c583cf11f248ec92089e903b2276c0d941d9915e27aa015ca3b07160f944f481cf134e0f3c47d9249108227740ab839b0c5618cc32c864b0032077401081df03b2009c388834d03b60bfc015837f033a170425941cf81f60adc1f28a7507ca073c40581df0ca603ec1e2864b0cba0624110838310760774013802100320dfc0e18a2314d20f9451d8a1d0dea134447d9249122220520e7c157150e2b1c5a089f326f62d1207dc3e501f621141f280fb039e0ae424382ad0ee503ee1f781cf05720f942438ae507de0f9415683e50572073c1f7848713e61964329864b0cba03ec5a086590ca61d145998633221d121e53a815713d229e41c583cf11f64924252859b0bae174c390848727022abc4ff886715e1121e1c589e7090e5412390c65d0c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a4c71348818cee0eea247c0eb0212220444192411242123ca144a139a9a2fc46a98d051a9e28446618d350bea56a415b8ca89423282c69a4a0fa8460e6c1618349123605c43e582d7141b07f4a564a0b8e522672497d4ef125e1432013c395004d282623a80af29ad281e23a84ca940b0e44ad949fd858618d24fdc6030e5203cc4cc884e9197542437b80bd24f20d74465935e8d770e640f782c30d7524d61d79231126927e6384821282ff04840bf49f7875e0e1c918850c93df12a4973861693d30eac46d417f810205fa3f0c7252a910f3647c895b137a0f3453287e11501275e16183471d4d0c9e193922f2b49153630a909489df04fc4db44538a9a54ea1eec6b72441058623f893a801b114c0b0800d09de173c9e7871907ba29324d6c685080124de1c49268915301fc79b41378316202c0ba87af066e0ddc09b47c989d62a3a3d7d3cf09ca184c79b87af0aa517e61d593f88adf1f4c40b452d814e00ba006c00d09dd148e30881dd03810f6e128824f02c500ae94489d6801b2864015800d0bee201452985c9147a0ebc46d861d06ae148a006ca7f001a0f6c015852d14ed148e454895c801f0e8c29190fb001e1c72296c83713590f6606480cf005d0f5e33c8677152d00ae1ed802b07ae1f2453b41b3ab2a12ba015c3db14ee29c400683db0a5a05a4015855b145e0f6451e89fb143e0bd451a81b329fd0f665358a4d126e1c944e992ed07b114b6538856514b500ae0158a7714e215bc2b28a4314b605a451e85f9039629fc2f48a3d1012062430784e50b8a0f4447c890112fe249429683f908fe29344f38a468a5b3cdc06f852c87f317a40b981dd03b60fe24f3c5cb07a526b6529856b14e124f637a8a8487bb0f4c43583d887b728f4526838b0b9a200c1ee83db0bea0f4c4ad88f306be236a296c52d1499143e2f484e50a1d003600684ef147a187c4ad923b149a5234535452380ae4c4c4868a9684df1fbc54b416989ca17a4291879b1c66051c9e5889b0a4d003e9f48a96801b00ac531800f14e209bc2e48a5304de172c523800d09ca286413785c7001e05a453b88090312141c53f860f0b8a11fc0b0893b8c1e13941e381dd279e0704a7f87af8ab215fc089426f84de28f2291c5ef09ca1e6c0a3850f8afe148a137c00d127629fcaa98339067e28d41e082350f5e4b8c50f850f04dd24eeaa985f9868228ba006c00d14b508d61e38e9e836705d450f4169902200ac424400f9432003401587c914fe05a45a38b3f0b9a200c1ee83db001e17e4551400f8b9a4f3c38c800f166905a601581691792283c30f895b12fe06cc55f93cf0e320f645ca41b3835206ca0b4c169046a13be0158a62846b13bc50f93cf0e3217344fe800f8bea003a0b4c169046a24ec2e6838b10060f741ed861f12ce49641e7835f22be17d45bf493b82c24f3c49d95810e32367c30f895b12fe0f64577493ba79e1c641c5861f12b6259c4bf925907b20f3c1d48b1f11c305d40ad423580562d945d9816b161e08d4559802b11c22e1211ac60f0bda202c0c4802b279e08d45cf84e512f216042a792270b8a23de0b986a9055a11fc1ba416982d200ac5e1816909de187c4ad897f15724f3c38c8b8b07b30f641ed85f5098917e60c385f922bd2266276816d027a40ba3e4c83714fd18fe40484e50f1a21442c094b489df17e4277463d87165692296c3d907b6131e2fa84c683670eb40d944ef830e0f6c1ee88030b9a231c4ae8a64846b174c296400d8056298c50c800d0b9a29dc11a8a71106e114e53f83d7947a279c53542358056298c00685c914a6058411a8a2f147a00ac53183412aa508d60158a63014a28f451a833f2aa5058601581ca801b00ac53183d907ba003481a92dd12be5482006c02b14c617cc295800d14ee058453f883714e21edc51a883714e228f40158a6313ee24f419c834114a628bc16190fe82c300ac53185f307ba0f6c4028a3d075e236c1ab915e801f0f641ed88f7098900360068a350056298c2f983dd07b2114c29d831513f228f2006c235100600ac53185f307ba0f6c18583d7140e200c0158a630c7e003c00683dd0c7a0f6c0d481611132186c8af8a3d135a25741ab89f90f9249243ea881688a700ac4f48a6287af00ac4f78a62846b200c0158a630be60f5c1ee83d9046a1f0c5388a3509de294c2968a2f07360d24502815508a624ec00285050a0604a43b1891a940b0b0c0158a6306620efc5028a1e89df00ac531823514e217cc2778a2f072254d451e4a0587ba0f6c5024a07943e28160c3915e93ef0f741ed861b13ee256c1ac835711e527e62e6838b13ef0f741ed849506be0d848af49ef87b20f742f992f493d34b744af861a88930e8c2f784490e3a015c89884090d022a5a4f2c04d121924f62e483a30bde13cc01583d707ba0f6c41b84d30b26256c4ae80050a0a140c0948763034e2a5c9f48f7d1ef223ca11ac93d06be08d249ec80507ba0f641ed85fd0f6224f2015c02b1479272e18e892890e711f406143bba8ee1b4201fd249251e51bc4fb842e805700ac5218a6b13de27941dd89f90f9e21cc27285dd0386286401f8a470ab618340c58a4d0056272c53f80010b8a11fc319883914ee27a41ff81dd29fd27a64f4851e877718c453589ef0f9e0f5c1ec86b70c660eea4f2ca1f149a23844f249ff8c12) (q (ReplayFast.packedGroup 6 0x38743f08e228433194c1e98d2283cf06dc0de85ef101218440c48219152e1c0c4a080150026033424180ff0e3a171412684eb03cd250654b87090e0617bc4048611031220843a394d9150201fc03e85590aaa13ac3fb88b98d5e030a10cc1b7037a06243bf8219002a004c06680ff0e3a09340f3c9e3054e03040f383329043184407b8a7303f9086653c87ef0fbe07f20dfc615039629dc0df85ef101218440c484d71422380c10c816d02e606e45408015019a22dc38e82b714b622e4362c4490bde20241cf81890efe1e2c40f942f0186120c41086c50b8a151c187854b08de55c210cc61103820f0c4a041bf9422380c22485ef101218440c4861509ae06fc0b6817303722a0400a80cd116e1c7415b821911732a5c38182750906278c2e284eb018108662f78809073e06243bf878b103e50bc06184830d8a17142a3854b08e6060c10c41bf8c2a135c30881c106de0dc41e18747150e06fa45bc0cd0a83012438e421983e655220dfc5ef1012062454b870314ea2a5c38187090e8e11242f7880910221f3c2fb818904b61d8406186c504322a0400a8031019a07c4241871d0b8a04a402484dd037e15043ff81e7867228020dfc3af0bee1554236855b1dc222e4448800312ba07cc1c281e7000a423c45b8623133e472c28281be8433109410c86ae950f0e7c3f7877f0f1620742aa90f10fbe1b8c061842515020334542c1f105112a060a8802f018e1c72128c251051128460db82b729b2284453c8a969423284453fc8e30b6b16d40a84a79873e1fbc40e85550fbe01fc07f90f5018e413c38e476189d61d8253bc615108d29d60128a7389da058a17ace5705ea38924ccce510c2a26647234a7194e2386c4ef8e3c94e30ebca5c82f51c0d1cee063873a94d7359c2b58d4a94af172452b4a699a7615ac6994a658592278a531ccc90f6a34ea52dce490772377a4a0c9411a01295e2e58e8c9333136c45d4983884211aa45dc56928cd21ae2fa8a1510d6185a320c8bb0c81238e00f801302a10b861708d4e90fb180c47142e19a0a0b844cc8c71071221f46aa48dd899e13061f9858908d50b866828bf105c213bc4c1899911ba355452d84cf14ae003427785e117e2034c38682b70966365469a84750981296e6828bf1001a13bc4c1899905c235545298a5794ae497469a4a579b523bdc6c84a5387460ca4069870d0c66441251dc3f322910b866a78d0517e20b844cc8d55075e28ea170cbf109de26645298e831d1e49741704a5393322fc427781c31aaa34d43b28c8c945b18cc8584999801a20e4277476581da180c3b2872513312846141871c9307070c277473b819a00ba378c6b30e76260cae441e58de2079413548e3870e4e7a277c4ef1a9923361d785cf245513be6a78a2d1a0a13bc6aa8ca9070e21f69198d3489df07340e58d05145a28446a7800d106e0e8c5f888091aa232a41c384931a4e34d452b88f911fe240495489250c3e0f4c2ad88072a3e28ac2d085a30a0e0fcc4668cdb14a60f1c0c48cf107520af447188ef02aa090479b838103fa21f42774a57906e35441e895a5068233c466d942302e1294e52581fd149b13a42774a4b9e6e2926a56828e919b1a2c3cd852489270e1c2e580bb0dee292c9b285a50926249c92c88cd1491292e1c3895d12ce4bac92c8a4984da291e1ae941082e30e8c4049399068e4f1c161825302e2006a136c0bb0dee09b2521c729225528b615b8a2c947f1c2438180c2945f0d1c0f782c3145e4e6251ec385126928ee63893f91a4d28d60c5834703de0b0c8938a2f89fe23d49de824f027a00ba516ca111a9928ae3eb86f89423353c5f88d051422330a50ac5f501de261e3948606929f1bdc3a7494b8d6e1c8242cc647129d1c7e37294348df34f443a84695867e26fa2d5c92507a509e642c894a8497216412542718b9a18749738956826309c413c838080c703b450a400d9aa62fc45098d05001a35540318c8d0b5649043b28d3480c70ebc0988ca9282223ec947806282631be412d81c318e2176c1d78a572a76186441588f90cd648ec38f8d34801b2fc41c5800d026232341d683cf11f249049ea8d348263353c0988ca926f6261a098c18b1016070c6388131075233c441d88971aa227cc66d4131838631c42ed838b079e186441588fb0dca1d8c947930528de02bc094883b1aa226d49f78cda801b2fc46618a2d1b3e23ec947800d1952018e9bf8986801b070c6388d351a9e03bc6cf88fb249210bc3b192ef0dca4a3ca378129260a02c405788ff2552221447c88cf0756295ca218729052e1d44085869500c64fbc66d813100191be65158c8d075a00846a746eb8c0a0eb401085d70716186441583cf0df21bac47c924124761d944a68fcd0d2e1d5c39c4a2d991a1ff469a4a2b838631c47718d4e930f070c638497183120e6c9e582c3070202bc1208970923b133c2c494008e63174ca7c471f8c0221dc417894d0e561cc49c787570e3d1ce639c8987123928a640692de91bb0ebc1d68dae8dfb1bf438fc8dd12390b9617295a2801b003438f4011801a0042021c00d00852136006884c82630034098484b801a212a48ec00d1239252e006894a8c8300343204a25801a495a42cc00d10b1288e127828e94431bcc0a9874f06aa0d449284a1f88ea12ca50ed225260928661ca93cc942b) (ReplayFast.packedGroup 6 0x4d2425941b98c2a211c30a81cb00b206fc30881b9033a02bc1cf86230ab609ec357c0df221109ee0e0836f04f61fd2311c059037206fc30a81cb1132031c066802f03e60e7c02c81b9037e067430a81cb0c2207041b781ef060e1fc417f44db8ff61552204c7f30c3d0bae204857b0cf61a049f541f380fe15520dfc615108e18540e58059037e06e40f9884484fb002417541f3a8da226430885ef08921c743c7955b028628fc0de84db0b0e1fec3fb93630c461d1c0f9842500fa1aba0f9c74701be156c30f8961110a1c742f7880903120b5c9da80ab04fa206c0859109000615a401981f3227e46ac55392088c4707041b7873689b717bcaad946d147e1c740a1878f101222640c4855521e2109435282d7040e1ffc4458e4e8373185442389650372161c2a4861503961af40db8173037e112438e93b50fee136c2b482b70e8e07cc8589015020e40f22b4d08f0c4625b48db41b98c2a01640e586bd113205cc0dc81b70ad22112361c17303ba081c72745698ad2211a35ec0c7140115a62f7955b28da28fc3c7880903121c740a182d7040e393c17893a50d4a1ffa0dfc61500b251e40b48842814317342e58d2e80b3185405082f5108618540e585690142034c9ff81bf00b221120dfc0a10c2a06fc422465799f60cec67245698142185441042a78b5e13b432b426fa5a6012423741e78d861b2406141bd878625da07fc4eb0aa502864b280a114ed037630f88890219028630a81cb01ba17bc4048611031209bc3818a7501ba09bc1cf85ef03ce02840a88de2814303743fb87ef04de1c0c372861509ae0e7c2f787fb0f9e079c22480ff14ae072c2b4855b10122044308818904b6005401880cd116e120c0d385c5103604a402a84dd09d6000c51f868d014206f42da824d02c60a9c19940a18d7a47fc8089201234e1d5c05046bd8c3e2574002808b0cd24adc4ba86b90d7a10543118505236e425c2618e9a83cf18540f380dc8ad317bc404839f031205d40b681730372151c0f38a81002a120c32a8275859e50ba0f3c581108d037630a81cb03ce211c1cf85ef034e031c06681dd0c22265c3ef8a810aaa01fc13a80dd038109d606380cd03ba1844212807f03820dbc1b890f1128228fc54b86e30f1643220f3c615108e09d40ce80ff0c2a072c308839f031253fc47184490fbe2a04362801500aa0f0c1268163051207042aa8a290e121c0c15380c30666107c19c899914ae0f440f389010bea249474d8e730ad2187a362c6150396184413a94ff0b6a07041b880ff0e8e11244718a5709ae2a0445b8a8725aa155486187ff06721b144ccc9991cc11b161e88901124a12361e98d3e84eb067430a81cb0c2205d40b6817303721234540801500aa058c1268275108d058e2f78809073e06244f18289059e1c0c275816284eb18540e5816d02e6123454088b709ae005422481b902ea17bc40480ff0c22062452d92d514c653dc16789e304ea2a5c3f686c5030637bc0f9899d1ce5298e2a5892780de1712246c615039606dc0dc817302da05d42f7880901fe18440c484e526c21714103847513c60b3c40f854f108e2a5c28f86e507ce4c2495987ff06723fac52d85cb091a249c490925912ba0f441e98e5a94b7394474b8df914163a1a07fc0ff0c2a0bd44b245b591c653642da49658c2a2112410c2f51042160442148218c2a072c069936127fe04fc28a94fe8eff489c537475d87fa564a28ac173036e07741dcc2071d510bd69ff80d30396049c0df8059108d0bce30882f280b31c34308805905e71f7c2a992d3286906fe9ff81cb024e238c194870d01a617b41cf818902ea05b40dc811d15024b4ca1788b7108e42644b280590efe1e2c237841f0185049e194880927fe17b4308818909ca4d8428a85c508fe11f40ee81db01e210944d340ff81fe172c2e68d2f0c2a072c093816d02ea06240df936102e6081c0dc839f036e07740638e4f0b820e0440f861101fe172c2f484e5108e2a5c2c086e50a9e147c98487ff06720adc1798ddf0f6a3922179c5f7075e0f4447c923b105e0bcc6f887271d090bce3da8da71bed049e07f85cb0b9a34bc0df84e50c2a072c3088a790c2a072c30882f3038206fc07f85cb07860e9ca7f855b0c3e259c92c8cff14c652e466a40ff8c2a211430a81cb01fe05b40ba8189037e4d840b9820703720e7c0db81dd018e393c2e08381103e184423a85e909ca211c54b85810dca153c28f83e726121ffc19c82b72a7e25744b3892124b20f442468a5a81ff06fc27286150396184453c81bf0c2a072c30880ff03820f0c1d38e030bee049c30e895b24760bd41dc94ff1bca375c2ad91b4824f13942a985f70ab6186c4ad89672476496453883b9199252e465a40ff8c2a072c0df84e50c220bcc09385590bd213941cf818900fe03fc05585c50012000487a857f2125049e9b085e909ca18440c480f901ee07f40ed812706f62084322875d14f316042a9475d831217a4272837b0b8a076c3ae85590a1e01ba179c615039606fc2f484e50c22062440485c50156120c38182f3152d06fe0df8a738b92172c6924a1182e605b41038218940303340ee499f8b7a56f4000494189d653342a9421982da0e7c0ee8151018e069c2d88e4e837f06fc10c896724b22574924894119a2340c4a28d0c92830ebca9d83cf070a))) (q (ReplayFast.packedGroup 6 0x191c32282cf20ad058e0018ff5233a1a248cb411d80b2185408e8163061f25e42c0860f09ca153c0418189101617a42e29361073e20dc187841f07d604fc0ed82070e7611fc24082ad2126147c9d186ec87d70e7c42181a6861f183c272854f0106062440585e90b8a18a4452813f29664f3c0bc42f38c1e069c2d78947022615620b1c11d00b220dc0b142a7a082406408390b4830710ac11f41638c2a072c0b180590c1e0e7c9e787df054e0b9435e817502e62294a7b854f274a16bc0db86c3034e06dc30a84d9279e0f1c405839f031221d40a18055059e50bc1c0824d28b21d14a3b823f0672015c2578e8b1cc655c40c18dd907a2240449283d31ce239b436b8e0c85cb044c2aa42a780b204740b187df279e0f1c307880b073e062430a81b90d7a05d40f981e7054e4ffc0d385b1036e1b0c179857b07f6112c17287ff061e1e9c40f905503250c3ea368325289d0b96354839f03120b9415b8275832609d43a242e58d5251b419282e485e70bcc22b92d485e7026423942a780b204749e7860f02c60f1c30a81b903ce1aa40f981730fbe202c1cf8189054e0bac89892d300ae4c243ff82e72b450bae3ef83c710161b3c2398049040e0544178838105de1ffa153c61500b204740b181b903e61af421887df279e1f3c29584850a2a0fdc0db804900aa12c4239931d0ff21fb47318003054e405c8598107207d0a9e1539197239a45dc3a18ffa854f19cc27c83ea83cf05d435e87df073e06242a793a50b5e069c0db86c30286079a0f9c1750d7a1f7c9e783c70c1e0e7c0c484d70bda4ffc28a942303ce152c354877f0811079ea7b826f059e079a0dcc7df279e0f1c307839f1116154c2aa8f370d52108439d81a70372135c0f992d500ae06f417541f38e760e7c02482a7040e06f40f7905083730e7c44581a70aa613ac2aa81b90f160bca0b1c6150396185408e858700b213643fd81f30fee4f3c187816308021406321864508130adc3a241638ab6185408e858700b213649e787190ff61fbc0f9817302da05d43fb83c70a861f3c1cf81890322096c0db8163011252449da803100960adc182800303a20374204809f03260b3ca1787450d1a1224334808b116222d495b85a912ea031435c841509161ba48e591cd0eae2892244d20123fe43848e385010ce21d5c1f74163a79e0c3c0b68175078e183c405848902c60aa4a2c44898d7a05b41cf81a70b621b0c0f8c1f100b5058e1cf8189034217149138483002a093c0b18150861f05b435e93ff0a2a21d402b80550962086698e823e83e704742c380590c2a07cc0e58113a79e044c79b41f3823a01640f98615039602bc2ad86af1e6d07ce307855909da16bc2c3839f0c2a069c0e583c7279e1fdc79b87fb00fa4ed40f9815b0b6907ce1cf818912ca050c244820702c709f411f407da7ca238c03e93be824f404480a874b2025047630a81cb00b21f840b1812702d24d8430a84d70432156c501865d069e0474063893a823b280c1e381890c1e17bc27293610e3a40cc0f985232116093c083854f13c63fd408e9491089a147a10cc0590fc2058c093861509ae0f1c9b08a0102d24d840f98e030cba0d3c81991a5211615fc08394911fe907ce0db87ae82c718540e582b702c6156c02c83c70fc20c3c131860f03e63cdc70186bd14220d3ca2c871d116e015411f947729a107cea5781b729b207cc540416380b20f1c3f0830f04c617bc307880b0312295c53a8a35049a296c79b8e0304321af400a871d00aa058a131c70304c62a5a52dc1b702b528d630f896724b201643f0830f14ae28d41e883390cba5144701817506660b24a57807d1501295e15b83292326098ca68430f8c2a072c02c87e113f20c3ca868a6914ae4f444ce4a57999215ac66049f99132183c4fc80cd0d7a06f24fcc39f03120f1c12693f310162a0c38e882113f24f3a187c059061e03341e38a01818e148c06f80af22110c3e52b805912da18543f082f509ae22641e3839f03121c740a193cf0e320c3c0b9820713c62084372958107a2105467a833f1abd0c3e9e78719089225b479b8a63082a280452d86e5061e33aa531c96d19ea296e79b896d28b228048c091f9063a44e252bc61500b21f8417a8a349403112430a8a010b3128d66818cff19723424685886b1a0128060c4839f0bde0f1c38e93cf0c1e202c06f8999103617142758a0108da0f5c7c686a31042109a500c0890811266636f94da85eb22641e385ef0c1e034c38694230a2a3cdc0dc82f48cbb266432e8ce6933319744cc49ed82ee05bc017499999ee0d0466749778bea34ea4b6c39f14691f8630a884885eb15642aa921d0b76501a02cc05917f6016417a896d0fc2172c5f547e197da1f845fa496d80b22f9a45dcc59189a22ec6254965869227b24a0cc3f18862514616488b8b5e494a444cc5b0eea30c2421c6bd03951c263848bee8cbb197c32e482186ee4dca3fac2c3066d0bd630a8965108e188c17a478b8e161c1406143b9877200ba384c56b17ed079ea1781e68dc717342e48c588d9311fc0ed46c5836e072a0dcd3ff027a508c1cf8189037109ee3868329209e0a220dcc07f04f6081c9f940598c2a211c02c81b912ca188e3c7832884f7508c9ff80d30bda0e7c0c4807f05ae081c23f827d05121c2c38280c3083e000426c81bf895e) (q (ReplayFast.packedGroup 6 0x370c0dc94a51939088e6808be7044634324a0cd01194a34e44658c6c918b55441e948bb89ba23ca45bc175130922d61c595b28fef0e1ca84835d0fed222668584d1195d21b6656927918e5212e0ed871c85b70b6c38e4797909621b23c2ca97108e1e143cb82130a2921e61a4927690eb0ea4a08484f8e52009a421c0c1005d208667b82bd19c1206e4fd8d3e8fef49e405e941e822f045c2bc47ef995e15ac65345778aee1ffa3f5c95719491ebe37986f719611dfe37986f71b7d1dae6be8d6f0e6a362a215c2070855021e04b80868cbf197c67342f9873e28ba09cc18d29e901b62f98138808701b402141138a92044a172c17505c909f617c827c8b7316e44cf475d873220823a1c55d0fd51cb62fa95a88e070fcc550438f870a0e3a173c3ad05cd1bb600782e08db311344624217877a085a2bbc6850aed04e62e48138863f1b6418f40438d3e010a374c3930e591b8e1d48cf4892b17341c584948daf1bcca7c46c5a79631fa361c6f30ed50c1e18386e526e91ae61d594108d5f1844a598e030e32037c0dc468d989e30843938c548d130e1c5ef467199920cfc65b4639a8da1e4c06146298902557a312c00f0571181e0b988a484030b5c38e405184020154028871c8a83011c2a045b58ff6154a159c60f056652ca2d4c57f262d16660ba87ae8af71a942a74569984e03cc6284547984e213c62843eb87d637ec0768d96883b1a8420e45439c0605d4159c2b3066514863928cbe881f202c20745158c1e52ca263c4e509f2131c04d44f9809a012429044c780ea01e431c44bf89d628ca10acc7d01da32fa043c421042a021a230c0eb08c112be012801729b2148a245c4fd1fb11226985854e88db1e2c181446181da37f222dc18d20e1115e07580ef1911086e10d8177066510ae017873b1c9d0fee6638ccd18fa32fc3b28cbc87d703bc0758daa871f0e441c78d768773111421f8ffa861f340492e8c8286070e6493f42f58606392c77a42f38b5e4e1a177c141136d0bb63ce875c85d713942a78083262d0b9e1d783a91b3909d61d48cb684df1a942aa42638bd60c5a10cc76d105507c606f81f1134d079e30781e683e723ec25c41e7a966079c2aa41f18816131a0f3c719081613320d1c4e50b0248d20b1c0d1096104de1268aba823b30bc4448c56818f0e2c1c48c0681830634a45400f801e546a05fc3b90117032c017407da64e2fba02cc80b049a285a007c615039601641e38615001e0c3c0c4880b0c1e13942f485c526c204741cf893b0f5e4f3c00e8025049e031c23f83eb02ea0e049e5865d069e030440f81f30c9e01f42bf93a50a3e4c1c1a7861509ae2fac2e58efb188230c46288c3707520e144b1407d8c2a135c6c1840508c246bc31291ad234e1f44624400f8c2a072c30a8059001e3cdc03e8219011602fc42484490346067406685990862135c08e83c70c1e202c1cf818904b64f3c25f8a6d0cb2206ca7a84eb0e7606f49f2846d0d463e341eb8745152e04dc131942f05da08e40b18143a7f62f9a05fc07d0c2a01640078f370432022c2cc811d0e12079c224871d017e4f3c02c89f90e3a17bc30a84d7078e0474307880b073e06244cc85c5103613b40a193e508da1a8c7c688212b45050e38c871d02860e7c0c48207070207c44104219a7fe212417a82b70b69022e02c8615001e01f404541e78c2a01f442440bf94b616d2045cf370c1e0e7c17285550aa61f7c424841f084213ac39d8a3f0e3a2a5c827815b21e901f60078059023a185404580bf0b0e1fdc3fd84d90226187c4ad897f00fa034c06686bf292215a45f4407d8c1e044c2ac85bb0b5e185426c93cf0e323cdc06f880b073e062417981bf104601f49da8569188e31140dcc5f50c0d02fe0dc82e48117003c08e80590c2a156c0dc9538801f18540e5811d01161c2402c860f10160e7c0c48615078e05b435e817303ce003c2a193cf0e3221242f78547244e02fc0a1820704fa0a240f8c6e5082a2fd205fc151002a120c15b832923261d12007c1e702e605d435e8059023a022c38486150a56003c05f81750d7a05b41e3860f10160e7c0c493cf274a153c2d784eb0d8a1b0c0a1804900ae07cc137846b04263e3422d40bf8c1e06242a5841f279e21242f792270811003e0d481910c2a096c26c887520721b148078849006642ac02f800f013e471405f887920c64ccc07a828b28b2460414991f5114a477421b90be83cf1af404586150e3a2122045c61503960164405839f03120f1c0b686bd02e64f3c0f385870fee1fec045887503e2050c103838104fa086441041f190ea05d40b68151056e0154a2c823e811701640f387fb0fde1fdc2c3855b02ea1af40b6811d0c2a0fac2d8897b0d86506401893ff0c2a13649e78719078e20dc3e7880b073e062412d81f308020adc13a868d03e2012c00184890cd2022c95b89750d7210545f586f317f107ce32183fa83cf01649e7816d078e20dc307880b031210ac22b81e703e61aa4969844b2b460bbc17387fe83e7016441b842b08ae18540f98173073e06241754457823a1b8c02c93cf02e61af40b6860f1016062430a953909b221d4452900f0c3e40e48ee86c503424e944ae86c3037e49240a18057128222ec8e294f9086e122c622442b823a2f9c02c883717f24f3c9ff871907162fac0a98bf487f7) (ReplayFast.packedGroup 6 0x1c9c7ee8749126a50dc4e789d306720d0419f835502aa00144698be317ca0a5407d81ef050e0b0c10180df06022fbc17f832d0ec620742e88129027a0dc4941828905c21cec043894b17d117e6666881b129d0ece1d988670bf248cc49788b28bf32fb42fc8c6c91670e245ed48ab8c66469a187c30f17cd219e6878c790bf22fea409c405002a004c03747f7a38e47c422090108f0b09341de8a648d6713fc2908ccc8d57550423d88b28ce3340c0998cd08b9f11cc352846a8aa333b4680833f1a750ece65c8ccd075e0eca27fc7290e4e34fa27bc67119710ece65c8be127f2318213bc83902a502f613b84fe817302f405d80b918bd02f65ed80bd17bd06b645189231dde34020a9c5511016054c6978d611a1a356c0d6883b1aca2fe41d98c9509ee32c43d787f70b9d13de27b8ccb0bf2173e0e18c7689ef062c0e1889718ee338ca20834127e90ece5fc8d2f075a0ecc65880bb289234f21d9cbf91a5e358441d8d65101634f41d693f918ee06244fd860301da332c48188970682338a0d6cd0d035a3582111c6b30d6e106a0d6ccf9075234bc5fc93f918ee265c5fc8d2f19f206b465880bb293a34f20d6c2b71a5e332c4fd8d3c82a7154411181ad1a5234dc5f986ab137a49046ab838b2876054c9e88c8e835b088c0d685508023044400841ad87160ecc6958beb0f0a20ec69684f7197a367c1d588f911f6490492484a91a4a06b46438813107634b40e18c6b0b9e219a0d6c0eb275e06b4693815513fd13de1d98785107634b41e08d2b17d6202c27b8ca326f631ac4ab83ad09a2562ca7d88fb0ba6335497589711a4913de41d8d2d101613dc643818b0386225c635886793e6335227bc38b075a13da3c2c3b31a562fac3c28c8710262fac3c28c87071633ac1d483cf11f64924947883b1a5a070c63585db032e0664977842f13e604a405786e50ec64fbc66a481399464dec0e18c6a8f0b0e2c67583a909ef1e141e7448f83120e7c02c43b390160ecc5fa8989195a123c67a83c11076357c27b8c911156062c0e1889718e6337c9c9944089ef262465685d707160eb43bb8cdf058613dc9398cc70bf2219c415821918e617fc3b18d45028e493c6a744f7831213da247c48f10263242455ccc70bf2224e0e18c7290270ea40e184f7a7f231ca247c48f1076357a247c3a90bae0e2c19f95a52a1e2a7c47c8d450ec61dbc9208cdf1c86353c9278893028e31ca1d9c38b11aa271c4e4922924b2367c1d9848f056e31f45f0944103863182247c38b11aa271c914848f17ba2f7c93c81c317b5123e1c588d5138e48a4a20898918be070c63d43b38de6175c1d68618844715446838cff1a12251c6848cff0de6175c5f38223193e0ecc0e1883b1906342c15b8cb901d6123c51080af0e32145400693af11564924a62881319a21db49e58d028447088c67f43b383221f946848be719ce0ecc27b9241292e340227bc1870de6175c401891f137a53144098cd11a02180c23b93d51dde235c45580af118e4f2c27b8d028aa325542a88d5d1a1e34c46b18d6900420eb44a7c1c3192d15464aa8551129e356c4ba8997838632524bacbf912c7497469e494f8aa225540c8894f1a0e1f945f3925d1a01253e4a7855092af070c64346eb83862f722a8c9551a56355c5fa8551038632422a8cd611a12299c2a886ea92ab25546988c791ac635a47718bfa92ab25544ab8d2f1a1a31dc1d793f917f1255e4a7894719fd253e1c5894f079925566958d0918e60ebc9fc8bf4929f1bcc2eb83af0c31251e5f38ee318cd1aae6ab8d5b0046341a209c76327dd0fbe33983ee8823104420982788b9f0b0c0f783990b9d0a969e782a50d560b0c0c583c11016568a414c39d0f3620a248dce330f361b741808285131d21e61a489fc8adf0b5c0d3427d8732062c1df83490586246c72583010ade09f243ac28f037920a61a3891a8dc70e649cc40cd802a004c06682008c4b0b0c1a390fe83f307e410945cfa4924a3ca2e432385860efc0c589e3049e0e64191456f9446459229ac2c3068e511c147926686c716344d242db86c60b6a191c3490f1e392c14792e283e3201423b8725105221dc262853506be231a0dcc1b919fe189430a856f0dc6167c2e785c9014231ac692883702d234b46958cd50682554c1e8855b11f223fc4bf88df25520c8c6758875190e28ac691895502aa07c243ac1b919fe15bc5f586e30142173c63585c91a4a20dc696816919aa0d041e8878591f24904a1d8d22864720dc28a83230f091b8e0dc8cff001e328c1c3856f0c4a56ac6438d230bea236c1d488e119d515be0dc8cff1a62003c22acca3070e34ac1e6d2331a4508861c583af0bee4d5c22a83cd11f648ec924856f2ab1086e0ed8996842f1734ac541ff877a06241cd8349042e0b0ca36887904364d64061816f0442520c0ff802f0602094c13e41f183e23cda357cca317d6445463541b9a68a06e44a3894f12ae17d49b2895b12ce25fc92c86af10ea124c371941090eb21d45f2495797da124c69c494f8372172c68085f526ca25744908d0917ce1bdc9db49478372172c4a3864b17f6124c6b14947837234042fa936512c24aa46878d090e4a253a0dcc00f268a172c6568ca507a6256c4ae8967247625fc9249259037232cc3578c9d193e1b5c1e88cb1067e20dc65741b98e4a)))) (q (q (ReplayFast.packedGroup 6 0x192c65b85c90c4a33020b0c161193107b603182431992546c665838b0b9a32fc2fa88db13de0ea466080a5196d05864668ccc80c7018c5f1806319ae282c66f413d8c2220240c5850702c2426a031c13d00c6090c0f6800f05c217cc30a951b019a2fac5f685cb08ee279c4f4895b06b20d5c122832317dd07b61d5951b040e09ec17085f303da17245f78e3327961b940578a5d17bd09ee0b4827b0b922fba13dc3ab03da17d45f642078e1205a487e41ed8d12224209ec2b90dda003c12d80631012090c30a951b019a135c19185932a3e112430f91c512ce24940f782f924b2000c25c83d103a219d40f683530aa222c44ce8a0b0e5e1ccc5128d451abe1d9c3d684e10eb1033606685ef073a20240c5870d0652034c9ff9381079a1e1c3cc909d027a1d7417b82fd05f2184c213827b28b251dca498206864738cc14193ca8443011c89140638486018ca8d8221001e00342f983ab17ee2fe42e6800f21fa0c8a110cc1b17ee2fe41d585cd0442062c30a83cf148208645fd89010ec6184c492957705c206e41c18bee8647088424a8bfb067e25b45f240638486546c03186ed07563444152cd3d14163582031c3ab0c2a0a945098d110be60eac0318cb106463522031c0a5279602bc6b28d3d19f203bc03142a58756062c30a81b90c220a942e68d9f148224043b1892507a60e0c534861e8707139434593cb29520004a6942a587560a9469e8cb107063522191c38706450e0e1c385f50647172446d42a58372508c44c861103161854272868b279652a406483d90002077484d94d308fa1e243ce80c3084a487213ac9b30dad090e3788275048632d415286ed0c460c8c2f98cbd196e4d944ad923b089e20dc66642a5993220dc1c38ccd246632fa121c2750de2090c1528be30c462fac2e58895106e2fea152c275106e09d412183a10de20a9467288950efa1724372885119b10a965058d3f0c2a22543be85c70dca0f32121c2750de220dc1218bfb17be17dc1c389348487090c1c18ce484871e3c15282430af317cc1704243873a090c3728e33080e2a5c6bd889510ce34c2121c3ab0efa32cc1c3824314ba1ba446d80af18f217249e58d4a854b1e3c1ce8a0b037220dc20386e50efa34fa13ac6f10c2a09d45f08be317f20eac2e68d9f2b161b0c4808bdf17d62494376874327062fba13ac6f10af2332c65a8453199a1ce464c86ed054a09d4688473988a633342e6958b2b5224f41d485f3067232dc11a82e08af30eac50585790e721bb239dc795028e19b239ccd111a7915e65058ca514161ae447d92490af234f22b9c38719610e0e2fb88950ae624d42e486e507060e1c4288db48de31bc466f8cc71ac20eac39c8d2b0372172c17085f3106e236c6b183872a2a32b43e1832319e91ce63118837195a358c4fb8d388de3331c6cf89010dd724942e683d31a711b2e2fb83a9071617344769045153e496c33588f912021b5491d89252ab20f4c3ab87c10e711a762ed958a8ccb1b94966463f8772403a1d2c3a507010ee61dc87f68c5b4044a938439200917e602b84048bb3020c0bd45d1823642a22d3c0130295149e06f828f1e6d14861ce9444881f139420744a9aa9e084a22bc5d50586455c18081290ec61a720e4c1c901850fee308863e879b556c42343b38dca09a21b8c19329650cb625884b307fe0bfe23f802e85c71e1c3e442db8e0e0c5a078ca7d0bd6202439e873f042603c4273888f1062101c2938379094d097612e82e2855f0e04157833680a30e8c2f78fc700a10a5623b8244850f0d044df41d789be158433241d583aa075c477421588ae085213bc397072a317a136c5fd0c0234d2135c4df11e212a2122c5fb20dd080e67687c31a6907261de820f0696533a0d6d5330059054e1cb86ca81cb070c63c4063867e4a2a01ec0631aae054c6838bf302d633741c2803d106e169c6ae403d80c6341c5f9816b19ba054c0e68d571a52072c4238d59068203946558d37007a0adc662403d86820f4447f92a9110a23ec94388f9119e0e141d58729244251d407793b90e9e1adc0578299007a0b6a072c3d111fe4aa437b8156810f1c9c290406382a6021c41c80e51a12358c1d78cad1a56018ca848c7280c703946b180e5195a34ac0e18c9117ea02ec0318d3881cb0ae40728cff193e1bdc5f380bb0392319c2ec81ad24f107260728be719fe070c41c8c831a1e1d9468040e5907a20e4101827703860a2c0e48cb31ace325c5fd86f7070e13441d680bb11f623fca2492eb12422214954826d0922042408687530e9e091407286f08393070c0e48c7b1dee32220e4c1c917be497465241c983920ebc77b941111f2490491d8e391c4e3f349a5815501be1c643d9948f19d907264448caf17ee23e447d88ff0dee02ec920923b25d6248444292a90ea609ac248810d1c724d2c34886690886072431642039072080c13bcca31a623bdc6914203840625049198ef70712317a101ccb3119631e2043c2b702a6021c6638d2b1072358c5fa892f1a71021e0a9883d010d03ee1c294be810f0adc0a98087197a03ec5f588391a62515c4ab40fb99fe31ac1c48839079a34c2043c2b702a609dc0438d0f19722f9c4978d00810f0ecc2fc80870dd603ec49781c3191103ee0e18c7c810f0ecc2fc81a9010e515c1fd40878c0a0ebc1d08bf717c2) (q (ReplayFast.packedGroup 6 0xe540e74273872e4a3c9248ddd032d09c672e872d1ca5095617383ce849f0bec499421d8b921d0c26f8272801b00349a24217843a1fd210ac72d1a7d080e101882c83ef3bdc67641718be60dc205cc4e905dd0296310874080cb527c17b94a8801b05c40068065014a1bb42f9861501720ce40e685e9279602bc141955b014218744ae8967124249641e88cff1a12340468686f31ddd02e60b88065001a1e5410a951a814b003403286152705006eaa086ab08f60f8c343400d849e006c0dc80a1001a17cc30e895d2492029405c8294814b006c12780a1037200342f9861d12ce49644ad923b02e201943ca93cb014a0d645308a51292a3cdc10b864b06fd006e127817100ca1e5416880cd0c2a546c1cd814728460d3499b801b060a0ddc11882331b3607dc422424f80ca05c441b8e330f2a0b4406683c3069a0c2412786372a3624e49e58147290a43e418283772595093e0328171069a1e5471986e5073a20dc16880cd022e275c170951b028e0c1448881e10ab60f3430f41178bce062c1fd406585a2033415b8065022e06e42bc818b2a36093c1cd80a106b2187413e895d12ce0e2c229924924b20f3c40c83a9042e449c151424f80ca06e42bc81172a360b840b88809073a1e3c9cc8a97106e1b941f885c90aba112426940b9814218744ae8921251e1abc12780b90f5e47b208bc065037215e416880cd05420954129824d00ca06e40b883c3069a0b8413880a10c3a25744b39249022e496429a835904fa0e2c40c83cf07520a8e675877f19e909f66978d6117f2124c658427186d60ddc3c78271131e0c0208bc2d1019a09341b5837704fa045a10bc217196509c61bb818b2ab62a5c2d682c50381085e69882711ad1006e3e58a0d003508462d788e484035624680406582e20b44066861500ca084410081cc84231c6c0e681b72846292a100ca0f0f1e2112032c2d1019a0adc16880cd0c2a07341c182e10be60e6c0b887cf07860d3424a8613106e0ac40e094ad02aa109c10082a30b22136418691a523ba403c30f835900ca256c97982a9042246049a688e725020ea410b42a990160d34a1185ed07360b5c16d801b034e50b43c186e085470d3436793cf03ef0f0c0c582a305524fcc11f81f7042512560b882d1019a18540e6838305c217b4422955b0dca0fc42e487430893256c4b3923b24b209641bf94110c960ea467d43f19a8a340c6a58e0f1a650f364ad895d12ce48ec975925904b20dfc523826886ff32742278cb284b3096468742b190160f0c07b80f905b60ac49e7430d8aba158c68a42f59a8a329c77b8d32822f045c5ed863517f1045e24a811684fb14ac2ae952d18de09f45f74295852a34f2178d1390a6e477216dd42306fd08061188237274d05fe36386cd0185045e08b8c7682e30f3416880cd0c2a43dc0bf8849108e296c30a852b039a0adc1e1818b1e6e05c41a38a610e3a502417841719e6e14ac0b88a61279614ac9f38a610402020c30a85932a3e112426b91a505b647720b8c2c3288e05c216dc52b14c2154438e840d267e11ac18642c5873a246c17a42278bde26ec54b417f8c2a43dc1e6852b05a203341e1818b10920e740bf80f701f20a841f89423039905fe30a884710920e7487b83c3039a05fc11382c50f3629f4254868b1fd60ddc99b42c58c260e741e1818b058a50520bfc9d71e6e4f9c545839d0c2a43dc0bf879b14fa12a487f801b06ee366a0bfcf3713ae184c1e182db02fe0b1216dc39d0786062ca0a42c58bd60ddc16382c5056a11f439f82db04251256947914f0c6a32c223bc57f29520ec40a0802e84c7098c38380c2884f020c181442584a63aa21e6c2d1019a185417081b9070607321d8c4e5179d0e0e1e18899284607f4a568522842b4f2c0a3941c816708540594371aaee4d9469642179a92351410b8ca686b33424079cc9f2b523432008c011036103ae07980eb18a50d5e2e685c91a91019e1f392d68023019c0088196819b4d14031c0cd00c632e21a9c64f1ba50b3e3af82ce820b03bc08240cd80c603346684323881a4772181d121279d0bf6372830284474f4442941058e5217d42b5861712b62584467897f2552261c2668415052e1d4426580710d6a1adc1118479020a24541d8888d14861bfa17cd30525de02bc38f427d994e4dec6a2411798be045c639424f90da34aa066c063049e18540e682b910920c8c0668be71a0234246858cff10d6340a128c0df0a45093e1278063069a20dc30a81cd1a020be417e896d0e7651642fa88d90a5618541f0861b12c222140f7839b17ce184c1e3827d28ea0224057823f279e51dc7c682510e890bf668088371a1a327c4278d0885f31bb415c42958fd6348a13ec0ef0fe60f7a13dc27d04b3113c673424f80c6093c5f387b51a1d093e0318d00848719ac37e423587fe24ea103c7cf0aa107b62f985f51d3905a61a3823482c3093c754406380c632d40b0806317c10586031824303da05843768cc90aca003c30a81cd064603342c9853d09ae32f46f9895b1f3e3e6c65f82951981058666481610c260e74404818b1932546c1c385ef197e331c2fa8493197a05a466085c90ad6134c46d955312ba0d7419c84f725d60b0c11a939906e2148412c8a970b8a26ec3bc84f082d305a405282e109ee55ea0b0c16118c2326465f8ccd14aa) (ReplayFast.packedGroup 6 0x17cc1c280f283cb02ec0368837000a358469e8a0b02e30adc66540f393d20adc1dc400fa68a1bb42f9800f05ee03cc00285cd070a0b446a2861d13d225840b88cc081e734945028d44801f0b449a2800f00da20dca9680050dda17cc079838506ae358430d89e912c2332c0b8d2a903cd03ce1c28e8b1a5e27a415b8274817701b441b8bf8800b0624036880b268a184c00293cf037202ec84d89790b0211fc9d283f90c0d02ee0368837000a003c46c827101e625144e385ab1a01001668482e10be6001415b80bb01e504161058449033a216c9be85bb09b212b2079c06d106e3432002c06d106e0b842f9800501e502eead48c9e800b01b49a2883705c217cc0b880050c2a034c05d8d0d0b9a0e4430e932112b61b944bf94d708ea4f3c38c8d0106e232e205dc5f30c2a310c60f8c3d0b9a0e4439483d32642256c4ae86e512fe4924a6b881708ea1d8c2628449081a02ea002c2e100da20dc30a83e1043e01b49a2883711b217cc30d89612552041430982d102e200140f281e7878e202c1cf93ff01a6093422d815100aa0a243728156800b00140f2c3cd04e100162f981710bda236430d8961255222144ad897f03120b4440593ff01a604a4002839105ee4c847298de10dca03bc248872909960b4c50f400591b217cc30d8961255222144ae800512b625fc4058e5f1cb2379c26f850507ce12420b8ccff140a3432082cc4305ee30fa073c5071496038407b80f910950206372874f0e32569a036d51b00da4d1430980810fc20b446858bf71abe0e140738507027a07b469d82e1141633240829553118a0f442ad88070b3e23e4526897f11be06f40fe81551496208467b83a9064214bc48793ce820b0ce40b8865c80db546c9a280810fc2342c6a383850b92039c0828caf00ce0b844bb8d0b11b618744f483a912ce332467b92590a2a0f4419c854280cf17241c285f30aba1d0c26f88db2aa625741ae835f06c201b4975800505ae231c13482670a0611d403341059a161bb415b85f307663322073cd5f1a162fdc0dc8d2d05c2124c2f98caf056e0fba040c0812a35038605780c90a4e042205dc3f3187502069a287e1017602041a080e1027a561417040e1837255ec1704081a68a1f8405d85e709e60b445f38d0901c2327c073813d0a0e3404170853d12b625844bf88852552041465c80810672197c0b8ca4b041e4d72040c7e1268a02ec2f38be71a1213cc0708c9f01ce340409e82e10aca14f44ad897f12c2221495481051972184c28382d100a218540b8819d027e06f40fe94ad1496076c1a78ea3010238fc7fb8465047d05c61d180f1279d0416309818b1016124411183f319f9039e1b58cff0aca039a070c7e1268a2f9c68480bb0bce184c0c5880b0dda14f44ad896112fe221495480e106520adc9ff8d010a3a124465c40e199fe2f9c68486ed0a7a256c4bf8d01142a037615b8cb88177546c05d834101ba34e46a285f52aa2185a06ed34501760d04ac286ed01ba0b8430983d111f223ec47f890112fe4bac94392a9124a187c2ad856b0fde29a42fa83d30b42168c070825f19dd03860ba8e0301be079a06ec3d11202249430f856b0e1229a46a28a0b198102ee05d93450fc20e8c1e3881105a22f9ca868d031a121dc430f895d12c24a1c4428d0101ba0b843768c9f071a041465c80e119ce197415e82df02521c7409ac0af019e0324128810881c30e3430f89612552257494383c70316202c0ba8e030a2a0abc82380df0e320aec19c91090e9e099416e40dd9a12187c4af886312c24aa4442895b12fe1dc42f786130316202c10e81e504fa0f9c0948ce709221c7465c80af019e042406f8a4a817706e417095850fc206e4170833702e22584442895d000a547c5f38cff1a0634240f282fb026a0c04094871d015e037415b8c9f0dee02ea06eca3917ce32e408480e101b9088e07782228953003464d8ce319be1cb466b449f859221d224acbf50e5a2fb2248c72928ea0dc43a780af08ea1b94a1a85c488f71ca450343dfa482565a05dc1b91a0233fca9880bb0b9647b44ac83de81d703ac6144449a9ae42642c69594888f42d4855852f213d0fee614947b18a50fc60998d3287df172c4f48cc887d3114c67143e39a060f3617b8d0c877332f46638a0519950ece1c289e884eb33046618cc7199615742f982748707184ca5943238ac60c8a10ec55d043909ce2ed827284eb175c13a43718bea4b421b5c1b91a090cb62f2832c86b71dbc1ad42ef86960bba098c55b077100260048130850f0e14143433794e600f2186c18d0f0904de0c581368143028401e42cf824a0b3a0b0c0cb02c10b4e24f88ae8433174c10c404180820fba036c2d505a601b20f2c5c90be6218441f40e78c3e2584954895d12424bac05d86f70922442406e81e51caa017c22340e181c2039c42643018ee2138c0978f3c85f71dc41f4421f85f63972015c02b043d0bee73482f78be21d0a12fc3a904bd0bbe1e2943c85b70da40d342d78ec60b541d98a9684e3397c1388dc0858b22ec0a9426186ba09a212fc341070a0af447781030e321d3c3a8826104be1f747e542b187820cda154d02b05b240fa105c20b279d0a8e72684b1103a5652150d14123f214c48f24295801a060451b42838d1a1cd43928c2484fb1dc419e94de80cf1b940578066839f))) (q (ReplayFast.packedGroup 6 0x45e25186be820b18fc09895470fed03ce307855280570e1401540eb8ba6562a073c8030177174c1354091800a05aa040c4310121019e2fd872901de290c4c3874f052e1d44a2184cd0e46198c37f807113022682031c747221d0016002951a804703dca56400da95253aca4f40058102019c031828b0046001400680e7067602ec6b08a670d95039e2298cf8800b019c04085f706b2008c37680670bee001407385cd0c3a256c91d825881cf020468640238102019c01180e7001b00341f440e78046020403380bb08a6358205dc38500ce020491980e68047019c2fb808100460d62050c9631929008e0068cd100464ffc06986ed00c60ef404080670bee18540af8d0d03964d8409f839103fa4c84a5686e5051e16dca6b40238102019c2fb800d014218744ae9249017606946718cdf00463352040c0f30372019c03180eb056e06ec1d186150102041417081170395041600683af020a23e491d8005089e0dfc0fb8cf4820b504408283ce8377018c075808101e6141c30a81e7039503ce0dc8063056e019c00680f3193628c466c40f38372018c15b806703ca0692075c0670372003407980eb034a172c22a40eb81d6337a0dccd0900c602ec15b83a300ce00340c481bb268a0f0c0408cd119ce327c1da838d03e20b8408b8d030b9206e429f41f1801a334467382bd076a2024402800504b21f0c4e789d509aa24942d185c91002187c42a8d0319fa156c120878d07e6082a0ddc063017602049a281f10b9206ec45b82e083e3340c28381e786960d0c5249046837702041d18067037621443728200837714ac68184df268a020403385f70c3a256c91d895d00c6202440281891a02562443b86e506be231c4c284750376089a0dcc7251a0102ee68481b905c2019c2fb8cff1a02172c0f386528103001453b4067800a358c00280671ad2020437682151965020600280671ad2018c2f995a903d9019e00280810176003467283a30a9a325c30a806705c207c467d89df1202249442381171a96172424641f180ce0b8400280bb00c602042a68c97001a339470181751a7e03e407b81f10436352c82385c9067223120f8c0051ace0d04aa98a6b2ac2076ca544067800a018c04082b7196602ec0068ce5071a0e8c404854d192e0f0c0c485f32b0a019c6b38d4b0f1a07c467d86570752277c15e9553149e23e42ad85630b42168c69088ef07e60904105d4dd2b2507c604083a3000a358c03182b7196602ec0068ce52b0a359c0338d4b10a21b943c685070a9a325c0f8880106c634820f8c06312c24aa43a78719068601da040c0051a1e00146b180051a620204031849303db0adc65941e792b6257491d897f03e107962e482f482bf00341f18cd0827b0e149198ca4820b0e1464d4081800a2fec5f3808101e70adc03140e197ce02065f68bdf1dee2fd2031d3450102018c0028ccd197e32e41c29233198d033663b90a11a91020606680e10f6a17dc9a2806305a2020468040e788a634f2070c0cd0bee4d140318be7147a2fd2066c00517f634fc05d8a0b1ac502ee0028d0e810334e451e8cd680db0e1425c405193da154a002c00d000a337ca8d8051000a12a4002806d0176014437686150be602040e5884919ae338c68889e10752258466792a903da079a040cce3116a3352028d51b000a337c03680cd056e20dc05d800501e6153463f8cd700a20b8409e800519b2172446288e10cb90146002883719c2001441b8cd70c2601441d1853d2af6256c4b0896719360ce432e88852552496404080e7041e50442038cd92a460d7c1b087a50b9209141eb868508ea08fc96b854101c103ce0028be2819b001466f80bb000a0334075cc9b17c6124c66a40cd856e01b205dc00519a101b600280cc804f35040ba8cee800b0014a8d40198f8a057c13c400f88c203aa002d3450c260624036880b004e17a400282e10372139484d89790b024f3c91388f70a9d00160139345001e001405d80190b9a01b41c286150be603cc65689891a560794663820b1a2218741d4895d19ea49241c191551032084c37283fd020907961d58d1081e7009c9a2800f000a00642e6838500da2814ad488db13d2328c1d48c9903da3272013d345001e00649e7871901e6009c6a289450dd6271a079cca7128a271c49289e1194902ee00c800f092a2f7a00cc0bb001e4d1403688370c2600140c4880b196235842498d2f01e6006405d9345001e001403688371ac203cc65884931a5e17b41e3838503120b4440585f303ca332c10581ed19f20af41d4833b13be236caa988f90b42168c2ad856311de347c12083f326fa147c167819f070107b610586150706455438c821307fa041437286770e9e10544ca855b24b229443ff41e5817600140368837054903ce9a2806d106e00141ab80f305c24f3c0f28ccb1a7a231419c833b0a8633e20f2ca0b1a7903ce9a2806d106e0d5c6a48005001e32c42498d2f0bda184c1c28189101614ac2f987430aba137c14a88db12b6332c1af8361075223cc67c847505de171416582c909e10066170909b0b024f3c175847d08fe4e943548018801f003c37685f3268a01b441b8005070a18540f285cd01e64ffc069861d12ba259c9249259102e206425c87630dca535c224847d07e6144c24b93cf056e32fc3a28cbb0d520c8a079c6ed0b9a) (q (ReplayFast.packedGroup 6 0xb820abc28317e9052e0a5811b0b1e055c041863308e6015c01781ff1dea4a942f181c32226182417d87fe83ff052c2c7863308e614743ff41578b1e054631980f08297046c2c7804902a24c440a5834d24e9054608d81510696055a0a8c11b02a2055e0e1946482a3070c2c787ff0bc601d408d8049005e063c889860903fe0544190815708521e4420f81a50582030a0ffc075222618242c787ff0bc6046c024802f03fe0bec9d282b9020210aa17dc793031e107c2a58639034a0b0624085c4857f214c01040f580be03d2152c2111232154a14cc4e5274a1712141c2830d1a1ca4615425d87d615a460942518e4e35fa082c10508e60082120c5e105bd0876206802083c74f9c54580d482bf50ac8ce41578f0228ca097c241067609a2078c47106b20082074c0832241038e03681cc8037006c010406d84d60b7c1348385044601b417d822680db082c0368275056e09e416f8837054a09ac1e888ff2552221447d928725d6088c01e8201106e0874309825104d20e8c0ab810d2516038c07493d10e9e1b9454b87631f96078c1be82bf29fa04a4097827101e2040a0abc26b07a223fc95488fb250e088c134838502ae02bc38e812904b901b616f826904d60e1401e84850322082c1d5822300da23e447f88cf110a0bf41138837054a087410080ef0e5200a40af829902164a2c1238033058221c406242fd84460bee9198200858f0e6c2b7421b8bca176c1cb928f2492054c0cc92ef0b761992010ccfd074a0084690402987561ae497b8a42804300a468f8d1b00420eac01482c71af20f3c2278d1d11f649246348953085e08649479305015e51bc09492ef0dca086c01e82fd0c620bea17ec7630aae4fbc6e342fb8dca1d8c22f863304210b1e10d81c30052008468f8d130ffa3212010c0211975075605793ee80230f3c47c8803030a07542ed89f311f64a3c920801105ed00865f482c7080e0082163c3a51a42321410d83dd1a3600a40108be926f6347a01fc18b0c16202c2be909b02da05cc1d882fe805320e410d4021858e0e9410d80211b9600a441c8dc880530bf46c7402197d20b1c20a802918d2321468d821b1072347c1d6838b00420f3c47c88fb24824a1ca1d8e6b091e0e7c0c4821b078a182c12693ff01a600fc9f9875d289a1e2a01fc1290576086c17d926b007e1dbc706403fa9fa3832014c2c7190a086c20a883917d20b1c01f802911f24904a1d83e31ce100fe10d802911f223ec1f39241007e50ec1f043e7843620ec68e88f911f64904924943b07c24d3c73643e1907239c217ec57107ce23e2163c18b07f231a46508001082a1124163889719a50b1e6348415089233a42278d1d07520cfc01688fb249223e446f821b078620e4000860d05fa0b84a2683e1284e0b1c0fe852302c200f2163c001058d0f86947821b1c2a00fc1f042c7849a334c01e8a83058e11b217ec001049a1edc66984531a3e00f417e92ee88a70f0ca138a8327ba06f2227c83b0435112610d88391a3e27cc17d4415874a3482203c87d1a250fa61a386ba874b346c1d783a507d10fbe1ff81dc87d331a449b88f9247621dc68943a5807a086c2038a5307d20fbc92e83a51b890fbe1fc821b14a60fbc6c743e98436294c1f48c16880f2fa420383f91b4649747384407871648cc68943f98386086a1f7cef71b410fa677b8c46874b3bdc68942cf859e0e921f3d241182e50ec6e243e3990a0b842ff838b17d249140768d1287c30644243946f1c290f760e18c6887b712ec46343d7878a289a1e9c4df137a270c48b824486471d8c094832283370e24a2a92ef0ec61b9433687370252066c3ae43cd8bb60e241e7882b11f61d8c94788d10cd90ee6272860f12f216043ff854f0a4a112c98543b382ea0acc7014391869e0e421cac69b0b290e463d1814f00fa047486e4383873e502a1c0c7070e010dfe1c4868f09710976372826504b90df6a31884c860f0e6441586190ec60c1a0facd63198e34e40fa8c9086e334e427f8cbe86c71c2c1b1436ba62a064c96286a910e612ca1b1c3f522910d663169527088a10ec8ef43578eae19021a1c62b234507ee6868cd10eea340a004c1fb00110cde1be83da858b176c401818511f20b1447d4323901607bca8e86e2864313942768150802317fc0084301a5823cdc04188a5279d0bee41d8d1c85ef0eb49ed421585ee085441e8cb0842b024410a42f7995a0bdc170838b205248cc3e18dba85ef32b41d7855f10ee0b849b389d71b650bd62be8a0284cf0cfc3d992fe84bf337c12f8a1904cd0bbe1ca8ab485bf024410542d7a4964bba169c6432935029649c80a485970efc70184af14fd0abe1d68218854b09ac10e820b068202441344295896200f2125c24b11dd0a1e231804d2751085e1de8216800b00144b5427d800a323a13cc005195509d60028cc484e300146a1426b800a341a134c00519b9099e0028e1e84bf00147104251800a297a120c00519e5089e0028d5c844700146ab421f800a356a10ec0051ab1086e0028d18842b001460c420b800a2fca100c0051a6d07dea8892f883e3162429241e781ee0a3a0f2c28f252d06ee8ee8119227106e61f994a902362324a328982834b203440780c2807b001401e416ba8ee36e20afc3dd28260a1a09fc0051b6e37544a28dce826300147508e991c31) (ReplayFast.packedGroup 6 0x343c1a089d719c900266b183b1192e089c0728bfb00c60ec464b80351a1e03e407b828b19f60ea406f8a7b030a0e240888d6910061a742ed8a1d079e32cc30c80af016a02c447c88fb11fe1b9c947888528de042c09480070012339415e812b049500261e1818b00120c1a088cd0f071233ec1d481110792195c19f81131acd0446687838917f6018c1d88c97006a03e407b83c319f6037c0c58227007a23ec47f9287110a042405780b7196604dc126883d0e1a0ca41d082bb0512359c3b181e100120cfc16e403599f6018c06f8bfb1a1e333401a8d63022231e41c481bb11f223fc4bf88852552057c08541ed833e48820afcccd00c6037c69f86b324420a1c0af41bb9a1e089c6cf86951ad220f46b341118762325c0e18226806b358c113803d099e343c5fd8ccd0752018c06f83b1192e29ec69f86b30e8e070c63c81b7227e06ec41e8d67067e0a74846956706fe00d40308081016204443cb41bb9a1e2fec1c48d6300c6037c6b48d9f050628742ed908311f223fc05a88410dde25fc44287cf02be26bc08540639ac607b46b48227007a06ec2678bfb0762325c0e18c7926f632cc15b806283db089c01e81bb099e07b4687883d1ace0cfc1a08cfb19ca275c03141bb8762325c11381c318f2358c0f68bfb1a1e06ec67283411ace20f46b4937b164a0f8c65941bb8762325c113860d03e208347018d550382055469f821d079a35a441e8d67055206ea1e6c20d0762325c11381c318f22fec6b1937b07d232ca106c3b1192e089c0e18c791a1e2fec6b181ed19f6195c1d4833f1ace044c6b4937b079a32ca0f8cd0f03da0ec464b83bf0cae33ec19f8d6702260f0c106806283db089c31981ed00c733346b18bfb00c634fa0f6c1f103d90f8e47d83e19b3e0adc66641f1844e18cc6b18d0f17f60e1c12d83b1192e089c01e83e10c62070c1e88c7911f623fc05b865b26f64a3c44281950baa35a40948d4b107a07c46b3819f021a4694455903304be558c861919c87c3358c6878bfb070e0ec464b8227007a18c40e183d118f223ec47f80b70cb64dec94792a9032a17546b481291a9620f46b381f10462067c3728e33069e380c6aa82a9047247c20f8c3f3136e07c41eec81d05e50ec66b181a907ba32cc11382b701660ec21eecd0f17f621f469f43b99a1e0ce41a0833f19ca49dc67d42dd85ba33921d8c1010e8e1acc51642f185e2322209ecc9b193e04f465942f1990631ec77b8c96855b0fcc2c682ad036717940d942a185420bc4299852f22590e9606981c4874740e47ea81a120750e5e8e691e503f2406217fc609213500e601c86672b9200f4437848505fd0e560e3831d0a510bfe97e82fe86fb004c9d443438756019a198c4a50662467c29b91b2866314c41a142fd871222820ffc33103fd0bee25f83808463067c3a941ab81e206ac11491808357477407881ab0462000a0d5c07123e21a4c33481ab12e6380411b8efa8357497c20581ab01e247e411b8095234906ae17d91f520c61a8417e86a30d42497c0e8894303560a2c3a2936b0da647cc3378a250f7a47e217dc0710d32497c83181ab0e520bea0ddc6330c6206ea1b4c19f23e10d662678e4c8677276c9a7433186621b0490b43378bba1162198c5310a5e454218bd1b12336069c8d0408f8862023a180c43107d90bfe218906c85fb10c420d42fb88624312010c44100410b6e2218020859710fc01042b38ada0082154c56700410a1e21e802084bf10ec0104241887200820fcc437004107de21a8020834f10cc01041a1888a00820cfc6b700410146307805083071fb40fb406980d20e520a9c451060104fe1208316826b19ec14341318c1e5132097c83905bd044e41e82de80b7176c0a940499e7655fc0824023803e169a002c83b039609ac01182230c1e1604272854f05d620dc17d880b279e068c38c88a5025e01243f8949f07a223fc954874f0dca00140e68a6d0bd2143c0cf83372745012617d802304d6068c097860f0b0213942a782eb279e2294354818b10161f3c02483b9136e0ab43f684d70dbe469c86d91af234a145c3488419232d01262c084e50a9e1aa41758049055a146c9134049914a16044d1402384d6082c0e58223279e1c641e3883705f6202c3e781cd02263cdc701817302da04bc1e888f911f623fc467897f2492221495481310ea21d3c3588663026a060c3fd87f10092008c13a80ef052e057c846843d0e2d008e01182b70dca001409f857504be0994154402389b2135c2f68023034e07741b4809907ee1d840fc805a80931c64111812f07a223fc95488fb24921d443a786e50d62068488092d30092041426c84d708de12d4354847d0e8a0adc165418382da380c0e6818b04160acc0cf910125a6012402a8e3f09b2161c23787ff0306207c9e24135826a1af400242b38262073411182b3073e0b2e09f86f5043d0ace10581cd034e17b426b8005211603bc15b8274822707340e583c7279e09ac17d81b705fa044c19c812f06660acc19882cb0cb20b6a089c1cb036e037c135820b04464f3c38c883705f60f4447c88fb11fe25fc92492a9026242343a886b102261554205815f899a169426441138ff6161c089802109b2057a17ec60f0b5e222c2ac858702250bee41d82de85834c5c2728488850718ec6cf41ffa3de47a489a85550a66))))) (q (q (q (ReplayFast.packedGroup 6 0x24205ecd0d071234f441280351aca062c37280f71a9217540eb8ce301f24d6c0cb8cb10252024405e83d111fe4aa43a7872902e102f641280351aca0ce419f80bd09ea33e207cd28f11f612e4ad28ccb13ae33e207bc6e51a7a17ec01e821f0bbe343441280351aca184c0c5880b012203dc2e2835901f21374057889d11464a3c9798885255223ec08487530e9e0f4426187e30fb214e207bc03d043e16241f984cf0bbe16ec23e9595246e529c07b93cf01f70adc0c940f987e6162426783890bbe184c0c5880b0b8a0d6427380af032a04a4292867f01ef0c7c9e740e58552067c10f8d3d043a18cc01c80bb92924f3a01cd1dd0b2e477a014c825006a320c64980910072067c01487190ea2265492c80bb192a209401a8c9307a20d040978c7e81771d444ca9259131a49249758c83269e322c05d8c7b12a6296462e8c7f279602bca4394108177320c14182b718f900a601480f9016500e60148c8304fa182c01e80b3078a00e41d48c81038a062405d8c7b073e093406983631452084c08140bb904a00d4649827d1906024441c8c9500720ea464081c50dea02ec4e288ff269e296483a83d1191631fc3b1893e8177320c048803d04fa00a40598839192a1bd41708825006a324c01c81c506be0e2c40192a901f61d3c3588c89022217ec25e80bb191500e60e28c83007a09f44128035192600a40598839192a0e2c10c83cf191623fc95480fb0d620442014c825006a024413e8c9301ca00e463e8839192a320c1d5827d007a133c0e2821919160fcc0148c7b01a64ffc9c084b1025231fc372835a805300a4644403984fa039441c8c9517ba320c17080f7038a209401a8c930d6209f401e811119164d3c26f85d30ac20cec4e288850216042400380388223133c2c483f3149a11a4082807901320f640178e4d0156109207bc03d04fa039441c8c9517ba320c412803519260b8407d811101ed044e1ec81c48223265492c8993110e2f7464185611916071408483d1015e0d0436240fb84fa20e464a80910ea61bd415b8c7a81ef133c4c689932492221c9a78c8b0b1247c485588e90216022426040e5904a00d40488c9305c2067c07b80f90e321d440728c8881f30f5c13e40f785c231f464492210e5203964c5897f057d028692e8bf68123088c04880a11ac2039467a8d091a72088c52a883d1abd028669c8bf51a12039467a80a114ce088c01e8485038631cc07c8601075e23e447d923b251e49244a6882f0f761a5c39580f681f354ec68440e58142088c44980e51abe34241d7838901f2353c91889a881f32fd407c80e51abe34e43008d09075e02840c58a67044600f4242817501f623e447d923b24922534417850d0d2e1eac3958cc713fe03dc6a28d6121424d6c4048cdf112e32b207dc9371a1103e60728d5f1a720284684889d251e48ec47d89a90a1a215c6a78cc7067205d482340e59a120ebc050822301ca25940d181c319be351407d8c7281cb028469c86011a120ebc1118a67007a12146a780e51ac22fd4a9d902911f223ec3df87b924764a3c924882f0e56224c07bc42f25de4dfc12140e5907a088a050c223014202460048839012102864128c911a7234240fa8bf510fa0adc65640919ac234240508091192102866b08d09075a0e2c5fa8c2307be23e2048c825006a357c11181c318e627cc66f8bf50716024467a80a111f612e44eb8cc68143176c947924926fe51bca2a83231959024641280351abe088c0e18c7313e6337c2ed8bf507160ea419f9045153e48ac30c956711f61d8c65686e5015e4a3ca37806382524fba02dc0a117f100d6004883b0396002402d82b70069016e41d803d0416080413a80ef000a13bc2fd8837043e088c394826b0122367c1d5829d04d223e447f8619105625fc44286e50eea132c0848a0904e100d601a883b04f100d641d8837043e0b7c13482230dea09ac9e787190e9e088c37a838d131a2654975924924b241d41e783d105aa0982004c035044e002441e8d6880130ec464b822701ca343c5fd8d630012339401a806301be0ec464b803d044e177ca61937b1a9632cc2c580f711f223ec47f897f251e4924592821b00b64aa426784e905f242341ff81fd02bd03de1f08d0e8013343c11380090762325c0e18c79071200d40898d69031603dc65981df0732333443c81f281ef00d40898d69044e0ec464b81c318f22fec9bd8d62806b00240318bfb0762325c68782271ace00d46b480f7196603e467281c3068e31e42ed8545245a196c3b1876d199a0ee46a5830903cd03e66b380351ad20ec464b82271a1e27cc07240f79ace00d46b480090762325c6878227038631e44f983e919c900d603183b1192e00d466680f70012089c306803d01f232cc09b824d0e1a0e8424f80d1150903e603183b1192e00d466680f71a1e2fec0048227038631e406f80b713364a2c2ea83410772352c67281e5029220a201acd0f006a0ec464b8227038631e41c484b911fe4aa469f81ed1ac500d66878bfb0762325c0048227038631e4408830b00c600f42678d63006a333469f8389097223fc95488f912fe233c06f87470d660a740db837f227e0d0c14b8929244100d66878bfb0762325c0048227038631e403180df007a03dc07c8035251602bc05b8cb3049a1c341d0830d229242f414440358012) (q (ReplayFast.packedGroup 6 0x2548e54197a35a44648d7869f0eae0c743e6412ba2e24624883918b0faa0c5404e4069840a082434f91af06224502021c67d02be000c11c867b0cf21b34321866100e2244c484957f1b064c2c044852b008604ac034908b216206d482d412ba2e246248c3910723161a5c18a81d880d301a480a91ab2196482a021c8bf256e07ac0d188bf256e418412d81eb03d202548d691712356422c88c86d50526010c8d7409585aa4a6c81f90e7033a558a038c67d047219ec33c86cd00e222fc95b823b017901c611c867b0d9a08ec04a8071032d02560958fec80e301c480290cb072d01c60388095072d068e8ca9196833304ac11d8fec817b000c04480bd2606065e8cb919d032b07e47fa415f8d9a242a0a9c15f02a505ae1ea905e82bf057c80181a72019057e12f80212381054e8e991e903f240820a4c69f07290506038841c826f04dc8e28ffb04be46da09bc137004207e48ee4137a00a069c807412ba2ee07e48be410da02e00848fb408f86824a9c3bb88f90b364eb202fc05f011d042e2fc885f00cf190c033801d1b05042608284b1125a1b6c18d40f98c660412072d255065d03364a481191b0102f68f1901703f2472a05dc949106902e6619808c816f02dc8e881a123ad02de16d8021241d02260019573008a3fea033c64507fa120a032c389070e317a01cc42711520c0a011c02d001a209401a803d00ca070c0338023099e0fcc2c4868318ce31d4631876f06820f4447c88fb11fe25fc92492a9120a416437c859f0b361d2c35893df0989008e4128035005a070c032803d0bbe184c405818b00720b842be84e52136131c23f82350c9221a495a83530046360c0a84039904a00d40068065005a070c033821d0072342c5fb8c7526f632bc319803d0c62086c47d8d9f056e332201cc52b01760aa40cf86330071019e6808d3b18da27cc66b4065807a00b403281c30bbe003430983c71016062c03385c509ce022405b84cf07e61c0c1ac868317b602e4082846927ca0c0a05cc0af0dca1ac4a3b87530f16264cab1888726aa45ba05bc08900ce00f40168065104a00d430983c7017602dc0a8888107760ff431990d6816f4f949d09491009a4ed43198fe6811318c40164067805a00f441280350c6216ec5e785bb05da11fc03285df0c260f1c0448427051e019c0a089310172125ca4883bb01e1019e2138613078e3a8c03340898b760bb423f8613078e3cdc863802f27ca01fc033c63301e213041dd402d904a00d4424400d812200b4671821f104a00d46b28067001a067c0448d490f460acc3b880b70c5e47fc6868341047246b205bc02d19c6209401a8d650c260f1c172921323ee33e40a9816b067a47a48e9831703f208f48104089904a00d4033800d005a087c309880b031600f42be84e52136070c23f82350c9221a41a980231b06153a006c02d19c6209401a8d65043e00f40e1838f1a1a0d041e888fb251e4a1c066800d0b320af467c406797f200b46718825006a359410f803d1aa634341c28341038603941e88c77099e02f447d81d7251e35242c493d907e616ec5529148805b2fe404480671aa6087c41280351aca00b46a4858901ca0242016c02d1962087c0e18c771a1a4d6c1c98825006a03e46b2408980ce34346a9821f038631dc0168cb10726209401a8d65007a02445fc80e5017a04241618089067223d418180b71a9203e49ad40b7899e177c9ec80b9098216ec23f832d09f20352044c21f007a019c6a9802d1a1a209401a8d6501222fe407284cf038631dc65880b707a2196c94588ff0baa037c4428d491e6e04341f98427011211aa084c21f007a019c6a9802d1a1a209401a8d6501222fe407284cf038631dc65880b719f20ea419f922b05fa4a2c2ea812901be3524a0d81e31e6d019e0168cb1043e070c63b8825006a359401e816919f22fe4686833f10ba23ec947935b1a92019601f89fe805b087c0488825006a3594016816919f200f4686833f038631dc1c483c71016062c03390450b06133c47f92a9279e1c643a880650d6228ac3e88efb035647dc20f82e92b45019638c8cf91a1a359419f8389208a23fc954821f007a133c2c1809123f246bc3a88065056e08e411b87dd262a52ac90680f7a5f6568a033c02d02d233e44128035043e34346b2833f038631dc1c4904511fe4aa4048819f0df100b60168cf903de087c0e18c7700ce354c41280351aca158426f8d0d07120e645fc8457067203dc69e402d843e070c63b80670baa354c41280351aca158426f8d0d07120cfc3db8bf9005a23e447d92f3251e065c0948d3d0bf6042429c80bd0439019e6a4821f038631dc68683891aa6209401a8d65056e332c1d58bf9097223e447f8d3d119e25fc954812b0216019a095cd3d01de354c2fd8d0d071212e447c897f104a00d46b2821f007a0aa426780bd012211ec9ec410b904a00d46b28d530f6e343401e82b719962fe469e85fb043e070c63b8389097223ec94788f925e6042c0948197032a16740578539043a02f451d410b904a00d46b28d530f6e343419f803d056e332c1d5821f038631dc1c487e70fd21d8c31880910a4a0fcc0cf4109843e070c63b83d111fa218c47d928f0712209401a8d650baa066405780f70826537a07bc3d1056e332c1d588ff255223e44bf88cf104a00d46b2806780ce) (ReplayFast.packedGroup 6 0xcde069831a866b4064807852f20090cb614381e92a8a084211ec23d296500b601692468657083425342ab85560402194c3d124da1cc2192c20d04d10c8e13694ab08420694421431b8412030c3c5959e85f74ffc0e242d18fbe071215fc68106490a4e0d283f5000104de235813684d308240d288650186007c23e9460811b14cc046425f8d4a0732120c19f05520902128c08301e1093632a94d481271dac04982511ad907dea7b88b8834f09ac0d34037820a00dc07841eb8c9e26ac07f40b785fa02da008c3ad043200420f3c3a3054e398c17a8533020e3f820ecc2090965071e154958282cf09b42a941499916305460782fb1825045e0d2818e821f1b6402681e320be042e2aa81e305420b82066c227038102e60de874680ab046c02a802e816f09ac07c40938e4a1ca46b9406f84121aa4052406b8a8e304a030c3f504f1002e03082050016478412f91f280cf019c102806104be078c8f94067801608148f04061840a404a005c00b040a078c809802123e5002e01e806100d6019c049806f001607648fd400ba6324644104920f23f6125c00580b702320b84299914a816f1a7c96d852b04da17142a5914b063a071c460924d12a24ae420b90ef26264862037c093007a018403592db2afe430c98580132a6e0afc037936e812701848eb86a5261644a4abf852b263245ec0e687cf001605243ab87ed23b101be12690f080d73eec7c1867b0125019e0309001204a19ecabf90c300264ea413581f280c34b6c03090011da201ac80e901300ce409c9898fdb00de082424b931900163fbc05b852b04da17142a589cb1fc501be34289ad080a005400989b100de07da033c00b00d640748098ed125b61d5c0338209092e4c647f780b70a5609b42e2854b011a3f8a05bc2e1023214cc7f1406780d640743ee8ed125b60cac7f4877309e601047ed89b104da019a046c7d1061101ae0ec901280c3018405b40678216208a030c1a100c247cc03389c1231e04644d88651228a002c25190b9038e02e48214067834201848f98fb325b609b4035824309ca171424b8067102501ae3b99319231e045c821826d0a563ecc96d8209092e17142a5800b228a0c740e388c11186493419a92b9011a43ac85c805703ce2422030c1d9019a14ac1358549022a002c89e80032ae64c640308669230a0c740e388bf11824adc92681eb2572059c16890e3021e01aa066c1d91382461418b82690a22481432895c3129242bc89e800b24060a4c18e87d11992033467b43179b0e4a7c321837c816f1ac405b81d923910c561698912862748040d0901885971a8c9b582cb12710c46272954c861b129c01e43098eae0522183d17700423fb2181c20910d213e408d802e85ff0b3425f817885b71a8c0e641d1a79e52cc46441cb8eae072a056c0ad2349072e3e88040815b47e48fb91810d3e074201bc0370396430a01bc03713620004272826d048606642e28067080a17e400982da806f02b420080370806190c99c80f0834f09b412184c68157069c05542cb847a07c60dd81f0848346349088293216d029e06a80db014e0aea0d3c241238e069c8ef42418156090416591b685b7090c16d8199002a249a157cc0517fe301c1578c02831f08240c7929c85fb09b42bd81cc85f7065460642f988160a1a17ad0ad03423f5a137c26f03990ba611e883483ef09b428b40aba38a47740fb91f0805b02ac01642df85ea00b216ec91d005901c6038802c821304240164111822200b2112c22500590b6e19b802c857f0bfc016403f807e00b20a5c14b00590af6496802c8577435c016429d86c600b214bc9ff00590a3e522802c8513227c0164287885200b213ed591005909e68a4802c84eb0d1401642718fca00b2136c609005909ae2be802c84d3162c01642618b1200b2126c5850059092e2c1802c84871774016423d8c1600b211ac8390059089e306802c8387070c0164223899e00b210fc83d00590836313802c8417178c01642098bbe00b2102c6330059080e1368877040508061eb802c83f31ec408641f5a0f635920f9c02d0c120b020f8c3c502bd07b601685df0d463e34310874483d313ec01641e78c864ea20f2c7110cee19fc3ff41e38c6200b20f0c07922410766317802c803711bc00d40f981f200b2022c045259d075e016863102a3054401641d391ba00b20e8c1d10ce60d5c98141cd80861b420e5c01320cd00b684a802d04f906ee4128034803317ec208853b003214e2040c86f010101fe03f8d88815702ac0518344836b405c73181a123fd068e4b482fa83333e747d181a11d85065e74893b4832b0ea44f5415f80860eea036c577020900b6016806c82574e840e9406d839a01b4422410d8bfa0ebc918894c81c708748f3402d81c600b205ed48d0e4a4aaa04ac80b0c261712038c5df0f8d01a68cb91a500423fd202ec10d2395010e115867d02be000c11c867b0cee19e43668643008646a48e49205230a011498188b124be017448990132196002a02ec15f00e1010e0af82390cfa19ec33c86cd00864c54145805d012a01a40cc4095a32e467411d819480d308ec05e839711620c4c34f940e80bb010c98a828b2562209433e815f000608e433d86790d9a190c33089132afe360c98580890a56017415b812b00d222fc46092b712a207a40f581972606))) (q (ReplayFast.packedGroup 6 0xbac49d80cb007e4e5418180550f4200c40c9828b00b23fc40228fe480b301648189087013e03d443f805e80b301141809069205a241c04f933301e9007e00f80e0801f0834070800f2966007e11a80a2801f003c0c680e1101620cc03e827f041a003c00f820903c60384405822300fa034c1689121046a06ec4198059031a489c9c2817f015501f610680e1101608d40dd800f03c620cc02c8223053a1e7c18d821328ee1aa4a6c8469011608442a78bf101a204740ff811b225e4ffc03e90ec81a3007c01280d901a217449f740d19e6e0712045c20d031a038411a880b03c6082424c84a70182047c091812517e207fc14293c1023901660c982cd284e1e8a007c1e30446003c02c808b09620a7407d831e81170e9407081e300b220cc0078223029200e409b8073042e03440454217868a09d20a4c1e30446070c0c580e100b220cc00781bb046a025406584b104ea0c7c878819302ea09240a1839081970344065802f03ba50e204ac29d262a034406581fd0a45016607082350291003e070825d001e4f3c0e2400f81c2097400784990412016404a81c480b30fd407082170426003c2df875f0502016210bc0e103c6003c24c870504121d140c986a9042e41cc080855509e2025212ec00f0e0a0fd407082350312070c9ff92d3029209243a281010d52085a0a4c20d01c252cc051cbe701c206ec042400f841a03840dd823517ce003ca59808597de2fe45fb819517c9004601780bf014601c2007c3f707ea078c11180e104120a0c32a864d0dbe3dec18d8337019600bc00781c5012a516c278400f841a2f9c070823507ea088c19b80c70636032c1fb81e303760824226936f0646020c0428bf1007209a41bc82b102920bdc157800f00220972141c2830d521022141c20d01c2078c41983f70446202c10b930103fa06dc3a281930aaa51dc27880f1031e025a10bc0e103c620cc1118161012e0834078947708110706629830d180103860e08bf5001203845ee8bed247e0adc05941c197ce070c5ed838917ea0d1c00440e9841a0a3407481c083472fd46088c1518121ca4141413f873a0b0c4048217112e4d640d1813e857f083410482bd03b2171427582be82ef092c0bb9438822705bc08940e3841a067c0af82a90176038a1adc20d101609840cf815f0176087419e8f910a12477a186c26106190d665ed8bef08ce2fe21abcbf517be304c613947b18a10d1e9198bec868b11fc04b432186ce09f2066c80912dd01ce039807501990a8682f82a083370d340cd41cb8b7a072a0dcc1b902f90c0e03a830286270adc475430d84461a0a05cc4e50171074e0e98d38861307bca0642ad84460ab216cc22326690b3e12594aa858f078c96a42c583c62692055c4690155090e121840e812b062c04a42b584c2293214dc22308b90a5613089b684db090c82942658412188212bc20b0705089e121851e83ef078c3ff41e784120f4a0cdc5db0335072e2df82ce837309840dc41b584120daa0d6c2430589029610480a4834331d43898c628143028469d4157a4ba34ca09eccef1a0606b46374117877a0cbc15a837b1b12171208ac3f303b6360c1a9845e81b3082c16340b9844e063c1f7405384da002c26d803d0b6a13b40f185a901fe108420f8005067208dc08283f707ea00bc06180b9063600d402981c5037a0ae205cc02f04ae0f649f481c501724bc2029c0c304ae024401e81c307b20cdc1878ea905e2037c14d400b8ff2002c0f18205008308dc078403783c607da005c20503c61fe40208105001600dc01a82e10232252432880530dca12ac04881e717da383c5f3405383c602448868127062614cc0d0913a806f078c3fc803700833cec005c2050082002c36c807927420af401e400b808208141a6826d0ff2078c08281990016015c19089f10416090c0a7400b8016078c10287f903320414020826d043e0d34002852b06720a5410493ff0fe2000408b85c50a964c6415b874700a6226c04886b3024e44340d091fc80a71d1c0f18105022a082425986e5121a52bc0ab8053054d002e0f182050ff200dc10f834d0016024401a82ed030248cc0e9400b83c608143fc8001069a04143f88117043e002c046c90d05a64ce2029c1e30f9e000c029808d23fe460c184913a811b023416c81fb03960ca4671408da3ee068480b4053a19a438486f90e7011a4362020c26d040a087c1a687f903c616ec2e185c10b6a020c02081b501f2014c09e830d0015014e2e085c30b764e1406c80530a5904f60f180f911d6001400183a304ca04f4048429583c600da0dac0830db24e8418a8294808309b42dd82050b6a1fc41a5834d0ff208dc0f1803703c603e404185b10b8200143e78117093625ec6c188a5022a0adc32193a900ae0e0c0ab82a7036a1d5c1a38345209601040014347836a0d1c82584fd2155055e0ab807d21c90d1e0da83a31cc6041c245434583c61f3c5f782a7036a1d5c1d18003020e01047ec42ed9a1a1bd464f41d39a7a1bd46524117841209b40f184e5052e0bac0c783750df5025e04c8097005d036e06d9563049609b402788bd09ca074c23b82ed083e045a188c2090f8e27b41524225862208921a1c10503c211a2027c04f2ad6035218ed0191fc20c747f6434184760cf6102833b83c602aa0a0c9432662050213fc12504fd) (q (ReplayFast.packedGroup 6 0x40e43e800e807700ec00740fb841a374207ac2a7001d03ce10682ea8183083406040efa876003a076c20d03790386106813881b708340df40d59cc6003a068c9cd001d031e915800e817708349c240b7a92e003a05ad449001d02c6106947681474974007409f9d4a003a04dd457001d02569f8800e811b04ec007408ba6f6003a042c20d26d101f6106934880f7443c007406b841a1d6a003c007001d019e058800e80bf02d4007405981da003a02ac0ef001d0136083800e806300c40484049841a012416483770696083c0c4820b286e1c6403b8985052201ec2728116809701dc216898480930d2c75340479a1a0bb464f82ef1a0500c6685830f006900ae6858d3b18ea532c004401f8e4a1ecc0a0400f801e00f200dc6df0e81003e070823517f203840dd8bf7008e0ce45fa800f01c2006c0dd8bdf0dea00ac1f982230062070c026836106be08d45f6801f00960ecc5ed8bef06b22fc4a1885db0eda44bc05781e6808f2fd4007801b17be1bd401881c300560fcc5f383291436300a018c01b00560fcc5fa8be7001e03845ef823518362f7461188fb249200c437a873117dd00c6070823517f100ae0f180e10036088c11a800f0062042401580472952067406d4047803600ac11181e3006204dc21080e1046a003c08480470576007c87881750225011e10681e300362f9c0708223046a003c0188109015e04145ef86e5257a29740818be0806300ac0f180e1003608d40078be70062107c210804704f209d4372885907ca11fca4f8049038a01341d4805502ea43c202acbe701c206ec11a814318720ca461a404d97ce003c07081bb046a306c1e788fb24920d645fb404997ce003c07081bb046a306c0e180d917ba047461188fb249220545fc4047803610845f3800f01c206ec0f18235008e01242dd847f00a2035404b82b50109012610692db101608242e280c10a960f640e282211e6d00c60f1801b04460592015c01b03c6088c01581650056038400781e1009900ae00d822303c603848b781370072020c92a89dd01c22f9c0078bdf046a2fd40148bf912560ccc82e401b81c206ec0f180e1001e00c401580450092006c16d804d84020ae2022c4e5034e02da015d2db17ea2f9c00780e103762f7c0f18031046a306c0158045074e0f141e7835711fe067c95481a307f61bd41184045841a078c018820501c208d40dd802b038a057c02080bb00aa03c2020c20d0376202c27281a7031e4e1407893cb05d60452015c20d03760ffc40581c3078e057c01581510072139405c80f280370834022801a8063013400780e1008200145ef81e3006209bc5fa8059003603c4250823500ce1bd45fc405981c208d402c804d001e2f7c5fa8bf90dea02340334059809a0384020800503c600c413780f8809b012c02081e301c200c409889130aa9010601880e1008201240269491009606ec79d8237208e0162025c00f0571012679d83408083083400780e10082011605d83c5057101060f180e1001e054410680408063083400780e1006201060f882b8806300c408c81d70062046407081bb00821c5419e404181c20b6c11e87a88063003c07081e30062010403a809b274201349d2820505790106070800f0062038400281e300820b6c0a84041841a003c0708103057100c60418d8302620ae2007c20d00be003c0708041037600c411a806b00921454022891300f2544441a809b276a050c02582572a4a0e42022c06b03c60384007804103760112024c041001e078c102804880d70104018800f062e017c07085150062007a02fc00f008200c4452801300be14049d4405f808203840f1800f114a06ec03c804584be03e2020c0e103760834018800f01c208d40f18041008a0b6c0af8183279e0dbc39b811d00be08ec0a9405faa6e015c12b81c4808b078c0a88045008200c4007820913ca12dc02f80d327fe0e7c095830911c5017e070800f008a01340154045801e0cf2020c1e3040a08e40204031808a08e410680e1001e011401882db279e08f40f182c12afe01665f881e3028605f4198404581c206ec1068be703c60384007804500aa054498c8651007202ec4a483c1078a016492088f902860f4202ccbf103c62fd40358241183901565f881e31e76081419e83ff054101161068287262e0bac45281d1279e0bea018c1bb01c100aea4881c4801f003c1f981e30446038401582dd044e14940d9870b09ce0c7c9e79396805700c400783f303c603840dd8223046a01149e7802b27c201641a9402b841a078c0708045106a0e9c1b993cf020629bc111800f07e600c402a8763007e2fc411a81bb04121ac411d85cf0186139ca94875b052a11d4094802b01a6050c25886e517ce2fd41e888f911f623fc92092492552307483a874d0e52314a015c1e317ce070406385fb079e23e402f92410056390c605405f97fa06b461c4059a7020712022c1e30446003c1f98031008a0d0a01fc03f04790156321867927c100fe1f981bb044608d401f81c5007211a4022c2b703d900fe06993cb03660adc1a9824d0e8900c6106800f01c2202c27294a9031e00c42cc817703b60712018c20d001e088c27281e3006206e42a94031841a03840dd800f0286527ca5489d91016078c96d909b09ca063c1f984f3046a096c24281a9078e1f7c9e790f1012a) (ReplayFast.packedGroup 6 0xbe0cb8e91005e174485484ed02cd00be09b90c3020900b60b684ed205d00ae0f1802b0d9e11a2015c5d100ae089200ec1a904e10066958875500dd005e0098003035209c410f80190122004c686808b007a00d464f8017139e143406e401783c6005a00cc003002606a413880130032006e10f8d0c8033024400182e10026062c00d930528de017c03386710bb6022c40181850bf628e464f8d030732137c096801d139e27449248879118e09cc96e92ef085e339c23c86ef0ed2006200ec035104a143412c81df1971006e048808b1022000c1708013113a229c91d89c9085e1d8c01a8c9f04f607ea009c0030386004c00e801a8043527ca5482970fe21fb40a5401d806a0244919838b0712087c63b401b8026000c0e1803d006a0244636838924d223ec9479249043e34f40458ca50036066c66b401ba51e51bc0f183f1002f081410d40139a76024400b8235007a005c102880b00260e240c28003004600346a388030116176ca618caf19c2006c170801d079e186447c88fb0dca09149478475287e02bc0ec401d8006062c1d583a91992225c67b401b8006530c670808b195e176c1c4816919ee0ea41e78619105623ec3728763251e50fca3780af00c5005e00181c30055004e00181c318e9000e00180910062004c00b8dab003608d46d8401ba466523477b835513a6364c46982b7013e365a00bc013046a002400180a10121005637a85150e321d3c0e7898b0b3e166c2e9897f098a0be46454013800600c40098d3b001e3592009cc93000700f40e281e3012200c4102821f0006004c00a8105015601e43bd93b509624ffc18a40158026002c00081e3002a087c0dd82050312082c00b801b0db201fc2dd84e503ee01b41cd90fa8037078c102801a802f00040dd8205002d006e0878150802f002c0f1810b03ee08bc18b850b00fd004e00a82050312082c00b801b003a00b401083f50932004c2118421064a01ac0fb4013893212ac1fa844d005a078c10f81890416004c017841f01fe0a4c061806d0dba07dc1478e4f0556093a017c025043e219492a82d303ee4ffc827823e8027126425583f5005a087c0c4820b01b2004a010c1e3002a081400b801d0036087c105810500f200849cb80d3093a0f6416980e127c100860f1810500f200b410f82bd0b7611fc06c802f27c2193c3218020805f078c0b3402d87e60b6415a807907b20af43648288803b0ce41e888f92476005410280530fe206ec016401b802a06ec102801d0086006c3f88053005d010e0f181bb01fe4acc88887f1005f0f4447c923b005b0b1417382030011007600b81e3002a08140c4820b0672006c323864f0caa03fc016801d03ee01ac24d93e0803b0ce40dd8279055a113492a82b9047e072418982e7003900b632a864f01a64ffc10882ad10ca51ac471401b802e087c102801b01a60a7419b807104f2108c06c83f300431e9c0fb401b802e078c00a81bb040a006c32183f500c204140169397019e032403c93e1014a00bc7ef82290b660ae200dc1e3043e06ec00d841f0d5a07dc19982e7057204443d3801d843e06ec01a805b05e2085407581188037062410580c304ca11f41f9844d07ee076406483230649005e00a820503c6042a009c0fb03ed000e36781e3006202440e28015040a042c0ac80310122071400a81e3040a005c07f829702161fb43fc90c3002654dc0014017aafe042a00ac1e30036010c1028015002e048c82f81e903ae399401040158086078c00a833b0e2a054200ac1890086012c2dd801502d6069c09a807527420af200ac1e30fda0624021804b0b76082c00081370092005400e80c92a6e05ec06d826c8093078c02181370002062410592970042041c196953700fa0b2c97493ff00ee0ae2010c1e3008604dc0dd815505c205f41ea8447004200d4a9b80b301a60124178404b83c60004089929703d20b840b5813701760082021c00b0002082c0f18083008617641ec80050a96044c06c930b1b06045410281f70c86087c03f81a70f4d010e00081e3002e048c82f930b0376081403f401b8416078c11186cf00ba0ad408d812102464ffc025810501e20fd400d817d069606240fb836d01760c84072401b8446078c08283f501e2048c00b80250086087c0dd816f083e0c8c00d847d013a030c3f882fe8097017408d93ff0246048415a86cf043e088c10581e301121b64025816f083e02b406082bb101e27740f240ad8376088c052821f03c611f44ee809d83c607dc0f286392222060432b8255246623e40428c888097088c0f1817d0686012c15c40898446078c05583f500d205f41a5808906da07da044c1890446078c055806902fa0d2c05d827d06ce08a4197406983c607a202ec1e304461b3c021821f0312082c0bd817907b2013402e80ab0b72041c9d283f5058a0d2c07d814b051d01761ec82230db20d1415e404d8446010c08280f1059e0fdc2a58293022600ba021c07504a1008619a844701aa03d4026852f206d000e09b86a500ba01a402182330456030c04480030da60b5404e80ad063a00841838991239901fe0828199022e0cac05d847d00fe0e8c06a82f5009a4cf4093400f8632003a08cc157001d00de1068036822f08344f84115841a07aa089c20d031d01b6106806c821308340af40ff841a03fa083c20d0531)))) (q (q (ReplayFast.packedGroup 6 0x4cc874401d8006002c000800f083e209418587b3003a1f7c048803d1082007c9058725010e081c41391af069e0b8c131401f801600f4000874700de4dbc36c83f7009a03b200ec0070006320c52a8c88801f000c085800f003a0c2c3d9800303d213b40858001007a081c8d782370472013200ec01d02ea33b200ec0071911003e005882510824e94085800f0026001c0008091007a07141788c810536034c38683108027070c0ba8c6519ce532c048400f800e000c30081e909ba0a1c085880506160ed43d9882d1f5a47944e7800f04e2064400981b7027a42d42ea83da8027001c641400f876a0092000c0030016078c00086b104be0b6c00793cf02160244004801305c20a1c00e82b3004e3734699401d8016000c009800105b6003c9e781e3001202440e686a704be47e48ee91f5003e4602009c00b0006000416d800f279e078c0e38008801f002c001800700020b6c12f81e3001e0a1c17082a923f247743d887b7043a36b411e8d98801f000411d800b000e000c64582b30002097c0f181372a6e551407e80d48003000c003800f03c60004048803d0026082415982a919160b840e284e5034e007403f81d6801f000c0f1802f012200240cf80130566003c68180bd1a65003e00181e30122004c15482e1007a000400780b9052d00be0178003033e0242017c00303c608d40e191f105660aa417082e501220034011802f18de340c67785db05ae0cfc1d480c7136a1c3c3729567194e33643b181d48063001c0488c83017a3222015c007191202443a3807b18f90046015819d002100b600583bf019a05d4701813f015100ae111826107e60a541ee852480370a9403881dc80230fcc11182610545003e005826b0089001e00880330062000c048801b000e067c07788ad25521d44015800f0125001e015801b000e00b4019c02b18cd001e0158c610122006c1db860313f651ec01d9575016a001c0198247018a21ec040400f812200ac00d80590c06003c9228355070a55d46b5812f1ae100c6015801b005b040c15b8c5e805700c401a803f05c206a401b800b00060244170801b078200ac0f180e2805708d401e80910056088c021800301220104686876d0ba6200c2b0803d0036061c0238c9f05da079c057802c807f002c001803505c200c400d805900920f0411a8091007a0d6c071802b007e343464f92390e3208f2025c1e3040a42aa024c03505c200c40d4803782fa00dc11a80030036016430181af248223e40248ce70f6e08148a040498016006c00781f507a100de00d815d19ce003c11a8cf8806b024401880350036081401b8235008200ac68685d30092011c64f81cf137a1c649208515016e339a024c235007a010e069829d056e000c00580411a1a1db400d80590352040465c90b300f6064c3cf402b80360164301800f248a00ac1aa957502e10106020801a806f000c00d820503c608d401b82b30083340c0078d48806f002c00d80592156004c9a08108806b00c401e826b0312090c23f801d295203cc0ed401d801608d4272826b0312011417e801c8063006c00480a3012100b600d80d1016a220c1ae83511d2500aea8285732489009613380028037006c048401d840a010200dc03d1a02000c4dc801d003606a41d6838b1846086447d88ff24924aa46998003102200840e982308043002c408822307e609840109397028e06cc14f8278804309841f98223052a149417987630dca41d200ec01118da000c00d81a91a0200f41d6838b043234cc9c082b719ae02cc047401b9a7a006c0d48ca5056e08d41b880b30a32002200dc0031a7a007400d8d01012208d41d6838709a2067c00488f90c0a0c9c04d8721248249140d88ced197e1c6406f8155291d007617080031a020e1c0fc801c8037340412584d111f2490400d801d010a38e427684eb02aa155420f8421007a092c111838107b20a9200ec2350011006e008801b046a35fa00dc0030022134447c923b24820e1c30283271c72389c04a8fcd1aea055406f8d6d0e32523a00cc00b10161394125949f2952044c0a2805113b1005e652808b0121004e1b48002802306444dc400b8f9e000a002c09118ce343464f82ed0119000e0098d0b0026340400980030386005c00e803d00160084008800500360064338802d0d9e087c11181e3009a014c018401b87ea0fdc111820903c6053c015814d28da107c2258025018611f41914019843e0084001801b284a51bc44e923b006a024401881fb1b860d2467340058006004c00b803d001600441fa83f7043e0084111801d000a070c23186d9005601a427680190e8e0f0c0fe80731c0602fc2918253006e072a00cc00300d213b40e18223004200ac10f8d0d012e00643388037869a00c200cc0d7284a1b943b18629006e08b40fb40118006004c00b803d00160084111801d000a078c02186cf0156006400180490c8e078c11180ab083e108410f81c3013234340258279014e1f7c008404b8dca1e2c0468c9e8093078c11180ab083e087c01081c3034a026402480ff00a6030c23e8a6f04ea013c01840498a96044c0ee404384460b1a005c03d03c6000400581a7298207cc05c80f880170814005801d03c6070c10f802f006302446818d0d2986022c6688c9f12ca07bc01a80911a06343467394c31b8633444e7897d0609) (q (ReplayFast.packedGroup 4 0x1c00080130a56158400c8c8b000e002c01e81c50052004442040198016070c00c800910820094001803d00020fcc3d88091004e340495689dd0d623bea013c00300161ec401e810d071201944fa81a0804b000c3d88c6f1a060e2408640198a56070c04882350046003401c8d3318de042c04581b7194e111c02a82b71981004e00082e100321f7c009803d00124f3c00e8f3702e6001415c8161017e032c04b83f7036a04da002c00305c2007479b8001038600f411a87df000a3bec11b804c800b000c79b93cf0e32003404880230d621d444c689952492496415b8005269e18f4013401d800200f49e7880b031606dc2aa90f10842499415f401980260b8400e8091001208d40038025007a320c64481c5192a006464082b7002a31ea00cc003000e00040ca833f191600648d74025820202cc85a401d8026024400e8009000e1c641008c890e5231f200ec003000e02443ed87d72a0e320a009c2e10026001c00188250122322401882f10e4a1f5c15b87472415004e001800b003a00040078421104a070c3ef8091007a007c42080250fae1f4c3ed802d0e4a004c8fe920902ce4dbc9bc82f2805b00f40c58d0118da33b41e882df005a23ec69994c719ad00960058825108200f4048818b24161c946368ced05be00b4699814f19ae) (ReplayFast.packedGroup 3 0x5438683f702c5006e003800325b60244680823500460034699819513e608646768cd70756225c65f40178006001c6528d010026070c63680171a7a08d400487b1075e1ecc17080c719da175416f8d32802b002c00180070002002442081f90e1a0b8400d87df0195004e0f18024800f001c6418007002600a41028015000202cc080824b0022012a00ac2b7000e000c0e28013007a00a46448027192a0e2c0488c7b0dea005464083a9067e0f2ca8788fb11fe322c92492a9004208c2013c2350027000c009803d0122002411180268027001c0488013056e0bc2013c19f0061009600891f88027040401540118006))) (q (ReplayFast.packedGroup 2 0x4b6c0058091002a004c000801106ca00241e3823505d2008c006800f05c200e400c81ab0eda02c48fb87a30cf203da007c007002a0044009800900021f7c00e80cb02c2025c06a40098006001c048801100121ec439282e123ea1f7c00f800e802b001c00580011a02005c0e18c6d0712078c1b2801b1082) (q (ReplayFast.packedGroup 1 0x81400380030026005400081e3038600447cd82b900120f0c0ad8005046a0ba40db852b0bf6006400690ab01d209dc8ee84bb01cd00060f180070006) (ReplayFast.packedGroup 0 0x7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39787 : (runProg 6 (evenMask 217) (s39787,get4 s39787 0) p39787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h64 h72 h76 h80 h84 h88 h103 h120 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3105,Z6843,(R u1 Z3 1)⟩,⟨Z934,(R Z4024 u72 72),(R (R Z7806 u40 40) u123 123),Z934⟩,⟨Z1759,(R (R Z4760 u72 72) u103 103),Z1759,Z1759⟩,⟨(R u45 Z2396 45),(R Z5577 u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3392,Z7102,(R u65 Z128 65)⟩,⟨(R u88 Z1136 88),(R (R Z4120 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1917 109),(R (R Z4925 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2554 113),Z5788,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3618,Z7321,(R (R Z350 u72 72) u103 103)⟩,⟨Z1355,Z4430,Z1355,Z1355⟩,⟨Z2156,(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),Z2156,Z2156⟩,⟨Z2768,(R Z6164 u123 123),Z2768,Z2768⟩⟩,⟨⟨(R Z563 u76 76),Z3817,(R Z7605 u40 40),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),(R Z4628 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2271,Z5173,Z2271,Z2271⟩,⟨Z2975,Z6548,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3202,Z6866,(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4056 u12 12) u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1800,(R (R Z4818 u72 72) u103 103),Z1800,Z1800⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5645,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3454,Z7138,(R u1 Z207 1)⟩,⟨(R u88 Z1177 88),(R Z4210 u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1962,(R (R Z4956 u12 12) u76 76),Z1962,Z1962⟩,⟨(R u49 Z2591 49),(R Z5830 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3672,Z7353,(R u65 Z446 65)⟩,⟨Z1383,Z4490,Z1383,Z1383⟩,⟨Z2184,(R (R Z5020 u12 12) u76 76),Z2184,Z2184⟩,⟨Z2793,Z6252,Z2793,Z2793⟩⟩,⟨⟨(R u80 Z710 80),Z3848,Z7702,(R u80 Z710 80)⟩,⟨(R u93 Z1535 93),Z4656,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2300 45),(R Z5269 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,(R Z6604 u40 40),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R (R Z7014 u40 40) u123 123),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z4082 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1833,(R (R Z4856 u72 72) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z5696,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z269,Z3503,(R Z7165 u123 123),Z269⟩,⟨(R u29 Z1266 29),Z4250,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1995,(R (R Z4972 u12 12) u76 76),Z1995,Z1995⟩,⟨(R Z2654 u20 20),Z5996,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z495,Z3725,(R (R Z7375 u40 40) u123 123),Z495⟩,⟨Z1426,(R (R Z4538 u96 96) u120 120),Z1426,Z1426⟩,⟨Z2217,(R (R Z5036 u12 12) u76 76),Z2217,Z2217⟩,⟨(R (R Z2834 u103 103) u120 120),Z6384,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z776,Z3875,Z7738,Z776⟩,⟨(R u93 Z1592 93),(R Z4694 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2325 109),(R Z5457 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3017,(R Z6668 u123 123),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3331,Z7063,(R u1 Z90 1)⟩,⟨Z1105,(R (R Z4102 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1859,(R (R Z4907 u12 12) u76 76),Z1859,Z1859⟩,⟨Z2522,(R Z5737 u96 96),Z2522,Z2522⟩⟩,⟨⟨Z303,Z3574,(R Z7266 u40 40),Z303⟩,⟨Z1332,Z4366,Z1332,Z1332⟩,⟨(R u45 Z2089 45),(R (R Z4988 u12 12) u76 76),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2720 113),Z6074,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3761,Z7532,(R Z533 u12 12)⟩,⟨(R u29 Z1476 29),Z4600,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2245,(R (R (R Z5052 u12 12) u76 76) u120 120),Z2245,Z2245⟩,⟨(R Z2942 u123 123),Z6500,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z883,Z3970,(R Z7771 u40 40),Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2358 109),(R Z5535 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3068,(R Z6771 u40 40),Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3141 93) 109),Z6850,(R u1 Z9 1)⟩,⟨(R Z959 u20 20),(R (R Z4035 u72 72) u120 120),(R Z7812 u40 40),(R Z959 u20 20)⟩,⟨Z1763,(R Z4770 u72 72),Z1763,Z1763⟩,⟨(R u109 Z2409 109),Z5592,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z141,Z3399,Z7119,Z141⟩,⟨Z1146,Z4155,Z1146,Z1146⟩,⟨Z1942,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1942,Z1942⟩,⟨(R u113 Z2558 113),Z5797,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3633,Z7325,(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1359,Z4444,Z1359,Z1359⟩,⟨Z2164,(R (R (R (R Z5008 u12 12) u76 76) u96 96) u120 120),Z2164,Z2164⟩,⟨Z2778,Z6192,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3823,(R Z7609 u40 40),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z4634 u103 103) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2279,Z5185,Z2279,Z2279⟩,⟨Z2982,(R Z6570 u40 40),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3232 u64 64),(R Z6876 u123 123),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4066 u12 12) u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1813 u103 103),(R Z4824 u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2476 80),Z5666,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R Z7143 u123 123),(R u65 Z232 65)⟩,⟨(R u88 Z1181 88),(R Z4222 u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1968,(R (R Z4960 u12 12) u76 76),Z1968,Z1968⟩,⟨(R u113 Z2613 113),(R Z5865 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3680,Z7357,Z459⟩,⟨Z1392,(R Z4499 u120 120),Z1392,Z1392⟩,⟨Z2188,(R (R Z5024 u12 12) u76 76),Z2188,Z2188⟩,⟨Z2797,Z6276,Z2797,Z2797⟩⟩,⟨⟨Z724,Z3854,(R Z7707 u40 40),Z724⟩,⟨(R u29 Z1554 29),Z4662,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2306 45),(R Z5286 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2998,(R Z6616 u40 40),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z7044,(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),(R (R Z4088 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,(R Z4865 u72 72),Z1846,Z1846⟩,⟨(R u113 Z2509 113),(R (R Z5717 u96 96) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z282,Z3528,Z7177,Z282⟩,⟨(R u93 Z1292 93),Z4334,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2000 u40 40),(R (R Z4976 u12 12) u76 76),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2668,Z6002,Z2668,Z2668⟩⟩,⟨⟨Z505,Z3732,(R Z7381 u123 123),Z505⟩,⟨Z1443,(R Z4550 u96 96),Z1443,Z1443⟩,⟨Z2224,(R (R Z5040 u12 12) u76 76),Z2224,Z2224⟩,⟨(R (R Z2838 u103 103) u120 120),Z6408,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z3879,(R Z7743 u40 40),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4703,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2330 45),Z5471,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3021,(R Z6682 u123 123),Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,Z7084,(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z4106 u12 12) u76 76) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1865,(R (R Z4911 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u49 Z2526 49),(R (R Z5748 u96 96) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z307,Z3582,(R (R Z7270 u40 40) u123 123),Z307⟩,⟨Z1337,Z4387,Z1337,Z1337⟩,⟨(R u109 Z2116 109),(R (R Z4992 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2737,Z6092,Z2737,Z2737⟩⟩,⟨⟨(R Z537 u12 12),Z3765,(R Z7542 u40 40),(R Z537 u12 12)⟩,⟨(R u93 Z1485 93),(R Z4606 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,(R (R Z5056 u12 12) u76 76),Z2253,Z2253⟩,⟨Z2952,Z6516,Z2952,Z2952⟩⟩,⟨⟨(R Z906 u20 20),(R Z3978 u72 72),Z7779,(R Z906 u20 20)⟩,⟨Z1723,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1723,Z1723⟩,⟨(R u109 Z2362 109),(R Z5543 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3077 u64 64),Z6801,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3158,(R Z6857 u40 40),(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R Z4044 u72 72),Z7819,(R u84 Z968 84)⟩,⟨Z1782,(R (R Z4776 u72 72) u103 103),Z1782,Z1782⟩,⟨(R u109 Z2421 109),Z5611,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3418,Z7125,(R (R Z165 u12 12) u20 20)⟩,⟨Z1165,(R Z4175 u120 120),Z1165,Z1165⟩,⟨(R Z1947 u40 40),(R (R (R Z4933 u12 12) u76 76) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2577 49),(R Z5807 u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3641,Z7329,(R u1 Z408 1)⟩,⟨Z1368,(R Z4454 u120 120),Z1368,Z1368⟩,⟨Z2176,(R (R Z5012 u12 12) u76 76),Z2176,Z2176⟩,⟨(R Z2782 u120 120),Z6212,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z671,Z3830,Z7618,Z671⟩,⟨(R u29 Z1507 29),(R Z4640 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2290 u76 76),Z5216,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2986,Z6578,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3245 128),Z6982,Z35⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4072 u12 12) u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1818,(R Z4835 u72 72),Z1818,Z1818⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5670,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z249,Z3488,(R Z7148 u40 40),Z249⟩,⟨Z1190,Z4234,Z1190,Z1190⟩,⟨Z1973,(R (R Z4964 u12 12) u76 76),Z1973,Z1973⟩,⟨Z2628,Z5964,Z2628,Z2628⟩⟩,⟨⟨Z476,Z3688,Z7365,Z476⟩,⟨(R Z1409 u123 123),(R Z4515 u96 96),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2198,(R (R Z5028 u12 12) u76 76),Z2198,Z2198⟩,⟨Z2804,Z6352,Z2804,Z2804⟩⟩,⟨⟨(R Z747 u16 16),Z3858,Z7715,(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),Z4674,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2315 109),Z5311,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3005,Z6632,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,Z7054,(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R (R Z4094 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R (R Z4880 u72 72) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R Z5724 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3538,Z7182,Z292⟩,⟨Z1307,Z4344,Z1307,Z1307⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z4980 u12 12) u76 76) u96 96),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2675 u120 120),Z6012,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z509 u76 76),Z3738,(R Z7395 u123 123),(R Z509 u76 76)⟩,⟨(R u29 Z1468 29),Z4582,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2237,(R (R Z5044 u12 12) u76 76),Z2237,Z2237⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z6420 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3883,Z7749,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4710 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2334 45),(R Z5499 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3054,(R Z6696 u123 123),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3353,Z7088,(R u1 Z104 1)⟩,⟨(R u88 Z1122 88),(R (R Z4111 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1869,(R (R Z4915 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u49 Z2530 49),(R Z5766 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z316,Z3591,(R Z7285 u123 123),Z316⟩,⟨Z1345,Z4394,Z1345,Z1345⟩,⟨Z2133,(R (R Z4996 u12 12) u76 76),Z2133,Z2133⟩,⟨Z2747,Z6120,Z2747,Z2747⟩⟩,⟨⟨Z555,Z3774,(R Z7580 u40 40),Z555⟩,⟨(R u93 Z1490 93),Z4611,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2263,Z5113,Z2263,Z2263⟩,⟨Z2962,Z6534,Z2962,Z2962⟩⟩,⟨⟨(R u84 Z921 84),(R Z4002 u72 72),(R Z7797 u40 40),(R u84 Z921 84)⟩,⟨Z1736,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1736,Z1736⟩,⟨Z2382,(R Z5551 u103 103),Z2382,Z2382⟩,⟨(R u128 Z3091 128),Z6829,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3182 u64 64),(R (R Z6861 u40 40) u123 123),(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R (R Z4051 u12 12) u76 76),Z7834,(R u84 Z972 84)⟩,⟨Z1788,(R Z4808 u72 72),Z1788,Z1788⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5627 u103 103),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u84 Z183 84),Z3428,Z7130,(R u84 Z183 84)⟩,⟨(R Z1172 u24 24),Z4187,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1956,(R (R Z4952 u12 12) u76 76),Z1956,Z1956⟩,⟨(R u49 Z2587 49),(R Z5818 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z429,Z3649,(R Z7345 u40 40),Z429⟩,⟨Z1376,Z4466,Z1376,Z1376⟩,⟨Z2180,(R (R Z5016 u12 12) u76 76),Z2180,Z2180⟩,⟨Z2787,(R Z6228 u123 123),Z2787,Z2787⟩⟩,⟨⟨(R Z695 u16 16),Z3835,Z7690,(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R Z4648 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2294 u76 76),(R Z5250 u103 103),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2990,(R Z6596 u123 123),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3293 128),(R Z7009 u40 40),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R (R Z4077 u12 12) u76 76) u96 96),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1826,(R Z4847 u72 72),Z1826,Z1826⟩,⟨(R u49 Z2493 49),(R Z5682 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z262,Z3495,Z7153,Z262⟩,⟨(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R Z4239 u120 120),(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120)⟩,⟨Z1989,(R (R (R Z4968 u12 12) u76 76) u96 96),Z1989,Z1989⟩,⟨(R Z2650 u20 20),Z5988,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z481 u12 12),Z3716,(R Z7370 u40 40),(R Z481 u12 12)⟩,⟨Z1413,(R Z4528 u96 96),Z1413,Z1413⟩,⟨Z2210,(R (R (R (R Z5032 u12 12) u76 76) u103 103) u120 120),Z2210,Z2210⟩,⟨Z2810,Z6368,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z756 80),Z3866,Z7734,(R u80 Z756 80)⟩,⟨(R u29 Z1568 29),Z4682,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2320 109),Z5441,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,(R Z6648 u123 123),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,Z7059,(R u65 Z71 65)⟩,⟨Z1091,(R (R Z4098 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1855,(R Z4887 u72 72),Z1855,Z1855⟩,⟨(R u113 Z2517 113),(R (R Z5730 u96 96) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3563,(R Z7219 u40 40),(R Z296 u72 72)⟩,⟨Z1327,(R Z4354 u120 120),Z1327,Z1327⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z4984 u12 12) u76 76),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2708 113),Z6036,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z528,Z3756,Z7522,Z528⟩,⟨(R u29 Z1472 29),(R Z4592 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2241 u123 123),(R (R Z5048 u12 12) u76 76),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z2916,Z6436,Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3899 u12 12) u76 76),Z7760,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4730,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2338 45),Z5522,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3061,(R Z6756 u40 40),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,Z7098,(R u65 Z118 65)⟩,⟨(R u88 Z1132 88),(R (R Z4116 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 Z1885 45),(R (R Z4920 u12 12) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2550 113),Z5778,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z343,Z3614,Z7311,Z343⟩,⟨Z1350,(R Z4407 u120 120),Z1350,Z1350⟩,⟨Z2150,(R (R Z5000 u12 12) u76 76),Z2150,Z2150⟩,⟨Z2751,Z6136,Z2751,Z2751⟩⟩,⟨⟨(R Z559 u76 76),Z3799,Z7590,(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),Z4620,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2267 u12 12),Z5155,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2969,Z6541,Z2969,Z2969⟩⟩,⟨⟨(R u84 Z925 84),(R Z4015 u72 72),(R (R Z7801 u40 40) u123 123),(R u84 Z925 84)⟩,⟨Z1753,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1753,Z1753⟩,⟨(R u45 Z2386 45),Z5558,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3096 128),Z6839,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 (R u29 Z3115 29) 45),Z6845,(R u1 Z5 1)⟩,⟨Z936,(R Z4026 u72 72),(R Z7808 u40 40),Z936⟩,⟨Z1760,(R Z4761 u72 72),Z1760,Z1760⟩,⟨(R u45 Z2397 45),Z5578,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3393,Z7103,(R u65 Z129 65)⟩,⟨(R u88 Z1137 88),Z4130,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1920 u103 103),(R (R (R Z4926 u12 12) u76 76) u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2555 113),(R Z5790 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3619,Z7322,(R (R Z351 u72 72) u103 103)⟩,⟨Z1356,Z4434,Z1356,Z1356⟩,⟨Z2157,(R (R (R Z5005 u12 12) u76 76) u96 96),Z2157,Z2157⟩,⟨Z2769,Z6172,Z2769,Z2769⟩⟩,⟨⟨Z564,Z3818,(R Z7606 u40 40),Z564⟩,⟨Z1500,(R Z4630 u103 103),Z1500,Z1500⟩,⟨Z2273,(R Z5174 u120 120),Z2273,Z2273⟩,⟨Z2976,Z6552,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3209,(R Z6867 u123 123),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R (R Z4062 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1801,(R Z4820 u72 72),Z1801,Z1801⟩,⟨(R u128 Z2469 128),(R Z5648 u120 120),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3455,Z7139,(R u65 Z221 65)⟩,⟨(R u88 Z1178 88),(R Z4211 u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1963,(R (R Z4957 u12 12) u76 76),Z1963,Z1963⟩,⟨(R u113 Z2602 113),(R Z5843 u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3675,(R Z7354 u40 40),(R u65 Z447 65)⟩,⟨Z1384,Z4494,Z1384,Z1384⟩,⟨Z2185,(R (R (R Z5021 u12 12) u76 76) u103 103),Z2185,Z2185⟩,⟨Z2794,Z6260,Z2794,Z2794⟩⟩,⟨⟨(R u80 Z712 80),Z3849,(R Z7703 u123 123),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),(R Z4658 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2301 45),Z5275,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2995,(R Z6606 u40 40),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R Z3313 u96 96) 128),Z7017,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R (R Z4083 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z4857 u72 72) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2506 113),(R Z5698 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z270,Z3505,(R Z7168 u123 123),Z270⟩,⟨(R u93 Z1281 93),Z4251,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,(R (R Z4973 u12 12) u76 76),Z1996,Z1996⟩,⟨Z2662,(R Z5998 u40 40),Z2662,Z2662⟩⟩,⟨⟨Z502,Z3726,Z7377,Z502⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4539 u96 96) u120 120),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2219,(R (R Z5037 u12 12) u76 76),Z2219,Z2219⟩,⟨(R Z2835 u120 120),Z6388,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z807 80),Z3876,(R Z7739 u123 123),(R u80 Z807 80)⟩,⟨(R u93 Z1593 93),(R Z4695 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2326 109),(R Z5459 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3018,Z6676,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3333,Z7064,(R u1 Z91 1)⟩,⟨Z1112,(R (R Z4103 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1860,(R (R Z4908 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2523 49),(R (R Z5743 u96 96) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z304,Z3575,(R Z7267 u40 40),Z304⟩,⟨Z1333,Z4374,Z1333,Z1333⟩,⟨(R u45 Z2090 45),(R (R Z4989 u12 12) u76 76),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2731,Z6076,Z2731,Z2731⟩⟩,⟨⟨(R Z534 u12 12),Z3762,(R Z7539 u40 40),(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),Z4602,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2247,(R (R (R Z5053 u12 12) u76 76) u120 120),Z2247,Z2247⟩,⟨Z2946,(R Z6504 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z900,(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z7773 u40 40),Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2359 109),(R Z5537 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3072,Z6774,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u109 (R u93 Z3147 93) 109),Z6851,(R u1 Z10 1)⟩,⟨(R Z960 u20 20),(R Z4038 u72 72),(R (R Z7813 u40 40) u123 123),(R Z960 u20 20)⟩,⟨Z1765,(R Z4771 u72 72),Z1765,Z1765⟩,⟨(R u109 Z2411 109),Z5595,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z148,Z3405,(R Z7120 u40 40),Z148⟩,⟨Z1148,(R Z4158 u103 103),Z1148,Z1148⟩,⟨Z1943,(R (R Z4930 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2574,Z5800,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3635,Z7326,(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1360,Z4446,Z1360,Z1360⟩,⟨Z2170,(R (R (R Z5009 u12 12) u76 76) u96 96),Z2170,Z2170⟩,⟨Z2779,Z6196,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3826,(R (R Z7610 u40 40) u123 123),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z4635 u103 103) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2280,(R Z5189 u120 120),Z2280,Z2280⟩,⟨Z2983,(R Z6572 u40 40),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3233 u64 64),(R Z6909 u40 40),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4067 u12 12) u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1814 u103 103),(R Z4825 u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5667,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3462,(R Z7145 u40 40),(R u65 Z233 65)⟩,⟨(R u88 Z1182 88),(R Z4223 u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1969,(R (R Z4961 u12 12) u76 76),Z1969,Z1969⟩,⟨(R u113 Z2614 113),Z5938,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,Z3682,(R Z7360 u123 123),Z465⟩,⟨Z1394,Z4502,Z1394,Z1394⟩,⟨Z2189,(R (R (R Z5025 u12 12) u76 76) u120 120),Z2189,Z2189⟩,⟨Z2801,Z6280,Z2801,Z2801⟩⟩,⟨⟨Z743,Z3855,(R Z7708 u40 40),Z743⟩,⟨(R u29 Z1555 29),Z4668,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2312 45),(R Z5289 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3000,(R Z6620 u40 40),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R Z7045 u40 40),(R u65 Z64 65)⟩,⟨Z1065,(R (R (R Z4090 u12 12) u76 76) u103 103),Z1065,Z1065⟩,⟨Z1847,(R Z4866 u72 72),Z1847,Z1847⟩,⟨(R u113 Z2510 113),(R Z5720 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3531,Z7178,Z283⟩,⟨(R u93 Z1293 93),Z4335,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2001 u40 40),(R (R Z4977 u12 12) u76 76),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u84 Z2669 84),Z6003,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3733,Z7383,(R Z506 u76 76)⟩,⟨(R u84 Z1448 84),(R Z4559 u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2230,(R (R Z5041 u12 12) u76 76),Z2230,Z2230⟩,⟨Z2841,Z6412,Z2841,Z2841⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z3880,(R Z7745 u40 40),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4704,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2331 45),Z5472,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,(R Z6683 u123 123),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3341,Z7085,(R u1 Z101 1)⟩,⟨(R Z1118 u24 24),(R (R (R Z4107 u12 12) u76 76) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1866,(R (R Z4912 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R Z5753 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z308,Z3585,Z7273,Z308⟩,⟨Z1341,Z4388,Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R (R Z4993 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2742,(R Z6096 u123 123),Z2742,Z2742⟩⟩,⟨⟨Z550,Z3767,(R Z7543 u40 40),Z550⟩,⟨(R u93 Z1486 93),(R Z4607 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2254,Z5102,Z2254,Z2254⟩,⟨Z2953,Z6520,Z2953,Z2953⟩⟩,⟨⟨(R Z907 u20 20),(R Z3982 u72 72),(R Z7780 u123 123),(R Z907 u20 20)⟩,⟨Z1733,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1733,Z1733⟩,⟨(R u109 Z2363 109),Z5545,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3078 u64 64),Z6809,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3179 u64 64),(R Z6858 u40 40),(R u65 Z19 65)⟩,⟨(R u84 Z969 84),(R Z4046 u72 72),Z7820,(R u84 Z969 84)⟩,⟨Z1783,(R Z4781 u72 72),Z1783,Z1783⟩,⟨(R u109 Z2424 109),Z5614,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3420,(R Z7126 u123 123),(R (R Z166 u12 12) u20 20)⟩,⟨Z1167,Z4180,Z1167,Z1167⟩,⟨(R Z1948 u40 40),(R (R Z4934 u12 12) u76 76),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2578 49),Z5808,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3642,(R Z7330 u123 123),(R u1 Z414 1)⟩,⟨Z1369,(R Z4455 u120 120),Z1369,Z1369⟩,⟨Z2177,(R (R (R Z5013 u12 12) u76 76) u103 103),Z2177,Z2177⟩,⟨(R Z2783 u120 120),Z6216,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z688,Z3831,(R Z7625 u123 123),Z688⟩,⟨(R u29 Z1508 29),(R Z4642 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2291 u76 76),Z5219,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2987,Z6580,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3246 128),(R Z6984 u40 40),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4074 u12 12) u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1820,(R Z4836 u72 72),Z1820,Z1820⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5675,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z257,Z3489,(R Z7149 u40 40),Z257⟩,⟨Z1193,Z4235,Z1193,Z1193⟩,⟨Z1974,(R (R Z4965 u12 12) u76 76),Z1974,Z1974⟩,⟨Z2633,Z5968,Z2633,Z2633⟩⟩,⟨⟨Z478,Z3708,Z7366,Z478⟩,⟨(R Z1410 u123 123),(R (R Z4522 u96 96) u103 103),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2199,(R (R (R Z5029 u12 12) u76 76) u103 103),Z2199,Z2199⟩,⟨Z2806,Z6360,Z2806,Z2806⟩⟩,⟨⟨(R Z748 u16 16),Z3860,(R Z7716 u123 123),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z4675,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2316 109),(R Z5423 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3006,Z6636,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,Z7055,(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R (R Z4095 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R (R Z4881 u72 72) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2514 113),(R (R Z5725 u96 96) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z293,Z3540,Z7184,Z293⟩,⟨Z1321,Z4346,Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z4981 u12 12) u76 76),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2681,Z6016,Z2681,Z2681⟩⟩,⟨⟨(R Z511 u76 76),Z3739,Z7490,(R Z511 u76 76)⟩,⟨(R u29 Z1469 29),Z4583,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2238 u123 123),(R (R Z5045 u12 12) u76 76),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6424,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3884,Z7751,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4711 u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),Z5500,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3055,(R Z6704 u123 123),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3355,Z7089,(R u65 Z115 65)⟩,⟨(R u88 Z1124 88),(R (R Z4112 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1870,(R (R (R Z4917 u12 12) u76 76) u120 120),Z1870,Z1870⟩,⟨(R u49 Z2531 49),(R Z5767 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z320,Z3593,Z7307,Z320⟩,⟨Z1346,Z4396,Z1346,Z1346⟩,⟨Z2136,(R (R Z4997 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2748,Z6128,Z2748,Z2748⟩⟩,⟨⟨Z556,Z3793,Z7583,Z556⟩,⟨(R u93 Z1491 93),Z4615,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2264 u12 12),Z5114,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2964,Z6536,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4006 u72 72) u96 96),(R Z7798 u40 40),(R u84 Z922 84)⟩,⟨Z1749,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1749,Z1749⟩,⟨(R u45 Z2383 45),Z5552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3092,Z6830,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3183,Z6863,(R u65 Z23 65)⟩,⟨Z979,(R (R Z4052 u12 12) u76 76),(R Z7835 u123 123),Z979⟩,⟨Z1789,(R Z4811 u72 72),Z1789,Z1789⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5629 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3430,Z7131,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1173 u24 24),Z4198,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1957,(R (R Z4953 u12 12) u76 76),Z1957,Z1957⟩,⟨(R u49 Z2588 49),(R Z5822 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,Z7346,(R u65 Z434 65)⟩,⟨Z1378,Z4474,Z1378,Z1378⟩,⟨Z2181,(R (R (R Z5017 u12 12) u76 76) u120 120),Z2181,Z2181⟩,⟨Z2789,Z6240,Z2789,Z2789⟩⟩,⟨⟨Z696,Z3840,Z7694,Z696⟩,⟨(R u93 Z1532 93),Z4652,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),Z5253,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2991,(R Z6601 u40 40),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3296 128),(R Z7010 u40 40),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R (R Z4078 u12 12) u76 76) u96 96),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1827,(R (R Z4849 u72 72) u96 96),Z1827,Z1827⟩,⟨(R u49 Z2494 49),(R (R Z5683 u103 103) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z263,Z3496,Z7154,Z263⟩,⟨Z1254,Z4244,Z1254,Z1254⟩,⟨Z1990,(R (R Z4969 u12 12) u76 76),Z1990,Z1990⟩,⟨(R Z2651 u20 20),Z5990,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z483 u12 12),Z3718,(R Z7371 u40 40),(R Z483 u12 12)⟩,⟨Z1414,(R Z4532 u96 96),Z1414,Z1414⟩,⟨Z2211,(R (R (R Z5033 u12 12) u76 76) u103 103),Z2211,Z2211⟩,⟨Z2813,(R Z6370 u40 40),Z2813,Z2813⟩⟩,⟨⟨(R u80 Z757 80),Z3868,Z7735,(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),Z4686,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2322 109),(R Z5446 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3012,Z6656,Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z87,Z3326,(R Z7060 u40 40),Z87⟩,⟨Z1095,(R (R Z4099 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1856,(R Z4901 u72 72),Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R (R Z5731 u96 96) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3564,(R Z7240 u40 40),(R Z297 u72 72)⟩,⟨Z1328,(R Z4356 u120 120),Z1328,Z1328⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z4985 u12 12) u76 76),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2713 113),Z6052,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z530,Z3758,(R Z7523 u40 40),Z530⟩,⟨(R u29 Z1473 29),Z4595,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,(R (R Z5049 u12 12) u76 76),Z2242,Z2242⟩,⟨(R u113 Z2927 113),Z6440,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3942 u103 103),(R Z7761 u123 123),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2339 45),Z5523,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3062,Z6759,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,(R Z7099 u40 40),(R u65 Z125 65)⟩,⟨(R u88 Z1133 88),(R (R Z4117 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1894,(R (R Z4922 u12 12) u76 76),Z1894,Z1894⟩,⟨(R u113 Z2551 113),(R Z5784 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3615,(R Z7312 u40 40),(R Z347 u72 72)⟩,⟨Z1352,Z4414,Z1352,Z1352⟩,⟨Z2151,(R (R Z5001 u12 12) u76 76),Z2151,Z2151⟩,⟨Z2754,(R Z6138 u40 40),Z2754,Z2754⟩⟩,⟨⟨(R Z560 u76 76),Z3800,Z7592,(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),(R Z4624 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2268 u12 12),Z5158,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2970,Z6542,Z2970,Z2970⟩⟩,⟨⟨Z926,(R Z4016 u72 72),(R Z7803 u40 40),Z926⟩,⟨Z1754,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1754,Z1754⟩,⟨(R u45 Z2393 45),(R Z5563 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3097 128),(R Z6840 u40 40),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u45 (R u29 Z3121 29) 45),(R Z6848 u40 40),(R u1 Z7 1)⟩,⟨(R Z957 u20 20),(R Z4030 u72 72),(R Z7809 u40 40),(R Z957 u20 20)⟩,⟨Z1761,(R Z4765 u72 72),Z1761,Z1761⟩,⟨(R u45 Z2398 45),Z5588,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3395,(R Z7105 u123 123),(R u65 Z130 65)⟩,⟨Z1139,Z4134,Z1139,Z1139⟩,⟨Z1924,(R (R Z4927 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2556 113),(R (R Z5792 u103 103) u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3620,Z7323,(R Z352 u103 103)⟩,⟨Z1357,Z4435,Z1357,Z1357⟩,⟨Z2158,(R (R (R Z5006 u12 12) u76 76) u96 96),Z2158,Z2158⟩,⟨Z2770,Z6180,Z2770,Z2770⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3820,(R Z7607 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R Z4631 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2274,Z5176,Z2274,Z2274⟩,⟨Z2978,Z6556,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,Z6869,(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),(R (R Z4063 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1811,(R (R Z4822 u72 72) u120 120),Z1811,Z1811⟩,⟨(R u80 Z2470 80),(R (R Z5655 u96 96) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3456,Z7140,(R u65 Z226 65)⟩,⟨(R u88 Z1179 88),Z4218,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1966,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1966,Z1966⟩,⟨(R u113 Z2604 113),(R Z5863 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3677,Z7355,(R u65 Z452 65)⟩,⟨Z1386,Z4496,Z1386,Z1386⟩,⟨Z2186,(R (R Z5022 u12 12) u76 76),Z2186,Z2186⟩,⟨Z2795,(R Z6264 u40 40),Z2795,Z2795⟩⟩,⟨⟨(R u80 Z713 80),Z3850,(R Z7705 u40 40),(R u80 Z713 80)⟩,⟨(R Z1552 u96 96),(R Z4659 u120 120),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2303 45),Z5279,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2996,(R Z6608 u40 40),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R Z7029 u123 123),(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),(R (R Z4084 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1838,(R Z4859 u72 72),Z1838,Z1838⟩,⟨(R u113 Z2507 113),(R Z5704 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z272,Z3506,Z7174,Z272⟩,⟨(R u93 Z1286 93),Z4322,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1998 u40 40),(R (R Z4974 u12 12) u76 76),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u84 Z2663 84),(R Z6000 u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z503,Z3729,Z7378,Z503⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z4546 u96 96),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2220,(R (R (R Z5038 u12 12) u76 76) u120 120),Z2220,Z2220⟩,⟨(R (R Z2836 u103 103) u120 120),Z6392,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z3877,(R Z7741 u40 40),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1594 93),(R Z4696 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2328 109),(R Z5465 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3019,Z6680,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3335,(R Z7066 u123 123),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z4104 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1861,(R (R Z4909 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R Z5745 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z305,Z3578,(R Z7268 u40 40),Z305⟩,⟨Z1335,(R Z4378 u96 96),Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R (R Z4990 u12 12) u76 76),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2734,Z6080,Z2734,Z2734⟩⟩,⟨⟨(R Z535 u12 12),Z3763,(R Z7540 u40 40),(R Z535 u12 12)⟩,⟨(R u29 Z1483 29),Z4603,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2248,(R (R Z5054 u12 12) u76 76),Z2248,Z2248⟩,⟨Z2947,Z6508,Z2947,Z2947⟩⟩,⟨⟨Z901,(R (R (R Z3975 u12 12) u72 72) u76 76),(R (R Z7774 u40 40) u123 123),Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2360 109),(R Z5539 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3074 u64 64),Z6795,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3150 93) 109),Z6853,(R u1 Z11 1)⟩,⟨Z962,(R Z4040 u72 72),(R (R Z7815 u40 40) u123 123),Z962⟩,⟨Z1770,(R Z4772 u72 72),Z1770,Z1770⟩,⟨(R u109 Z2412 109),(R Z5609 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3413,Z7121,(R (R Z162 u12 12) u20 20)⟩,⟨Z1160,(R Z4159 u103 103),Z1160,Z1160⟩,⟨(R Z1945 u40 40),(R (R Z4931 u12 12) u76 76),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2575,Z5801,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3637,Z7327,(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1362,Z4450,Z1362,Z1362⟩,⟨Z2171,(R (R (R Z5010 u12 12) u76 76) u96 96),Z2171,Z2171⟩,⟨Z2780,Z6200,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3827,Z7612,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z4636 u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2282,Z5192,Z2282,Z2282⟩,⟨Z2984,Z6574,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3234 u64 64),Z6948,(R u65 Z32 65)⟩,⟨(R u84 Z1023 84),(R (R Z4070 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1815,(R (R Z4827 u72 72) u96 96),Z1815,Z1815⟩,⟨(R u128 Z2478 128),(R Z5668 u120 120),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z244,Z3464,(R Z7146 u40 40),Z244⟩,⟨(R u88 Z1184 88),(R Z4224 u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1971,(R (R (R Z4962 u12 12) u76 76) u120 120),Z1971,Z1971⟩,⟨(R u113 Z2617 113),Z5942,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,Z3683,(R Z7362 u40 40),Z466⟩,⟨Z1407,Z4506,Z1407,Z1407⟩,⟨Z2191,(R (R Z5026 u12 12) u76 76),Z2191,Z2191⟩,⟨Z2802,Z6284,Z2802,Z2802⟩⟩,⟨⟨(R Z745 u16 16),Z3856,(R Z7709 u40 40),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),Z4670,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2313 109),(R Z5291 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3002,(R (R Z6621 u40 40) u123 123),Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,Z7046,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z4874 u72 72),Z1848,Z1848⟩,⟨(R u113 Z2511 113),(R (R Z5721 u96 96) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3534,(R Z7180 u40 40),Z290⟩,⟨(R u93 Z1299 93),Z4336,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2002 u40 40),(R (R Z4978 u12 12) u76 76),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u84 Z2670 84),Z6004,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z507 u76 76),Z3735,(R Z7386 u123 123),(R Z507 u76 76)⟩,⟨(R u84 Z1454 84),Z4568,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2233,(R (R Z5042 u12 12) u76 76),Z2233,Z2233⟩,⟨(R (R Z2862 u24 24) u64 64),Z6416,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z3881,(R (R Z7746 u40 40) u123 123),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4706,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),Z5476,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3025,(R Z6684 u123 123),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,Z7086,(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z4108 u12 12) u76 76) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1867,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1867,Z1867⟩,⟨(R u49 Z2528 49),(R Z5761 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z309,Z3586,Z7275,Z309⟩,⟨Z1342,(R Z4390 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2743,Z6116,Z2743,Z2743⟩⟩,⟨⟨Z551,Z3769,(R (R Z7544 u40 40) u123 123),Z551⟩,⟨(R u93 Z1488 93),(R Z4608 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2256,(R Z5107 u103 103),Z2256,Z2256⟩,⟨Z2958,Z6524,Z2958,Z2958⟩⟩,⟨⟨Z908,(R Z3990 u72 72),(R Z7789 u123 123),Z908⟩,⟨Z1734,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z1734,Z1734⟩,⟨(R u109 Z2364 109),(R Z5547 u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3089 128),(R Z6810 u40 40),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3180 u64 64),(R Z6859 u40 40),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R Z4047 u72 72),(R Z7825 u123 123),(R u84 Z970 84)⟩,⟨Z1784,(R Z4782 u72 72),Z1784,Z1784⟩,⟨Z2435,Z5615,Z2435,Z2435⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3422,Z7128,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1170 u24 24),Z4183,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1950 u40 40),(R (R Z4935 u12 12) u76 76),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2579 49),Z5809,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3644,Z7343,(R u1 Z415 1)⟩,⟨Z1370,Z4458,Z1370,Z1370⟩,⟨Z2178,(R (R Z5014 u12 12) u76 76),Z2178,Z2178⟩,⟨Z2785,Z6220,Z2785,Z2785⟩⟩,⟨⟨(R Z692 u16 16),Z3832,Z7688,(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R Z4643 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2292 u76 76),Z5229,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2988,Z6584,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3263 u123 123),Z6985,(R u1 Z37 1)⟩,⟨(R u84 Z1030 84),(R (R Z4075 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1821,(R Z4842 u72 72),Z1821,Z1821⟩,⟨(R u49 Z2490 49),(R Z5676 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z258,Z3491,(R (R Z7150 u40 40) u123 123),Z258⟩,⟨Z1200,Z4236,Z1200,Z1200⟩,⟨Z1975,(R (R Z4966 u12 12) u76 76),Z1975,Z1975⟩,⟨Z2639,Z5976,Z2639,Z2639⟩⟩,⟨⟨Z479,Z3710,Z7367,Z479⟩,⟨(R Z1411 u123 123),(R (R Z4523 u96 96) u103 103),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2203,(R (R (R Z5030 u12 12) u76 76) u103 103),Z2203,Z2203⟩,⟨Z2807,Z6364,Z2807,Z2807⟩⟩,⟨⟨Z750,Z3861,(R Z7725 u123 123),Z750⟩,⟨(R u29 Z1566 29),Z4676,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2318 109),Z5436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3008,Z6640,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,Z7057,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R Z4096 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R (R Z4882 u72 72) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R (R Z5727 u96 96) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3542,(R Z7186 u123 123),(R Z294 u72 72)⟩,⟨Z1322,Z4350,Z1322,Z1322⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z4982 u12 12) u76 76),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u49 Z2682 49),Z6020,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3741,(R Z7493 u40 40),Z512⟩,⟨(R u29 Z1470 29),Z4587,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2239 u123 123),(R (R Z5046 u12 12) u76 76),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z2893,Z6428,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3885,(R Z7752 u123 123),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R Z4714 u120 120),Z1659,Z1659⟩,⟨(R u45 Z2336 45),Z5501,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3056,(R Z6723 u40 40),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,Z7096,(R u65 Z116 65)⟩,⟨(R u88 Z1125 88),(R (R Z4114 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1871,(R (R Z4918 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2532 49),Z5776,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z321,Z3594,Z7309,Z321⟩,⟨Z1347,Z4402,Z1347,Z1347⟩,⟨Z2138,(R (R (R Z4998 u12 12) u76 76) u120 120),Z2138,Z2138⟩,⟨Z2749,Z6132,Z2749,Z2749⟩⟩,⟨⟨Z557,Z3794,Z7588,Z557⟩,⟨(R u93 Z1492 93),Z4618,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2265 u12 12),(R Z5130 u103 103),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2965,(R Z6538 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4007 u72 72) u96 96),(R Z7799 u40 40),(R u84 Z923 84)⟩,⟨Z1750,(R (R (R (R Z4747 u12 12) u72 72) u76 76) u120 120),Z1750,Z1750⟩,⟨(R u45 Z2384 45),Z5554,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3094,(R Z6831 u40 40),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3195 128),Z6864,(R u65 Z24 65)⟩,⟨Z980,(R (R Z4054 u12 12) u76 76),(R Z7844 u123 123),Z980⟩,⟨Z1791,(R Z4814 u72 72),Z1791,Z1791⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5630 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z194,Z3451,Z7133,Z194⟩,⟨Z1174,Z4199,Z1174,Z1174⟩,⟨Z1960,(R (R Z4954 u12 12) u76 76),Z1960,Z1960⟩,⟨(R u49 Z2589 49),(R Z5825 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3668,Z7347,(R u65 Z440 65)⟩,⟨Z1380,Z4479,Z1380,Z1380⟩,⟨Z2182,(R (R Z5018 u12 12) u76 76),Z2182,Z2182⟩,⟨Z2790,Z6242,Z2790,Z2790⟩⟩,⟨⟨(R u80 Z708 80),Z3843,(R Z7697 u40 40),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),Z4654,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2298 45),Z5257,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2992,(R Z6602 u40 40),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3302 128),(R Z7012 u40 40),(R u1 Z41 1)⟩,⟨(R u84 Z1035 84),(R (R (R Z4079 u12 12) u76 76) u96 96),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1828,(R (R (R Z4851 u72 72) u96 96) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2497 49),(R Z5684 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,Z3498,(R Z7156 u123 123),Z267⟩,⟨(R u29 Z1255 29),Z4246,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1993,(R (R Z4970 u12 12) u76 76),Z1993,Z1993⟩,⟨(R Z2652 u20 20),Z5992,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z491,Z3719,(R Z7372 u40 40),Z491⟩,⟨Z1417,(R Z4534 u96 96),Z1417,Z1417⟩,⟨Z2212,(R (R (R Z5034 u12 12) u76 76) u103 103),Z2212,Z2212⟩,⟨Z2828,(R Z6372 u40 40),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z758 80),Z3873,Z7736,(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),Z4688,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2323 109),Z5449,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3015,Z6660,Z3015,Z3015⟩⟩⟩,⟨⟨⟨Z88,Z3327,Z7061,Z88⟩,⟨Z1101,(R (R Z4100 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1857,(R (R Z4904 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u113 Z2519 113),(R (R Z5734 u96 96) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3566,Z7245,(R Z299 u72 72)⟩,⟨Z1329,Z4362,Z1329,Z1329⟩,⟨Z2083,(R (R Z4986 u12 12) u76 76),Z2083,Z2083⟩,⟨(R u113 Z2714 113),Z6060,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z531,Z3759,Z7524,Z531⟩,⟨(R u29 Z1474 29),Z4596,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2243,(R (R Z5050 u12 12) u76 76),Z2243,Z2243⟩,⟨(R u113 Z2928 113),(R Z6444 u123 123),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3946,(R Z7769 u40 40),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2356 109),Z5527,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3066,Z6766,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z7100,(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),(R (R Z4118 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),(R (R Z4923 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),(R Z5785 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3616,Z7313,(R (R Z348 u72 72) u103 103)⟩,⟨Z1353,Z4416,Z1353,Z1353⟩,⟨Z2152,(R (R (R Z5002 u12 12) u76 76) u96 96),Z2152,Z2152⟩,⟨Z2757,Z6144,Z2757,Z2757⟩⟩,⟨⟨(R Z561 u76 76),Z3811,(R Z7597 u40 40),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),(R Z4626 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2269,(R (R Z5168 u103 103) u120 120),Z2269,Z2269⟩,⟨Z2972,Z6543,Z2972,Z2972⟩⟩,⟨⟨Z927,(R (R Z4019 u72 72) u103 103),(R Z7804 u40 40),Z927⟩,⟨Z1755,(R Z4756 u72 72),Z1755,Z1755⟩,⟨(R u45 Z2394 45),(R Z5564 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3098,Z6841,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 (R u29 Z3124 29) 45),Z6849,(R u1 Z8 1)⟩,⟨(R Z958 u20 20),(R (R Z4034 u72 72) u120 120),(R (R Z7810 u40 40) u123 123),(R Z958 u20 20)⟩,⟨Z1762,(R Z4766 u72 72),Z1762,Z1762⟩,⟨Z2407,(R Z5590 u103 103),Z2407,Z2407⟩⟩,⟨⟨Z139,Z3397,Z7118,Z139⟩,⟨Z1140,(R Z4146 u96 96),Z1140,Z1140⟩,⟨Z1931,(R (R Z4928 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2557 113),(R Z5795 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3632,(R Z7324 u40 40),Z354⟩,⟨Z1358,Z4442,Z1358,Z1358⟩,⟨Z2159,(R (R (R Z5007 u12 12) u76 76) u96 96),Z2159,Z2159⟩,⟨Z2777,Z6184,Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3821,(R Z7608 u40 40),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R Z4632 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2276,(R Z5183 u120 120),Z2276,Z2276⟩,⟨Z2979,(R Z6564 u123 123),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3231,Z6875,(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4065 u12 12) u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1812 u103 103),(R Z4823 u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5658 u96 96),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3458,Z7141,(R u65 Z227 65)⟩,⟨(R u88 Z1180 88),Z4220,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1967,(R (R Z4959 u12 12) u76 76),Z1967,Z1967⟩,⟨(R u113 Z2605 113),(R Z5864 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3679,Z7356,Z455⟩,⟨Z1389,(R Z4498 u120 120),Z1389,Z1389⟩,⟨Z2187,(R (R Z5023 u12 12) u76 76),Z2187,Z2187⟩,⟨Z2796,Z6272,Z2796,Z2796⟩⟩,⟨⟨Z722,Z3852,(R Z7706 u40 40),Z722⟩,⟨Z1553,(R Z4660 u120 120),Z1553,Z1553⟩,⟨(R u45 Z2305 45),Z5280,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2997,(R Z6612 u40 40),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R (R Z3315 u96 96) u120 120) 128),Z7040,(R u65 Z62 65)⟩,⟨(R u29 Z1056 29),(R (R Z4087 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1845,(R (R Z4860 u72 72) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2508 113),(R Z5716 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3524,Z7175,Z281⟩,⟨(R u93 Z1287 93),(R Z4326 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1999 u40 40),(R (R (R Z4975 u12 12) u76 76) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u84 Z2664 84),Z6001,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z504,Z3730,Z7380,Z504⟩,⟨(R u84 Z1441 84),(R Z4547 u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2222,(R (R Z5039 u12 12) u76 76),Z2222,Z2222⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6396 u123 123),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3878,(R Z7742 u40 40),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1595 93),Z4702,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2329,Z5466,Z2329,Z2329⟩,⟨Z3020,(R Z6681 u123 123),Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3337,Z7082,(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z4105 u12 12) u76 76) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,(R (R (R Z4910 u12 12) u76 76) u96 96),Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z5746 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z306,Z3581,(R Z7269 u40 40),Z306⟩,⟨Z1336,Z4386,Z1336,Z1336⟩,⟨(R u109 Z2115 109),(R (R (R Z4991 u12 12) u76 76) u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2736,Z6084,Z2736,Z2736⟩⟩,⟨⟨(R Z536 u12 12),Z3764,(R Z7541 u40 40),(R Z536 u12 12)⟩,⟨(R u93 Z1484 93),Z4604,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2250,(R (R Z5055 u12 12) u76 76),Z2250,Z2250⟩,⟨Z2949,Z6512,Z2949,Z2949⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7776,(R Z904 u20 20)⟩,⟨Z1712,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),Z1712,Z1712⟩,⟨(R u109 Z2361 109),(R Z5540 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3075 u64 64),(R Z6798 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 (R u93 Z3151 93) 109),(R Z6856 u40 40),(R u1 Z16 1)⟩,⟨(R u84 Z967 84),(R Z4043 u72 72),Z7818,(R u84 Z967 84)⟩,⟨Z1771,(R (R Z4773 u72 72) u96 96),Z1771,Z1771⟩,⟨(R u109 Z2420 109),Z5610,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3417,Z7122,(R Z164 u20 20)⟩,⟨Z1161,Z4170,Z1161,Z1161⟩,⟨(R Z1946 u40 40),(R (R Z4932 u12 12) u76 76),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2576 49),Z5806,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3639,Z7328,Z406⟩,⟨Z1367,Z4451,Z1367,Z1367⟩,⟨Z2173,(R (R (R Z5011 u12 12) u76 76) u96 96),Z2173,Z2173⟩,⟨(R Z2781 u120 120),Z6208,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3829,Z7613,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z4638 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2285,Z5212,Z2285,Z2285⟩,⟨Z2985,Z6576,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3235 u64 64),(R Z6951 u40 40),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4071 u12 12) u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1817 u103 103),(R Z4831 u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u80 Z2479 80),Z5669,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z247,Z3465,(R Z7147 u40 40),Z247⟩,⟨Z1187,Z4226,Z1187,Z1187⟩,⟨Z1972,(R (R Z4963 u12 12) u76 76),Z1972,Z1972⟩,⟨(R Z2626 u123 123),Z5960,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z469,Z3684,Z7364,Z469⟩,⟨(R Z1408 u123 123),Z4510,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2197,(R (R Z5027 u12 12) u76 76),Z2197,Z2197⟩,⟨Z2803,(R Z6288 u123 123),Z2803,Z2803⟩⟩,⟨⟨(R Z746 u16 16),Z3857,(R (R Z7710 u40 40) u123 123),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),Z4672,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2314 109),Z5302,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3003,(R (R Z6624 u40 40) u123 123),Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,Z7047,(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,(R (R (R Z4879 u72 72) u103 103) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R Z5723 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3536,Z7181,Z291⟩,⟨Z1304,(R Z4338 u103 103),Z1304,Z1304⟩,⟨Z2067,(R (R Z4979 u12 12) u76 76),Z2067,Z2067⟩,⟨(R u84 Z2674 84),Z6008,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3737,(R Z7390 u123 123),(R Z508 u76 76)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z4574 u120 120),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R Z2236 u123 123),(R (R (R Z5043 u12 12) u76 76) u120 120),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6418 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z830,Z3882,Z7748,Z830⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4708,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2333 45),Z5489,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3052,Z6692,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,(R Z7087 u40 40),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),(R (R Z4110 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1868,(R (R Z4914 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u49 Z2529 49),(R (R Z5764 u103 103) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z310,Z3589,Z7278,Z310⟩,⟨Z1343,(R Z4391 u103 103),Z1343,Z1343⟩,⟨(R u109 Z2128 109),(R (R Z4995 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2745,Z6118,Z2745,Z2745⟩⟩,⟨⟨Z554,Z3773,(R Z7559 u123 123),Z554⟩,⟨(R u93 Z1489 93),Z4610,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2259,(R Z5111 u120 120),Z2259,Z2259⟩,⟨Z2959,(R Z6528 u123 123),Z2959,Z2959⟩⟩,⟨⟨(R u84 Z920 84),(R Z3998 u72 72),(R Z7794 u123 123),(R u84 Z920 84)⟩,⟨Z1735,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2365 109),Z5550,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3090 128),Z6813,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3181 u64 64),(R Z6860 u40 40),(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R (R Z4050 u12 12) u76 76),(R Z7830 u123 123),(R u84 Z971 84)⟩,⟨Z1786,(R Z4803 u72 72),Z1786,Z1786⟩,⟨(R (R Z2456 u40 40) u64 64),Z5616,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3427,(R Z7129 u40 40),(R u84 Z177 84)⟩,⟨(R Z1171 u24 24),Z4186,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1951,(R (R Z4936 u12 12) u76 76),Z1951,Z1951⟩,⟨(R u49 Z2586 49),(R Z5813 u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3647,Z7344,(R u1 Z420 1)⟩,⟨Z1375,Z4464,Z1375,Z1375⟩,⟨Z2179,(R (R Z5015 u12 12) u76 76),Z2179,Z2179⟩,⟨(R Z2786 u120 120),Z6224,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z3833,(R Z7689 u40 40),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),(R Z4646 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2293 u76 76),Z5232,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2989,Z6592,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3291 128),(R Z7001 u40 40),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4076 u12 12) u76 76),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1822,(R Z4846 u72 72),Z1822,Z1822⟩,⟨(R u49 Z2492 49),Z5679,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z261,Z3493,Z7152,Z261⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z4238 u120 120),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1976,(R (R Z4967 u12 12) u76 76),Z1976,Z1976⟩,⟨Z2645,Z5980,Z2645,Z2645⟩⟩,⟨⟨(R Z480 u12 12),Z3715,(R Z7368 u123 123),(R Z480 u12 12)⟩,⟨(R Z1412 u123 123),(R Z4526 u96 96),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2209,(R (R (R Z5031 u12 12) u76 76) u103 103),Z2209,Z2209⟩,⟨Z2809,Z6366,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z755 80),Z3864,(R Z7733 u40 40),(R u80 Z755 80)⟩,⟨(R u29 Z1567 29),(R Z4680 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),Z5438,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3009,Z6644,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,Z7058,(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),(R (R Z4097 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,(R Z4886 u72 72),Z1854,Z1854⟩,⟨(R u113 Z2516 113),(R (R Z5729 u96 96) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3543,(R Z7207 u40 40),(R Z295 u72 72)⟩,⟨Z1323,Z4352,Z1323,Z1323⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z4983 u12 12) u76 76) u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u49 Z2687 49),(R Z6024 u123 123),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z525,Z3750,(R Z7514 u40 40),Z525⟩,⟨(R u29 Z1471 29),(R Z4591 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2240 u123 123),(R (R (R Z5047 u12 12) u76 76) u120 120),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3886,Z7754,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4726,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2337 45),(R Z5521 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3060,(R Z6740 u40 40),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,Z7097,(R u65 Z117 65)⟩,⟨Z1128,(R (R Z4115 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u45 Z1873 45),(R (R Z4919 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2549 113),Z5777,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z3613,Z7310,Z340⟩,⟨Z1349,(R Z4406 u120 120),Z1349,Z1349⟩,⟨Z2144,(R (R Z4999 u12 12) u76 76),Z2144,Z2144⟩,⟨Z2750,Z6134,Z2750,Z2750⟩⟩,⟨⟨Z558,Z3797,(R Z7589 u40 40),Z558⟩,⟨(R u93 Z1493 93),Z4619,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2266 u12 12),(R Z5146 u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2968,(R Z6540 u40 40),Z2968,Z2968⟩⟩,⟨⟨(R u84 Z924 84),(R Z4014 u72 72),(R Z7800 u40 40),(R u84 Z924 84)⟩,⟨Z1751,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1751,Z1751⟩,⟨(R u45 Z2385 45),(R Z5555 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3095 128),Z6832,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3196 128),Z6865,(R u65 Z25 65)⟩,⟨Z988,(R (R Z4055 u12 12) u76 76),(R Z7846 u123 123),Z988⟩,⟨Z1799,(R (R Z4815 u72 72) u96 96),Z1799,Z1799⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5633,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3452,(R Z7137 u40 40),(R u1 Z195 1)⟩,⟨(R u88 Z1175 88),Z4206,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1961,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1961,Z1961⟩,⟨(R u49 Z2590 49),(R Z5829 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3671,(R Z7351 u123 123),(R u65 Z441 65)⟩,⟨Z1382,(R Z4483 u103 103),Z1382,Z1382⟩,⟨Z2183,(R (R Z5019 u12 12) u76 76),Z2183,Z2183⟩,⟨Z2791,Z6244,Z2791,Z2791⟩⟩,⟨⟨(R u80 Z709 80),Z3847,Z7698,(R u80 Z709 80)⟩,⟨(R u93 Z1534 93),Z4655,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2299 45),(R Z5263 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,(R Z6603 u40 40),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R Z3311 u120 120) 128),(R Z7013 u40 40),(R u1 Z42 1)⟩,⟨(R u84 Z1039 84),(R (R (R Z4080 u12 12) u76 76) u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1832,(R (R Z4852 u72 72) u96 96),Z1832,Z1832⟩,⟨(R u49 Z2502 49),Z5693,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z268,Z3500,Z7159,Z268⟩,⟨(R u29 Z1260 29),Z4247,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1994,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1994,Z1994⟩,⟨(R Z2653 u20 20),Z5994,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z492,Z3722,(R Z7373 u40 40),Z492⟩,⟨Z1420,(R Z4535 u96 96),Z1420,Z1420⟩,⟨Z2215,(R (R (R Z5035 u12 12) u76 76) u103 103),Z2215,Z2215⟩,⟨Z2831,Z6376,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z759 80),Z3874,Z7737,(R u80 Z759 80)⟩,⟨(R u93 Z1591 93),Z4692,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2324 109),Z5452,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3016,Z6664,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,Z7062,(R u1 Z89 1)⟩,⟨Z1102,(R (R Z4101 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1858,(R (R Z4906 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2521 113),(R Z5736 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3572,(R Z7265 u40 40),Z300⟩,⟨Z1330,Z4364,Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R (R (R Z4987 u12 12) u76 76) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2719 113),Z6068,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z532,Z3760,(R Z7531 u40 40),Z532⟩,⟨(R u29 Z1475 29),Z4599,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2244,(R (R (R Z5051 u12 12) u76 76) u120 120),Z2244,Z2244⟩,⟨(R u113 Z2939 113),Z6496,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3950,(R Z7770 u40 40),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),(R Z5533 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3067,Z6770,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,Z7101,(R u65 Z127 65)⟩,⟨(R u88 Z1135 88),(R (R Z4119 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1906 109),(R (R Z4924 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),Z5787,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3617,Z7314,(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,Z4422,Z1354,Z1354⟩,⟨Z2153,(R (R (R Z5003 u12 12) u76 76) u96 96),Z2153,Z2153⟩,⟨Z2759,Z6148,Z2759,Z2759⟩⟩,⟨⟨(R Z562 u76 76),Z3813,Z7598,(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),(R Z4627 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2270,(R Z5171 u103 103),Z2270,Z2270⟩,⟨Z2973,Z6544,Z2973,Z2973⟩⟩,⟨⟨Z929,(R Z4022 u72 72),(R Z7805 u40 40),Z929⟩,⟨Z1756,(R (R Z4757 u72 72) u96 96),Z1756,Z1756⟩,⟨(R u45 Z2395 45),Z5567,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3102 u123 123),Z6842,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39787 ok39787)
