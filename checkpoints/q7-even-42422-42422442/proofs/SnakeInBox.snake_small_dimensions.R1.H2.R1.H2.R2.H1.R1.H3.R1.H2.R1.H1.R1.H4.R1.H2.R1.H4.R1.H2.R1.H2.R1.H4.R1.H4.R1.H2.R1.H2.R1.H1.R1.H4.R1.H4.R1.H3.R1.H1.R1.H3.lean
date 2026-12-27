import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s24322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 139654889193596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 7674737322161552801800) (lf 17114325151) (lf 17114325151)) (lf 15369543845)) (node (node (lf 756688309476966532) (lf 3408255) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90673421238057828838834188) (lf 9298113881832055013440) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 8559964871516177481748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2105583)) (node (node (lf 99516339626131) (lf 954855490918711336) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 747682760361295894) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839052823) (lf 8707755005684329529380) (lf 5839052823) (lf 5839052823)) (lf 135256306679992)) (node (node (lf 466969) (lf 139648580960286) (lf 466969) (lf 466969)) (node (lf 499755) (lf 1107994370387132486) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 9003056051943247773766) (lf 14832738461) (lf 14832738461)) (lf 3326211))) (node (node (node (lf 1597575) (lf 3293523) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 9372080980121890029592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 9445795890026731372552) (lf 1728707) (lf 1728707)) (lf 16577781959)) (node (node (lf 42334217805837) (lf 11678277678) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142112669538808283150) (lf 747682759421771784) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449747471) (lf 9002893894868871446548) (lf 7449747471) (lf 7449747471)) (lf 16577880275)) (node (node (lf 1237015) (lf 954875276826345539) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1130512369127571492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 712789) (lf 7674674288259443916838) (lf 712789) (lf 712789)) (lf 9445872513900345131228)) (node (node (lf 1269907) (lf 117659287601196) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 1071986464089030764) (lf 1466523) (lf 1466523)) (lf 17114587351) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 12416524455) (lf 8264925058224903012382) (lf 12416524455) (lf 12416524455)) (node (lf 117661100425350) (lf 9445615748240659480588) (lf 117661100425350) (lf 117661100425350)) (lf 1941613)) (node (node (lf 3154370575) (lf 14362001475) (lf 3154370575) (lf 3154370575)) (node (lf 1417385) (lf 1130537656016338952) (lf 1417385) (lf 1417385)) (node (lf 7718215763) (lf 9445561710542689075222) (lf 7718215763) (lf 7718215763)) (lf 16443416757)) (node (node (lf 118207768879239) (lf 100065759117336) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 1044926383417786406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 9076861025044543668262) (lf 1810635) (lf 1810635)) (lf 2105473)) (node (node (lf 999886538786652302) (lf 116560312827956) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107741) (lf 9002677715489687502856) (lf 8389107741) (lf 8389107741)) (lf 827427) (lf 3260711))) (node (node (node (lf 9597689991) (lf 3211639) (lf 9597689991) (lf 9597689991)) (node (lf 3154485291) (lf 8264925065921484406828) (lf 3154485291) (lf 3154485291)) (node (lf 5436383241) (lf 9445471634152094990350) (lf 5436383241) (lf 5436383241)) (lf 139104127590605)) (node (node (lf 12013723795) (lf 1134996726496591896) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 1130517865209397262) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433429) (lf 9002758795676143108132) (lf 7852433429) (lf 7852433429)) (lf 140204310192311)) (node (node (lf 31337759301653) (lf 116558702215196) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 1130517868833275972) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402717) (lf 9445840952411284226104) (lf 8389402717) (lf 8389402717)) (lf 17249050849)) (node (node (lf 1351843) (lf 138551351017536) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 9445471630853560107016) (lf 8523358271) (lf 8523358271)) (lf 7315726437) (lf 3473717)))) (node (node (node (node (lf 548875) (lf 3547567) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 6641539518842936737816) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806492703664705601592) (lf 9076689871766028861448) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7047274535)) (node (node (lf 92369178402948) (lf 3539327) (lf 92369178402948) (lf 92369178402948)) (node (lf 95119232770189) (lf 9372081002112122585152) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7231862348601457147924) (lf 114912724082885) (lf 114912724082885)) (lf 17248919761)) (node (node (lf 117108525703317) (lf 963864884029186092) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 1130531059885998102) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 8707800041680603316260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1040507)) (node (node (lf 101715094462601) (lf 100066832859176) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 1130531063778312272) (lf 516139) (lf 516139)) (node (lf 794719) (lf 9445795924111591833670) (lf 794719) (lf 794719)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 6641584557038233780252) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167947781) (lf 7231799293808627335180) (lf 5167947781) (lf 5167947781)) (lf 1908841)) (node (node (lf 112710479093899) (lf 12215148598) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594819598) (lf 882790748243132424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920481182422974478) (lf 9445624759837960749076) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 68727329415221)) (node (node (lf 30238650327059) (lf 963886874261880899) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 1130531060825522212) (lf 101717107859607) (lf 101717107859607)) (node (lf 712729) (lf 7305793449980110340134) (lf 712729) (lf 712729)) (lf 9335178535360133824700)) (node (node (lf 85837127663780156267462668) (lf 98967723868206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 1153059509289091182) (lf 2056347) (lf 2056347)) (lf 794719) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 7896026205547059920926) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436399685) (lf 9445624755439914237964) (lf 5436399685) (lf 5436399685)) (lf 13429720636300764741676)) (node (node (lf 783713206178758790) (lf 16912769148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 738675560435449868) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 8707754997987748134934) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 69826975031351)) (node (node (lf 100615985488007) (lf 117657945423896) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 1153059504457252902) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 8560172056890246201400) (lf 1827019) (lf 1827019)) (lf 70926889394241)) (node (node (lf 2080612377) (lf 139650057355316) (lf 2080612377) (lf 2080612377)) (node (lf 16980123837) (lf 7231799291609604079624) (lf 16980123837) (lf 16980123837)) (lf 106994141370981130044981282) (lf 3440941))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 7084369475098456277038) (lf 15772000427) (lf 15772000427)) (node (lf 860241) (lf 9076626824669780443150) (lf 860241) (lf 860241)) (lf 8523735143)) (node (node (lf 29139004497941) (lf 954852741669879836) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 1071941932995690510) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 7674674287159932289060) (lf 117112149942421) (lf 117112149942421)) (lf 16577896681)) (node (node (lf 204823) (lf 139648446742556) (lf 204823) (lf 204823)) (node (lf 12953526455) (lf 1130533261996294212) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 8560226106682844512324) (lf 6241820701) (lf 6241820701)) (lf 141304224555201)) (node (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8707610875103090622472) (lf 4228243487) (lf 4228243487)) (lf 7315693605) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 9371729699350954491928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 9445669789237164769288) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6912794663)) (node (node (lf 13624254603) (lf 10940022812) (lf 13624254603) (lf 13624254603)) (node (lf 15906218149) (lf 9372081019704308629600) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323533) (lf 7231871355800711905300) (lf 130306155323533) (lf 130306155323533)) (lf 2105577)) (node (node (lf 99516339626117) (lf 954862087988478004) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 747687708499165220) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 8707908128071660404772) (lf 122609976533143) (lf 122609976533143)) (lf 2056427)) (node (node (lf 101165338640532) (lf 123156577386536) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548467) (lf 1153059507275825232) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 9445831958406169002064) (lf 8523604055) (lf 8523604055)) (lf 3178773))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 7822239228152575868956) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276964839618) (lf 7674584201973245181964) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1908965)) (node (node (lf 774704907278172292) (lf 12885450816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 936833943771676680) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 7305649325995941199894) (lf 1712209) (lf 1712209)) (lf 16980549875)) (node (node (lf 84023517546408279848181766) (lf 1008923977362178134) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418967) (lf 1153011674963247140) (lf 135801968418967) (lf 135801968418967)) (node (lf 794649) (lf 8560181054193896308774) (lf 794649) (lf 794649)) (lf 115457138711704186634616894)) (node (node (lf 990895282651873428) (lf 116559910174766) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 5534662808028219293704) (lf 4362575917) (lf 4362575917)) (lf 1153045214564942032) (lf 3522847))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 9371900839435329765406) (lf 101716168319113) (lf 101716168319113)) (node (lf 663623) (lf 9445795892225754628108) (lf 663623) (lf 663623)) (lf 139104127639725)) (node (node (lf 95668115988614) (lf 734172511369134104) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308936883) (lf 1071941932861472780) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9076843001849941131286) (lf 16309215443) (lf 16309215443)) (lf 16577880247)) (node (node (lf 7895918115861830975622) (lf 86871887822876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542185) (lf 1044936279022436408) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 8707755016679445807160) (lf 2056403) (lf 2056403)) (lf 141304359002305)) (node (node (lf 6509813785) (lf 117659958689846) (lf 6509813785) (lf 6509813785)) (node (lf 12684992669) (lf 9445408580458776805384) (lf 12684992669) (lf 12684992669)) (lf 1876131) (lf 3359023))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 9298113871936450363438) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 8560172033800502018062) (lf 15772262603) (lf 15772262603)) (lf 17114718439)) (node (node (lf 46732801187861) (lf 810734798842003486) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 1153059502846640142) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364932) (lf 9445561718239270469668) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577798329)) (node (node (lf 1677893641) (lf 98966650126366) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 1130517868967493702) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 9003056050843736145988) (lf 15101305045) (lf 15101305045)) (lf 17248821441)) (node (node (lf 88255274378863047984037892) (lf 123159530176596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 8707691939896383438856) (lf 12953575599) (lf 12953575599)) (lf 16443580645) (lf 3211577)))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 7822284261949826400280) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 9445777875628221857800) (lf 680003) (lf 680003)) (lf 15638257831)) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 698140414741495816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 8560117993903508357140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395)) (node (node (lf 7822230220957885309074) (lf 918839882200670272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 828752501791981604) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 9076861023945032040484) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672121417788)) (node (node (lf 237595) (lf 100067101294636) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 1130534363923857512) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 9445795942803289505896) (lf 8523603999) (lf 8523603999)) (lf 3162391))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 9371702681051725103134) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 9445480640251838119948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726059)) (node (node (lf 918828892453707908) (lf 14228414548) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953444521) (lf 1062934733338279944) (lf 12953444521) (lf 12953444521)) (node (lf 15101206733) (lf 7305658333195195957270) (lf 15101206733) (lf 15101206733)) (lf 16980549845)) (node (node (lf 87421443301511) (lf 92369177608216) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 882796796832153638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 9445669805729839185958) (lf 778267) (lf 778267)) (lf 9445881521099734106302)) (node (node (lf 2080563215) (lf 139649654702126) (lf 2080563215) (lf 2080563215)) (node (lf 4094074909) (lf 7305577260705321746440) (lf 4094074909) (lf 4094074909)) (lf 140752589668560) (lf 3260709))) (node (node (node (lf 2617368583) (lf 3178869) (lf 2617368583) (lf 2617368583)) (node (lf 15637749897) (lf 8264925063722461151272) (lf 15637749897) (lf 15637749897)) (node (lf 581641) (lf 7305649321597894688782) (lf 581641) (lf 581641)) (lf 15906676909)) (node (node (lf 5570207763) (lf 918823944382414872) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 747682759824424974) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 7305658340891777351716) (lf 5704933445) (lf 5704933445)) (lf 16577781975)) (node (node (lf 7896026205551422750854) (lf 98966515908636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511025036863824265240) (lf 1153022668266995739) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956932425629850) (lf 8707908139066776682552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17249067233)) (node (node (lf 6510092317) (lf 112163071557696) (lf 6510092317) (lf 6510092317)) (node (lf 1564735) (lf 7674584199774221926408) (lf 1564735) (lf 1564735)) (lf 1892515) (lf 3522863))) (node (node (node (lf 2751668233) (lf 3506557) (lf 2751668233) (lf 2751668233)) (node (lf 11068316684945203691532) (lf 9371909859828724056118) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162629) (lf 8707908115977032499214) (lf 59928820162629) (lf 59928820162629)) (lf 1958125)) (node (node (lf 83418980840616371656237060) (lf 963857187447791646) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 1062934734143586324) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 9002893903664964468772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248886969)) (node (node (lf 1677893641) (lf 116558836432926) (lf 1677893641) (lf 1677893641)) (node (lf 12953526441) (lf 1130533262130511942) (lf 12953526441) (lf 12953526441)) (node (lf 14832804045) (lf 8560226107782356140102) (lf 14832804045) (lf 14832804045)) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 138552827412566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 8560172030501967134728) (lf 12819292319) (lf 12819292319)) (lf 15906676933) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 6641530511643681980440) (lf 1368103) (lf 1368103)) (node (lf 9371810785588483047582) (lf 8560181037701221892104) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1892455)) (node (node (lf 83572078723204) (lf 3441023) (lf 83572078723204) (lf 83572078723204)) (node (lf 11068532865973856010252) (lf 8265105220901695832128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827885064449117683724) (lf 8781325800401094754324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1958097)) (node (node (lf 117108525670547) (lf 810742495423397932) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 891797948437413910) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 8781541981979301953572) (lf 7986667543) (lf 7986667543)) (lf 140753999036600)) (node (node (lf 3825410057) (lf 94569274638376) (lf 3825410057) (lf 3825410057)) (node (lf 499739) (lf 1130538759688732742) (lf 499739) (lf 499739)) (node (lf 16980353181) (lf 9076843028238220197958) (lf 16980353181) (lf 16980353181)) (lf 3482023))) (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 6346391615862070296604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 9445804897225986129928) (lf 1613893) (lf 1613893)) (lf 16577781927)) (node (node (lf 9887797112474035109892) (lf 11677491246) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11142328850567594852390) (lf 1130494775062216712) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449665551) (lf 9076680871163843870740) (lf 7449665551) (lf 7449665551)) (lf 16577880243)) (node (node (lf 30238650343447) (lf 963882476215304259) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 936838892849070116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167513) (lf 8560118003799113007142) (lf 5839167513) (lf 5839167513)) (lf 9445872513900345131196)) (node (node (lf 1269899) (lf 123156845821996) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 1153059509154873452) (lf 2056371) (lf 2056371)) (lf 14967038111) (lf 3473693))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 11342766217) (lf 6715425577628246376478) (lf 11342766217) (lf 11342766217)) (node (lf 126457193447558) (lf 7674737324360576057356) (lf 126457193447558) (lf 126457193447558)) (lf 68726792478797)) (node (node (lf 9961448981879698046982) (lf 14362894422) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1581229) (lf 1107970729612066824) (lf 1581229) (lf 1581229)) (node (lf 5704933395) (lf 7305793441184017317910) (lf 5704933395) (lf 5704933395)) (lf 139104664330421)) (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 1130531060959739942) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 9445795906519405789222) (lf 2056413) (lf 2056413)) (lf 70927023841377)) (node (node (lf 999903581552459926) (lf 117659824472116) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 9445399573259522048008) (lf 12953559221) (lf 12953559221)) (lf 942183) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 7181017131) (lf 7527082324569524437036) (lf 7181017131) (lf 7181017131)) (node (lf 860229) (lf 7305658328797149446158) (lf 860229) (lf 860229)) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 711654507528044572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1044920335231418382) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9445480653445977653284) (lf 64327135043605) (lf 64327135043605)) (lf 135805189939383)) (node (node (lf 1677910037) (lf 117658213859356) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 1044942876092203076) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 7674737355146901635140) (lf 6510321693) (lf 6510321693)) (lf 17249050817)) (node (node (lf 1368227) (lf 139650862661696) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 6789149491433807593480) (lf 4228309039) (lf 4228309039)) (lf 7852597349) (lf 3506485)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 7895918115857467949080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575609) (lf 9445624753240890982408) (lf 12953575609) (lf 12953575609)) (lf 7986864231)) (node (node (lf 1006739467) (lf 10200834072) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125901) (lf 9372081008709192351820) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 7674584206371291693076) (lf 112713566560397) (lf 112713566560397)) (lf 2105581)) (node (node (lf 99516071190661) (lf 1144008871808360492) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 1062934734277804054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 8781587017975575740452) (lf 135804116164807) (lf 135804116164807)) (lf 2072827)) (node (node (lf 101715094446217) (lf 105564391079976) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 1062963871671484496) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 9445831952908610863174) (lf 8523620447) (lf 8523620447)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 6715371533333206204444) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 7305586270103599759372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1621353597059760168)) (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 1130511267736879112) (lf 11745419407) (lf 11745419407)) (node (lf 12322920488879407054862) (lf 8707908119275567382548) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 68727329300533)) (node (node (lf 47832447049751) (lf 1008922877850550356) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 1062939682415673380) (lf 135802102669479) (lf 135802102669479)) (node (lf 794709) (lf 8560172046994641551398) (lf 794709) (lf 794709)) (lf 2089087)) (node (node (lf 103914386137229) (lf 100067235512366) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 1153055653616320539) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 794705) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3260777) (lf 13221666949) (lf 13221666949)) (node (lf 12416524453) (lf 8264961087021922041886) (lf 12416524453) (lf 12416524453)) (node (lf 581701) (lf 8707908114877520871436) (lf 581701) (lf 581701)) (lf 16980484331)) (node (node (lf 86871016292486) (lf 16912449603) (lf 86871016292486) (lf 86871016292486)) (node (lf 3691421747) (lf 1130512367516958732) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 9445624760937472376854) (lf 14430150867) (lf 14430150867)) (lf 13798700558169410289718)) (node (node (lf 118208171532423) (lf 123155503644696) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558569) (lf 882806692436803640) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 9445615772429915291704) (lf 2056415) (lf 2056415)) (lf 17249067261)) (node (node (lf 4362330141) (lf 105565330604086) (lf 4362330141) (lf 4362330141)) (node (lf 12685058221) (lf 7305586267904576503816) (lf 12685058221) (lf 12685058221)) (lf 1892581) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 7896026214343152943150) (lf 11745452171) (lf 11745452171)) (node (lf 663561) (lf 9445561706144642564110) (lf 663561) (lf 663561)) (lf 8523735087)) (node (node (lf 46731190542357) (lf 954848888547205148) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 1130534357884059662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 8560118002699601379364) (lf 134705007206597) (lf 134705007206597)) (lf 16577896633)) (node (node (lf 31337759301641) (lf 92369580261406) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107875993) (lf 1130534361507938372) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369933) (lf 8707800059272789360708) (lf 8389369933) (lf 8389369933)) (lf 2105569)) (node (node (lf 29140078370853) (lf 138552156323916) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 9002758780282980319240) (lf 8523341871) (lf 8523341871)) (lf 7852564517) (lf 3473719)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 7822230218754297856024) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 8707908112678497615880) (lf 565315) (lf 565315)) (lf 16040927463)) (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (node (lf 12684992653) (lf 1130480481410842632) (lf 12684992653) (lf 12684992653)) (node (lf 121509793800333) (lf 8560036929110215540756) (lf 121509793800333) (lf 121509793800333)) (lf 1908945)) (node (node (lf 117108525670533) (lf 963869282075697204) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 747687706351681572) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 9003056033251550101540) (lf 135804116066455) (lf 135804116066455)) (lf 2072701)) (node (node (lf 828746454143238280) (lf 139649252048936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 1062977065811017832) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 8781713156148537688168) (lf 6376054815) (lf 6376054815)) (lf 3195157))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 6715371534432717832222) (lf 57727112241161) (lf 57727112241161)) (node (lf 954875284410613892) (lf 8560027917512914272268) (lf 954875284410613892) (lf 954875284410613892)) (lf 1908905)) (node (node (lf 918820095354028164) (lf 13087801408) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 1130517864806744072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663629) (lf 7674584207470803320854) (lf 663629) (lf 663629)) (lf 16443662549)) (node (node (lf 87421443301523) (lf 1144031961552699459) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 1153059504323035172) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549291054145634328) (lf 8707755006783841157158) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 115457138711704186097745982)) (node (node (lf 990895282651873420) (lf 117659421818926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 5534689829625983565832) (lf 4362575901) (lf 4362575901)) (lf 123709958095056) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 9371954882630858309662) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047094343) (lf 5534689832924518449166) (lf 7047094343) (lf 7047094343)) (lf 130307900154029)) (node (node (lf 783713206178758790) (lf 711652308504789016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 1153059502712422412) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 9076861016248450646038) (lf 14430134419) (lf 14430134419)) (lf 17114783975)) (node (node (lf 7896026205551489900690) (lf 92369446043676) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 1130531062167699512) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 9445624779629170049080) (lf 1728667) (lf 1728667)) (lf 2105599)) (node (node (lf 6510092319) (lf 123157516910646) (lf 6510092319) (lf 6510092319)) (node (lf 16980091053) (lf 6125057697579801018376) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3408175))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 7896026217641687826484) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 8560181040999756775438) (lf 13758980235) (lf 13758980235)) (lf 16040911023)) (node (node (lf 83418980732527781374738436) (lf 864777994370547742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593222676) (lf 738675560972320788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 990909030104334484) (lf 7305793448880598712356) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248985321)) (node (node (lf 3825410069) (lf 100066161770526) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 1044943975603830854) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 9076843027138708570180) (lf 15101305037) (lf 15101305037)) (lf 3162371)) (node (node (lf 88255274414891845003001860) (lf 138552693194836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 9445561702846107680776) (lf 12953575583) (lf 12953575583)) (lf 15638241477) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 7896071238244798824472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 8781713103371979554824) (lf 1614019) (lf 1614019)) (lf 16577847527)) (node (node (lf 42333143932939) (lf 11544059948) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 1130485978969063432) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 7305793440084505690132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852679251)) (node (node (lf 7822230218758660702340) (lf 954868679756505152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633258007) (lf 1130504672546062372) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108003719927611542) (lf 9445795905419894161444) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852565098911132447113276)) (node (node (lf 253979) (lf 105564659515436) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 1130537662458789992) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 9076870070726705397868) (lf 15101321431) (lf 15101321431)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 7084324430306089467934) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 7231952416195958210572) (lf 1630279) (lf 1630279)) (lf 16040943819)) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 1433769) (lf 1130533257969762312) (lf 1433769) (lf 1433769)) (node (lf 15034097868) (lf 8560036930209727168534) (lf 15034097868) (lf 15034097868)) (lf 16980549813)) (node (node (lf 100615985504407) (lf 94568200896536) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 891803996086911014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 8707908129171172032550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230)) (node (node (lf 86441664369572064459407374) (lf 100067638165556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 7674512142180183867400) (lf 8389107765) (lf 8389107765)) (lf 140752589652176) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3195253) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 6715425583125804515368) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047012361) (lf 7674584203072756809742) (lf 7047012361) (lf 7047012361)) (lf 16980484301)) (node (node (lf 10134659219) (lf 954852741401444376) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 828747553117241358) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 7674593222366639472676) (lf 64327135158293) (lf 64327135158293)) (lf 16577781943)) (node (node (lf 1253401) (lf 100066027552796) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617518104) (lf 1153059505665212472) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810525) (lf 9445777902016500924472) (lf 1810525) (lf 1810525)) (lf 17249067201)) (node (node (lf 6510092313) (lf 116561118134336) (lf 6510092313) (lf 6510092313)) (node (lf 4362592311) (lf 8560027915313891016712) (lf 4362592311) (lf 4362592311)) (lf 1925283) (lf 3375413))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532865973856059428) (lf 9372080996614564446262) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 9076861011850404134926) (lf 59928820162573) (lf 59928820162573)) (lf 16040927441)) (node (node (lf 86321931657363) (lf 963877533244899358) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 1071941933398343700) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653250196) (lf 9076680879959936892964) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140753999134952)) (node (node (lf 3825410069) (lf 117658348077086) (lf 3825410069) (lf 3825410069)) (node (lf 12953526425) (lf 1071965573368102982) (lf 12953526425) (lf 12953526425)) (node (lf 16980353237) (lf 8707800060372300988486) (lf 16980353237) (lf 16980353237)) (lf 3260675)) (node (node (lf 8412526040113757855906) (lf 139652339056726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 8707745983091911983112) (lf 17114325175) (lf 17114325175)) (lf 15906676901) (lf 3473723))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 7084252369413516525592) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 8707754990291166740488) (lf 1581121) (lf 1581121)) (lf 7449944167)) (node (node (lf 92368171745412) (lf 3473791) (lf 92368171745412) (lf 92368171745412)) (node (lf 11611234469) (lf 9298167925027583557696) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947084) (lf 6125057704176870785044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906709713)) (node (node (lf 86321931657349) (lf 864785690951942188) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 1130512368188047382) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 9445624768634053771300) (lf 65426781003799) (lf 65426781003799)) (lf 140753864818872)) (node (node (lf 84122774184073) (lf 95668786282536) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007677) (lf 1153059506604736582) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 9445777909713082318918) (lf 1826911) (lf 1826911)) (lf 3514795))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 7526983236581629083676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704884293) (lf 9445831918823750402056) (lf 5704884293) (lf 5704884293)) (lf 15503777959)) (node (node (lf 9887797121270128132100) (lf 12080930868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11142328842320922066958) (lf 828747552714588168) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322920488879407054918) (lf 7674737328758622568468) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 9224480056519836713138)) (node (node (lf 47830836387863) (lf 1135019264605519939) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 1130517866685792292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794711) (lf 8707691956389057855526) (lf 794711) (lf 794711)) (lf 9445872513900345000124)) (node (node (lf 1286173) (lf 138550008840236) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 1108016360619688046) (lf 1400987) (lf 1400987)) (lf 17114587295) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 15637749927) (lf 7084369466302363254814) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 8560181039900245147660) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68726792429645)) (node (node (lf 96217938911371) (lf 15033720928) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581225) (lf 1130538755527983112) (lf 1581225) (lf 1581225)) (node (lf 7718232147) (lf 8560172038198548529174) (lf 7718232147) (lf 7718232147)) (lf 9298262528114529304756)) (node (node (lf 100615985488019) (lf 112160387203096) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 1062940781927301158) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 7305793459875714990136) (lf 1810587) (lf 1810587)) (lf 70927023841345)) (node (node (lf 999903581552459918) (lf 123157382692916) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 6124994647185017716744) (lf 12953559213) (lf 12953559213)) (lf 843843) (lf 3375405))) (node (node (node (lf 11208302727) (lf 3277175) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 9371765739143089799212) (lf 11745468587) (lf 11745468587)) (node (lf 565257) (lf 9445480641351349747726) (lf 565257) (lf 565257)) (lf 1957999)) (node (node (lf 1220629) (lf 864776894858919964) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 1130531059349127182) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 7231952429390097743908) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9372058511608756486326)) (node (node (lf 1677910025) (lf 123155772080156) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719529) (lf 1130531062973005892) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 8560181070686570725444) (lf 6241820749) (lf 6241820749)) (lf 17249050849)) (node (node (lf 1400995) (lf 116561923440716) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 7305658325498614562824) (lf 4228309023) (lf 4228309023)) (lf 7047258149) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3375437) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 6641584554839210524696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 8560226073697495678984) (lf 12953559225) (lf 12953559225)) (lf 7449927719)) (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (node (lf 12684992677) (lf 9298122900026426048596) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323589) (lf 8560027921910960783380) (lf 130306155323589) (lf 130306155323589)) (lf 1941713)) (node (node (lf 117108257235077) (lf 954858784151855150) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 1071941933532561430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 9002947946860493013028) (lf 118211661586583) (lf 118211661586583)) (lf 2089211)) (node (node (lf 828746454143238280) (lf 116559507521576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 1130534362313244752) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 8707908152260916215888) (lf 6510338079) (lf 6510338079)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 7527082315773431414812) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 6789140486433576091660) (lf 125908377247941) (lf 125908377247941)) (lf 1908967)) (node (node (lf 112710479093893) (lf 12885426211) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 891797947497889800) (lf 16040452263) (lf 16040452263)) (node (lf 12322920488879407022094) (lf 9076843000750429503508) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 68727329169461)) (node (node (lf 84022336846697872777953286) (lf 1135023665269669972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 1071946881670430756) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256153) (lf 9002893904764476096550) (lf 6510256153) (lf 6510256153)) (lf 70927023792239)) (node (node (lf 846763051944411276) (lf 105564793733166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 1153059509691744372) (lf 1548349) (lf 1548349)) (lf 1056865) (lf 3473695))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 9297978755151535980574) (lf 11342749833) (lf 11342749833)) (node (lf 7047012421) (lf 8781713105571002810380) (lf 7047012421) (lf 7047012421)) (lf 15906726093)) (node (node (lf 95667109314694) (lf 17046986878) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282405043) (lf 1130531059214909452) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 9445669796933746163734) (lf 16309199059) (lf 16309199059)) (lf 17114783987)) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 1130512370469748792) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 7674737348549831868472) (lf 1826971) (lf 1826971)) (lf 17249067261)) (node (node (lf 6509813789) (lf 112162400469046) (lf 6509813789) (lf 6509813789)) (node (lf 12685058205) (lf 8559964864919107715080) (lf 12685058205) (lf 12685058205)) (lf 1925349) (lf 3506477))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 8264961095818015064110) (lf 15772016811) (lf 15772016811)) (node (lf 860169) (lf 7305793436785970806798) (lf 860169) (lf 860169)) (lf 17114718443)) (node (node (lf 46732801155093) (lf 1134992876326379548) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 1107970730014720014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 8781478931584518651940) (lf 121510330671253) (lf 121510330671253)) (lf 17249001705)) (node (node (lf 1677910025) (lf 94568603549726) (lf 1677910025) (lf 1677910025)) (node (lf 12416639145) (lf 1153029265336860699) (lf 12416639145) (lf 12416639145)) (node (lf 6241755165) (lf 9445669822222513602628) (lf 6241755165) (lf 6241755165)) (lf 2105537)) (node (node (lf 55528357437477) (lf 139651667968076) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 9445480638052814864392) (lf 8523341855) (lf 8523341855)) (lf 6778560549) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 7896026202248525037592) (lf 100616656707719) (lf 100616656707719)) (node (lf 581699) (lf 9003056017858387312648) (lf 581699) (lf 581699)) (lf 16577798375)) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 15906218125) (lf 698136016694919176) (lf 15906218125) (lf 15906218125)) (node (lf 130305886822541) (lf 7231952420594004721684) (lf 130305886822541) (lf 130305886822541)) (lf 2105553)) (node (node (lf 117110136348821) (lf 1144013269854871604) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508531) (lf 1130494776941264932) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553951430) (lf 9076843009546522525732) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889558125)) (node (node (lf 101165338640520) (lf 95669054717996) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056381) (lf 1130533264412213352) (lf 2056381) (lf 2056381)) (node (lf 1040479) (lf 9003074085033454960744) (lf 1040479) (lf 1040479)) (lf 3277077))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 8264898036627138740254) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878448541828) (lf 9445471633052583362572) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449976939)) (node (node (lf 918828891447050372) (lf 13691543628) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953444525) (lf 1044920334828765192) (lf 12953444525) (lf 12953444525)) (node (lf 6510223437) (lf 8560027923010472411158) (lf 6510223437) (lf 6510223437)) (lf 16443662517)) (node (node (lf 100615582834835) (lf 85772107743256) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 828753601303609382) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 9445624769733565399078) (lf 761931) (lf 761931)) (lf 115457101795695841518534718)) (node (node (lf 8117414155484147122316) (lf 123156980039726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 6789068426640514777096) (lf 8389140541) (lf 8389140541)) (lf 140752589668572) (lf 3195173))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 9372080983420424912926) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436399625) (lf 7305586271203111387150) (lf 5436399625) (lf 5436399625)) (lf 16980484325)) (node (node (lf 1204243) (lf 756694357796782104) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 698140415144149006) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 6789149506826970382372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114783959)) (node (node (lf 7896026202252887867526) (lf 94568469331996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638497305) (lf 1062950677531951160) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 8560226100085774745656) (lf 2056395) (lf 2056395)) (lf 17249067233)) (node (node (lf 4362313753) (lf 138550679928886) (lf 4362313753) (lf 4362313753)) (node (lf 16980091037) (lf 6789140484234552836104) (lf 16980091037) (lf 16980091037)) (lf 1990887) (lf 3457327))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 8264961099116549947444) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053954476615417994) (lf 9445624756539425865742) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17114718383)) (node (node (lf 83418980840616371656237074) (lf 918821190502998046) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101716973740181) (lf 1044920335634071572) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364884) (lf 7674728330355460833316) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17248985273)) (node (node (lf 204821) (lf 105563719991326) (lf 204821) (lf 204821)) (node (lf 101716973658265) (lf 1130531063107223622) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 9445777908613570691140) (lf 16980386013) (lf 16980386013)) (lf 3187075)) (node (node (lf 99517145063557) (lf 139652204838996) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 7305793433487435923464) (lf 17114341567) (lf 17114341567)) (lf 15638241445) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 8265006119719660945432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 9003074032256896827400) (lf 1630403) (lf 1630403)) (lf 16040911047)) (node (node (lf 42334217674763) (lf 11543273516) (lf 42334217674763) (lf 42334217674763)) (node (lf 61026049810471) (lf 738675560167014408) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 7674728321559367811092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896691)) (node (node (lf 7822230220957683957892) (lf 963875879145463872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 882795697320525860) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 7231952430489609371686) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664527037)) (node (node (lf 1286299) (lf 112161729380396) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 1130538761970434152) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 9076897092324469669996) (lf 17114603743) (lf 17114603743)) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 11342766245) (lf 8264916051025648255006) (lf 11342766245) (lf 11342766245)) (node (lf 712775) (lf 7305793435686459179020) (lf 712775) (lf 712775)) (lf 16040943787)) (node (node (lf 2080497675) (lf 14228676692) (lf 2080497675) (lf 2080497675)) (node (lf 1581231) (lf 1071941932593037320) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 9445480645749396258838) (lf 1728595) (lf 1728595)) (lf 16443547861)) (node (node (lf 118208171548823) (lf 95667712540696) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 1130512369261789222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 9003056034351061729318) (lf 1827037) (lf 1827037)) (lf 9445881521099197104318)) (node (node (lf 105014031999119) (lf 105565196386356) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 8559955857719852957704) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 3162407))) (node (node (node (lf 4764917767) (lf 3228021) (lf 4764917767) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 7896026211044618059816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 663621) (lf 8560027918612425900046) (lf 663621) (lf 663621)) (lf 16980484269)) (node (node (lf 12013707411) (lf 954846689523949592) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 1130511268139532302) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433477) (lf 8560036937906308562980) (lf 7852433477) (lf 7852433477)) (lf 16577650871)) (node (node (lf 1677910037) (lf 105563585773596) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710483300376) (lf 891820488761327684) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510321749) (lf 9076861034940148318264) (lf 6510321749) (lf 6510321749)) (lf 141304358772929)) (node (node (lf 303139) (lf 117660629778496) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 8707601867903835865096) (lf 4362592303) (lf 4362592303)) (lf 1990819) (lf 3391797))) (node (node (node (lf 92919001325703) (lf 3359103) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532857727317475340) (lf 7896161332227578953792) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 6789077440436839301140) (lf 59928551661581) (lf 59928551661581)) (lf 1958121)) (node (node (lf 99516071190675) (lf 1144001175226966046) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 1153059503249293332) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 7674737337554715590692) (lf 1761367) (lf 1761367)) (lf 1153056760913526968)) (node (node (lf 3825410057) (lf 123155906297886) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 1130534361642156102) (lf 12416524441) (lf 12416524441)) (node (lf 14832803997) (lf 9445669823322025230406) (lf 14832803997) (lf 14832803997)) (lf 3293443)) (node (node (lf 8412490009117514285188) (lf 138553498501216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 9002893888271801679880) (lf 12819226783) (lf 12819226783)) (lf 16443547845) (lf 3506491))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 30239724199943) (lf 7526974227183351070744) (lf 30239724199943) (lf 30239724199943)) (node (lf 8657575993) (lf 9002902895471056437256) (lf 8657575993) (lf 8657575993)) (lf 7986815079)) (node (node (lf 92369178402950) (lf 3506559) (lf 92369178402950) (lf 92369178402950)) (node (lf 11611234445) (lf 9371954901322555981888) (lf 11611234445) (lf 11611234445)) (node (lf 100344827939109294114897932) (lf 6789140490831622602772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941737)) (node (node (lf 99516339658901) (lf 954857684640227372) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 1044920335768289302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 8560226089090658467876) (lf 65426780905495) (lf 65426780905495)) (lf 1024123)) (node (node (lf 101715094462613) (lf 98967321215016) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 1044949473161969744) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 9076861042636729712710) (lf 6510338135) (lf 6510338135)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 7822131141761518780444) (lf 1384489) (lf 1384489)) (node (lf 6778626117) (lf 8781289767206029213708) (lf 6778626117) (lf 6778626117)) (lf 9076870068535266164902)) (node (node (lf 95118293049483) (lf 12080144436) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 1130504670667014152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322848423588385046542) (lf 8560181044298291658772) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 2007157)) (node (node (lf 47832447000599) (lf 1144026463994478659) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 1044925283906158628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272537) (lf 9445561719338782097446) (lf 6510272537) (lf 6510272537)) (lf 9445872513899808129212)) (node (node (lf 1946329101) (lf 139649520484396) (lf 1946329101) (lf 1946329101)) (node (lf 2056363) (lf 1153052356893474926) (lf 2056363) (lf 2056363)) (lf 1843297) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 7822239229252087496734) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 9076689873965052117004) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68726792233005)) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564794618024) (lf 1153059502443986952) (lf 105564794618024) (lf 105564794618024)) (node (lf 5839151123) (lf 8560181045397803286550) (lf 5839151123) (lf 5839151123)) (lf 2023543)) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 1071947981182058534) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 7674728341350577111096) (lf 1827027) (lf 1827027)) (lf 70927023611969)) (node (node (lf 8191210140077751713934) (lf 138550545711156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 6789077433839769534472) (lf 12953559197) (lf 12953559197)) (lf 942147) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3342711) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 9298113870836938735660) (lf 11611234443) (lf 11611234443)) (node (lf 7046995977) (lf 7305739393590442262542) (lf 7046995977) (lf 7046995977)) (lf 8523735147)) (node (node (lf 29139004465171) (lf 918820090991370268) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 1062934733740933134) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 7305739405685070168100) (lf 134704470319301) (lf 134704470319301)) (lf 17249001717)) (node (node (lf 3825410071) (lf 138548935098396) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719513) (lf 1062957274601717828) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369941) (lf 9445624786226239815748) (lf 8389369941) (lf 8389369941)) (lf 17249050817)) (node (node (lf 1466531) (lf 117661435084876) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 8560036922513145774088) (lf 8523341879) (lf 8523341879)) (lf 7852630117) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 9371702677753190219800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559289) (lf 8707800026287440527368) (lf 17248559289) (lf 17248559289)) (lf 7986798631)) (node (node (lf 11476770955) (lf 10201096216) (lf 11476770955) (lf 11476770955)) (node (lf 11611185293) (lf 9372081013107238862932) (lf 11611185293) (lf 11611185293)) (node (lf 114912724033677) (lf 9445471637450629873684) (lf 114912724033677) (lf 114912724033677)) (lf 17248886993)) (node (node (lf 117110136316053) (lf 864790088998453300) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 1153059503383511062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 9076734923155465437220) (lf 135804653068487) (lf 135804653068487)) (lf 2056435)) (node (node (lf 84122707067016) (lf 117659019165736) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564861) (lf 1153035864219058256) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 9076861048134287851600) (lf 778327) (lf 778327)) (lf 3162383))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 8264952078723155656732) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 7231862344203410636812) (lf 117111747289221) (lf 117111747289221)) (lf 15638257833)) (node (node (lf 112711552966797) (lf 12886237248) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 1130512367248523272) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879004368910) (lf 9076861015148939018260) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 13724904574675183108148)) (node (node (lf 84023517546404981246148614) (lf 1144030862041055299) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 1098968479434702884) (lf 100617327796375) (lf 100617327796375)) (node (lf 696345) (lf 9445615762534310641702) (lf 696345) (lf 696345)) (lf 115457138711704186634747966)) (node (node (lf 990878240020267148) (lf 112161863598126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 1153059509825962102) (lf 4362575925) (lf 4362575925)) (lf 8657838161) (lf 3490079))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 8265096195010743402526) (lf 15637749925) (lf 15637749925)) (node (lf 4765294601) (lf 9076861010750892507148) (lf 4765294601) (lf 4765294601)) (lf 139104127639757)) (node (node (lf 95668115988618) (lf 17046683715) (lf 95668115988618) (lf 95668115988618)) (node (lf 12148170899) (lf 1062934733606715404) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 8707908120375079010326) (lf 14295916691) (lf 14295916691)) (lf 16577880279)) (node (node (lf 6715326495144419672198) (lf 139648178307096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 936849887965347896) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 8560181064089500958776) (lf 1728715) (lf 1728715)) (lf 141304359002337)) (node (node (lf 4362330137) (lf 116560447045686) (lf 4362330137) (lf 4362330137)) (node (lf 16980091061) (lf 8707538817509052563464) (lf 16980091061) (lf 16980091061)) (lf 1990885) (lf 3522861))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 9371765740242601426990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630859) (lf 7674728318260832927758) (lf 630859) (lf 630859)) (lf 16040943791)) (node (node (lf 29139004465157) (lf 774706001822973982) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337364) (lf 1152999578523361294) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 9076626836764408348708) (lf 134704470204565) (lf 134704470204565)) (lf 17249001657)) (node (node (lf 3825410071) (lf 95668115193886) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 1153059506470518852) (lf 12416639129) (lf 12416639129)) (node (lf 8389369885) (lf 8707908145663846449220) (lf 8389369885) (lf 8389369885)) (lf 17248821441)) (node (node (lf 88255274414894044227608610) (lf 117661971955796) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575607) (lf 8560117987306438590472) (lf 12953575607) (lf 12953575607)) (lf 15906709733) (lf 3178809)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 9371765728147973521432) (lf 127005875314855) (lf 127005875314855)) (node (lf 614467) (lf 9076842994153359736840) (lf 614467) (lf 614467)) (lf 15638257863)) (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1130484879457419272) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 7305739396888977145876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1153052362330144976)) (node (node (lf 6641530511650192507012) (lf 954863182198366262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 828752495148040219) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 9445777891021384646692) (lf 999917328870719638) (lf 999917328870719638)) (lf 114852675792889672658288700)) (node (node (lf 101165338624136) (lf 98967589650476) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 1071984265065775208) (lf 1564851) (lf 1564851)) (node (lf 778271) (lf 9076861061328427384936) (lf 778271) (lf 778271)) (lf 3293461))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 9297915704756752678942) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276495052932) (lf 7305658327697637818380) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040960235)) (node (node (lf 918828892453707914) (lf 13690830915) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1433773) (lf 1130531058946473992) (lf 1433773) (lf 1433773)) (node (lf 794705) (lf 9445471638550141501462) (lf 794705) (lf 794705)) (lf 16980549861)) (node (node (lf 118207768879251) (lf 86871619387416) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 1130504672680280102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 8560226090190170095654) (lf 778315) (lf 778315)) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 138550143057966) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 7231790284410349322248) (lf 4094074925) (lf 4094074925)) (lf 1153045214564942032) (lf 3227941))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 12416524425) (lf 6641602578033813061672) (lf 12416524425) (lf 12416524425)) (node (lf 860231) (lf 9445408583757311688718) (lf 860231) (lf 860231)) (lf 15906676941)) (node (node (lf 1543675923) (lf 810737553325326360) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 738675560569667598) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 7231871364596804927524) (lf 1744981) (lf 1744981)) (lf 17114783927)) (node (node (lf 7896026205551489900678) (lf 95667980976156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953443865) (lf 1071957876786708536) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 9445669815625443835960) (lf 1663131) (lf 1663131)) (lf 17249067201)) (node (node (lf 6509797401) (lf 139650191573046) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808193998979228) (lf 7305649318299359805448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1892547) (lf 3506479))) (node (node (node (lf 2751537157) (lf 3473789) (lf 2751537157) (lf 2751537157)) (node (lf 59926403915789) (lf 9298113876334496874550) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8707800029585975410702) (lf 1679437) (lf 1679437)) (lf 16040960209)) (node (node (lf 83418980840614172431630340) (lf 954849988058832926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 1130531059751780372) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 8560172045895129923620) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443580601)) (node (node (lf 31337759285257) (lf 112160789856286) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 1062958374113345606) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 9076861041537218084932) (lf 15101304989) (lf 15101304989)) (lf 3195139)) (node (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 7674728314962298044424) (lf 12819292335) (lf 12819292335)) (lf 16443613413) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 7822338305145354944536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 9076861008551869251592) (lf 1663171) (lf 1663171)) (lf 16040911015)) (node (node (lf 42333143932933) (lf 11677319203) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 1130493675550572552) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 8560172037099036901396) (lf 5436399631) (lf 5436399631)) (lf 16443662515)) (node (node (lf 7822230220957885309060) (lf 1144019866924638272) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 891802896575283236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272597) (lf 7305739406784581795878) (lf 6510272597) (lf 6510272597)) (lf 139104664395965)) (node (node (lf 1302683) (lf 116559775957036) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 1153059508886437992) (lf 1466539) (lf 1466539)) (lf 15101321375) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 9371720695450234617886) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200121538) (lf 8560172032700990390284) (lf 126458200121538) (lf 126458200121538)) (lf 9224444023324234301610)) (node (node (lf 2080497671) (lf 14362632278) (lf 2080497671) (lf 2080497671)) (node (lf 12953428137) (lf 1130534357481406472) (lf 12953428137) (lf 12953428137)) (node (lf 5839167571) (lf 7305739397988488773654) (lf 5839167571) (lf 5839167571)) (lf 16443547829)) (node (node (lf 100615582834823) (lf 98966247473176) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 936839992360697894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 9445777892120896274470) (lf 1810643) (lf 1810643)) (lf 9408965512754617893054)) (node (node (lf 855771350710796430) (lf 112162266251316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107757) (lf 8707529810309797806088) (lf 8389107757) (lf 8389107757)) (lf 942181) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 9371765736944066543656) (lf 1400875) (lf 1400875)) (node (lf 7047094341) (lf 8781388847497343172622) (lf 7047094341) (lf 7047094341)) (lf 15906480301)) (node (node (lf 14161191059) (lf 963853888912908312) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 891797947900542990) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704818709) (lf 8707610890496253411364) (lf 5704818709) (lf 5704818709)) (lf 135805995245751)) (node (node (lf 13745439023113) (lf 112160655638556) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 1130512371275055172) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 9445804923614265196600) (lf 6510321741) (lf 6510321741)) (lf 2105597)) (node (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 9002749773083725561864) (lf 4362592287) (lf 4362592287)) (lf 8929278100447367282850) (lf 3424565))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865973856059404) (lf 8265096213702441074752) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947140) (lf 7305586274501646270484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17248936145)) (node (node (lf 117108257235091) (lf 819747495654899752) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 738675561106538518) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667591) (lf 8560181053094384680996) (lf 7986667591) (lf 7986667591)) (lf 140753999134904)) (node (node (lf 204809) (lf 138549069316126) (lf 204809) (lf 204809)) (node (lf 7084382990303170461848) (lf 1130537660177088582) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 16980353229) (lf 8707908146763358076998) (lf 16980353229) (lf 16980353229)) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 139653010145376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 9445615746041636225032) (lf 17114325167) (lf 17114325167)) (lf 16443547813) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p24322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x440388cb3062e10fc687860f0a061194746816119ea343464585f309de10da21fce21003e00445ec8d0718b6185c20e8b251646119467a85f3086e10d42bc843f0a16143c367855908e2177a21fcc5b083a10fc6834e8d845e014c3078e8c9c43316c6fe8d0690c3341c62d883f8c2e1074305c0730885002e30586350d962184433886d0ffe20fc3ce85c9001604ba62dce971d362f6467e806118b638846834e9b88b233f274cc17705ce385a427c86d109d3a5e67e8d0708b2112c5ec8cf5008209640424e218cfa388270bc22f0632385c702478f90d61e3a74ac7591d2716742db47f590fe1fd41c6443f8c2e10fa748c0d702c6137c01c80f68c230c5c3084e8f83c6378a746ce050d3238b63658e2d0f853a2e36e833c89f700f404044f789ee14fc27d40f3807a021201ac03501ae137c0d380f29d13106c21b47998afa06ba2e0c86b0f3116f62e085bd05f70c5c10742f585f60bd41d54e0583be3812740c319062e3a0468746498c6a1922743c0d7025d175e15582448927175c2ec802a8917124c24585589d0b142c2ac4e838d9a177a716c7ff10cd088e0f182229c0b183c716432b8656088a0c3c1871c093a062898cb29cff09b41d54e7d83be183c18e820e8c23077c308820e9cf7036c6454445880216940e14287888a1f0a0b3c293050e0eaa096c1df02ce0c5c118812d1cce083a73cc549092d38862518d0a8a3b1074710451b8a36151c28e4e7780e637da73ac4cb0a3136d620d8db49ce70c7473744458ffe2134315433f8c42019c222433d867a0e5c19f4e718076390a70cc1dd1c3139be0ef8e6a9cdb0054008814e9cd7182402d820e9cd3107421f416183be035c0b08317041e04bc733c7c11ccb21543cd430f80da110a185c30f07220c2a731c5710b3616ca6f1c0731bc5398609e85a30a31397e084857d09e9055e2a1853d07f61cea0a9c157003a054a3bfc6d70efd39760f0804503f136fe01180a91b7d396e13f8e5990ee1f2e42b87ca8f9f20243e74e5784c20a9a72ac601040113a627485589ca702340584e5187ee0cda727c76b0b71393633584ab101e21cc40c4db3854e1c246d941f183ba00cc13b81f09c97036c08d4e49822a0c22723c08d0199391604680c89c87023405a4e399b9e0eac35182d68207040c71c42258c460892720c76f0b7116ee0668267011a0a622dcc5bb0a7a16e271fc3231c7b220c3f4c8690fd138ee20d85fd087215f42778da09c7315f46d041b3833a06ca71bc08d016538d60d1819d0165133626686a490b721b442d4e3383ca099c0154e31926e24d40e6894a9c5f069c4b24e2d8632083a715c01f0bbd38a63dc885f90aa217a713c2cd075538964a981cd12d5388e00e80230195209643a88691049388602084368d43177c38786a10ab1387e0e5896a98fb0f74204417d83ba07c20b8c063010505960b8816502fa31f270ec9370396250a70dc949128204ac49b47b78f1a1eda70cc2e30bca00dc0f94e1786b238563de886b0fdd384e36187249c2311bc2af848081731694200873c816f02dc00980b89b6f0fe46db46e18e1a1684370873a8a6b0efc32387188387067c0e144878b3a3842241c4830a6a121a708c70d0eba383e1fa873c8e4f15fc393411f8e161c94393869d0bee177a08cc119002a047a044c1e1007e17fc17f825103fd021e0448011010d383603180868ef3012c2194777801e1de43bb444780e2111a705c70d0d9a1cec2a386a4888f10742898621088d38261ff873e9c0f17cc218479786de1c0a3bfc3fb0e7113ae3bf879689cf139c2758558848b078c30c824504412bae1668338800b1ed43f84001800a000457583589c0b036c0aa473f8e1a1cfa3f9c8550fe5380e20d81e1009a00aa700c4cb0ab12bae07b87f10f2721b43c94ae995d62ba42ac4dff8c02013421a47b590da1ed26fec6171bf1025e0d180969bf710742204df9883a110a6fbc41d1bed36c625387ad8f061eb240dcdb1103537de31284429beb188c1114df383c608923d2c5770f4937c61e881b09bdf044c081802a9bdb03fc086802a836315f40d84deb883a111a6f4c41d0c4a111a6f0c19d1bc1218e0f1862504491e36431878c9bcf15f408484fa9bbf06746ef481790fe205a3cac8550f29214643188509bcb1c2c3934de38c4a088a3c1c78310351f1e43987c69bb706746ed4de18b02377e1e381b2815f16040574ddb8b06376a39cc70d0e7137760cf81a30195376e1ea81b29bb31f7c43488749baf1e1443c4dd590fa21ba6e9c39f0565374605681b29b9f07940f383aa9b731c1c6dc4dcd80c2021400980ca9b770f6c6dd4dcb9b8610220e2c0c703891f7643987dc9b93107c21085589b8f01c42214dc5859a09941e583aa9b8721c44014dc1879a041c6d04dbf836606bc1e6811a9b7b0a9c1c583229b770b2c1914db98ade1c5a6dbc19f0276070a6dac5fd086d20f63d980d190d61ef2067c0cf00360342403c88908121e1e3c388068fb31e1c3ec47758eea20f42e44db39b5a1cca6d8c857110936be1538dad910a1f5642b87d48fa321fc3e84dab81b600aa6d4c19f0389369e26584f490e321cc43847a990fe1ea26d2c8870f5f20ec3d7487d90fe21f26d1c391067102be0ce80af0f4b0f440d947858f0a1e920d8c19d021206c26d0c19d0361367e31f83a50ab1) (q (ReplayFast.packedGroup 6 0x1ee43ca81a701f100d62f684df0072104c0ef878b19a6035c02d80350f2213ac3ca87730f76202c0be809d0855381603084631bff35dc6fac041010903ce03080f29be7180c304833f1a81040e08184691b1d378e03080849b73041c1e682938b023682081c08d00c200ec2318d770836035424785d11ce238dc219802b0526040a30fc7e706450ac6158861f1be50a2e14586398c7236e26e8c7cb0f35367e2808d9e9b8f0b341824dc58c4608826dfc26d0bbd1b2e28186ca9b7718f46dcc08f04dd367e0b789489a1f0fec1d54d0d8aea1352685c05b05f5340e01d808099eb0fc42084ce98ae213ca66dc4010b4a36a2659c38f068121b62a485b690d30f1c6d0484d87e606fa41cc2cf01c520de000883910d2019c41b884c849309240328084907321ac000886d1071322e16980e298bb1bdc27a4c318b0206ba592c24300ca0ab2591c36f067921b633e886c90ff10d421985fd09e921ce2cf81c0800f0194003486d8942127c68144ef89de36d2435c0671bf521a62288c5890cb019c41b48638492021242bc473012d215658f8b210ab121362348c5c8d3b1c1434e8702908b17e421a48438b3e36a2420c577035d20ee2a384f4855b0ab430f82208bc31784315400f8f2a003a41cc46908a233fa41bc6171bd504b6304812c906b014c70b403582ea00d2419c7111b3d035620d80d490630c64746482f80a63a622dec05b0b79184602f86108a6b1c1c29a482d8e16384a415c4b51c2120762c08dd08e371c1c38d41ef83ba07ba0f9c1dd03e506a60cc81a88857104c2154809868a36ea0ddc19b037508460ef82108417077c105420d83be08320e2c3fd03891cbe384872e8e6b1c2439a47318e121cc238bc7070e2d1c6638387188e671c2439947b190121ec23d3c8090f4d1f0e41d87c2902720ec40e47ff9076204a3c0c7ff0f01132641c84c88efb20e43be481190ae20423efc8690fbd1ef643987bc8ef721cc3bd480f90e6203a3fbc87f0fed1f9643f87e490432154432477390d61dca2e4c8450b911ff642185c88ff721042e4453b906e14ea3fcc8330a751fde416853a8f8720d429d47bd905e14ea264c82109910e363fe838c8f4b1fe41c6479b8ff60e323bdc7f70719003e3bd800e8ee71dcc007477d8efa003a3c0c781001d1e660ce87988ef31874734430f883a0c3a2f4c1e11ca9133638784cc83e317a40f847278e161c9a39ec2371c311cee20d87788e6f1c3470747298836381a392c19d0f49038e0d080e28d4b1c3c352426f83ca09ba391c70d0e6d1c86386873a88eb1c3439e422183c6088210fc1e3043d107e20f8474835b06740d641af833a06ba0dac19d036908060f0820083ff07840ff41fb83c207ea0fec1e103f908760f1821c8867106c2194439883610e231fc7110c7d1b8638587248baf1c2c39144d58e161c8216bc1e705ad108621084d483f307840fc41c1833e07020e3c19f038d06fe0cf81be8a231c2c39444ed878236e221ac41b086910c620d8430866b01bc19a444380d6175a220c3fb0dc102e638680b886b701cc43142e7883637fa06ac48f086900060008830801704cc015400784860212000c41d09da001c03184410886143428885d90b96002c06a8001083a13b4003806316462c9402084350a3a15e42ac847302ea39ec015400189da001c0318df70016000467480d509da001c098c18900c601041ad4001800e13b4031800b02620b9c66d841d09da001c03184411d02002c11880d5000e13b40c28c8b083a018c22081370886172c2ec85110082147421a802b08e60002173ccdb083a13b4003806308823a04005823109fa111c68786091c0a1f0c3ff884d05cd04c609880828f17062412b8e0c848f091c21b433f80ca078c12182ab0441001e00384ed106201946fb4007867e001a1adc2570101058e02d81df02c6399c735433f89da0cfc418806704ae021219fc4ed0262002a0b0c6211bf104c602080d588c633d2051c41d09fa1102003c4ed1966336c02d883100ce1074005860919d208c418b8e6f0f7e1f0c3de87c110da1ffc43588550f1620ac3f7879b02de118c1ad835919ea0b64020833f02c204c40978c8b01aa000c00381d3039614cc26b84330a3a047423b85d1014600ac0548c30867f107427684fd0a060cfc6874d098c3a37e2683c3f71b890bee11882fa99fb14fc28a4c5b8d160a625ecc15500460332433c5a11c1120c667e84570015209e040801301990cd60f183351be91e762c08dbe801b078c00644ed97b211b400542e790ce1b2c2df862a80032c9459184d700020b9c2738d0c89d313b4274420f83be083a17dc1df0c120bea112c06f03c60cd4112443783c610da305c53b104e21a441844378652378a195c0910ab10036311832a8017316c6838617083a371c21b8d070dee34343788d0f0d32182c30781df18b6016c281831d0d96219443388550ffe1f043ce820f044e058c645800b17b2019c27d400b886e341c3788d0f0c160c74307805b0dee343434c85030d96219c3ff879d02da04bc006867d0d0e342c68485e70015058e06b8163025d13ee0c584fa9c43143c7424dc79b8e32ca305cd0718b6185c20e860b19b5218602d81608a17185c21fc41d087d10de62d8d070c2e107421b843f80ce110a21bc86119b633a462d841d1a0e2f64029822f1c42) (ReplayFast.packedGroup 6 0x18a43804f858b060f543af8de49f0717fc1004f6d8b063db27c0c3ff1eff1b542d087209efb04243cc4f3f879a3cfa7bdc26104fd3de625f87f69eef084c19e4f758eb23dc633a8f709ee7042427944d989b21fda7b8c3ff08e93dbe2bb8dc09edb041c3934f6b8ec216e2393c3d51b4112461ea8ddb09221c9a7b4c0c10cd60a9a7b3c76b0b693ce62ba8f389ecb0fd47a84daf8cd636bc39a4f6382b206527b0c76d08213d7e311821e9ebb134c0714f5b86f63d663b184109dc31d741e485751dc21b827abc3c90ed2017a7a9c3f11ea53d560508c509ea70f1c7a8c37b0ede104278fc37b1e3d3d3e1e48de49e9b14fc28c4da58b320fb43648da49e970f0c1b884109e9301ac10e4f47814209fa399c3ed0b321cca7a2c59d0b693d0e3ef82ec9e830fd43a884109e7f041c0d64f3d8bf607f274cc2a71d3212aa79dc3bd1d3e1ab43d3887b1e213ce63b48de49e6f09847064da582561cd46d281ba9d271d747494f358fea1f1413d4f3386e61042798c06f04393cbe1db82cb068e07ac17587c905053cb62fd81fa9dc71b5c390479b840a0f940cd87a50f361fa43ea8ee29e571ebc3eb4f298eda3aea793c4b90b71375e7888dd703513c9625c85731d293c8e2b88ea09e4303940d64f1f878e104278ec7cd0f0a06a278dc3c90ece3ab278cc65b0e4d3c5e33587349e2b0a0c3e482f29e2715ec1e487671d513c46323856b0e353c3e1ea8de49e1b16743aa85b48a6b15ac29a4f0b87aa06c23e4c7df0f913c263568dd89e0f1d4c33a877e9e0b10241c382ee9e0711bc2424f018ec23ab2728c2191ca13bfe3be87fc9dfb0f843984efb86a231f277cc3bb0d5a1c5a76cc3c50ec63b62772c3d31dc93bde2a4849a9deb17e474447c38f8621e210ac13f042a0cda779c3b51b961c5a778ce9108fd3bbe237847e9ddb043c27a4eeb8aee3baa3a7c59d0e9e16d2775c7251b42010c05380fb005537661dd8dd90e2d3b962ba8ee49dd317f421a4ee790de205c25544cf899e038a772c7651d913b8e18f81b905413b1e2cb8ec69dc30fd42ce84110dd61c8276fc07d03293b761e28edb86f6104276ccddb0b060a546f24ed7820e0c2276ac4cb0a2d3b4e3988e3d06413b4610283209d9f15d47504ecd88de12aa765c10f06111fae3ea87ea9d9319746f24ec7818206ea3d6c7ad09553b162cf8db69d87396413d4ec18596081475fc79b1d7b1f541514ebb87de0da42084eb98c4239a275bc0c10b2e1c2433584ab1032207c3c187bd0f6222140dd85050e693ad62ca846f1d613ace33587329b63165c095843d1b6206ea6eccdd905dd3ac6399881b09553abe08a8da0910f1ffc4434ead8d761b82755c7c3110d3aa635c86e09d4f15dc4344ea58d921cc2751c76f1d353a862cd85b49d3f0edc2b280a11d3b03c40d44e9b8ae216d274cc7d9103d3a5e310843e9d231ffc43c4e8d8bfe07ea742c87710221212422c04b10893a0602481f89cf717d40fd4ddf8aee377a65cc1fb03f2172c0088220978b15dc0d9436780e237ea02fc3ef06ce104202ac0551972017c02e8bc4997301545f2805b17950156028805300aa32e2737c93d018224da735c5f5007e07f2733cd1905ca00126d5c0691b55395606e82d6856301ac1584e198b46070a70bc3e304c2384e3bd87d3054d384627e8e689c1f0c5c0dc8a329c1b1fd43e2827e9c1301140fe44438c02110a129c04904a5381e2d18da89c0b00440ff469f8d3e0b5a6ffc7f306b10276300804d013937ce02485ff060607fa6cec0470865365e300804d087109be2e6826f075518f631e826e983f092c17f81fe888701347444035806a307c221846d1b2d366e2f98d8e89df012c2774d8f808e03526c3c4851aef20443fc425384a617d46aec2fd03fd34661728d189a8301c46fe4d198bd607ca669c4710c7d32be166833a800b00141ac4443806a307c235844298f71894110403980720b8c0f94c4f80b60c5c107483d8bfe07fa405c53d0a311eee2e58df88f6704dc071412d84aa00fc032812c885717d40fe435d8a8e16ca0eec2e30e7a00141ae412d8c3217d404ec223044207fc68381fc80af18040ff4035806a31ec0968caf013a350403282431bea02140438d77007e00ec68c8c4f03ba022c2258d871d1e37a40a1836f19a6357402b82e308551e560dc89768f2318040fe478b80c6062404044eb807e07e204ec03518f601640968caf013a365c22b860908c6361c6bb8067008202141138257049a357468c873d0f660344106829f1a12366a04ec09d08871a4c6c7442b8072104c06b800f1d2104b601e812d19a60bee0318185010504b604e8d8f025a1a4c6cb412d825a115c6c3412d806a31ec0dc8057007a019c042822704b2090c12b824d1b2e35046ae8d1905f604b42f287bf00061ed423181f31aee0b942778d9c813b11a404e8d968207019c042409d806a31ec24f850b1b0d00d60308035044e37fc03084631b2e112c6fe8d86806b00d412c8d97013a118c6bb409d808200d41268d1904b2365c0818c4f0066179412b8d5d048635040308083013a32bc27781851b3a334c172805b03e620f417d409d806a095c6ae82591b2e093468c85e51be61cf43da88490c5500d603080f3195e38146cb84431a8237d46bb803909be378c01f803b1a32313c2f6808702b600d46ae82e303e6))) (q (ReplayFast.packedGroup 6 0x82e552820b15690a46061822701aa1a34148822700220ab4069839a85230a4455a8aa104622a921cdc39b093e124c5a7823b170d127e5ab823b172d124e2508ae304762b6a233cab1155a127c54a439b95622a542508abc85fb0e6c17e8ab4867f2b8c11c8ad685230a4419f43a196a208e458c4151847605421cdc39b168208ac593439b846608e4588433f96a208cc59a42fd954208b454e4291847608bc5a0420b846e08ec54e4151956a08d459340c381861a1c0f180651f7a37dc5ae40f782860642061c20b044e1e3c06180f70d0e0542105c0c304161a1c5a8806503c63ef42318b4a84a30614040420b8186089c3c780f70d0e2d420afc5fb052e07f20a8cb2704522d0207bc0f7046e08c458840f7963208b459a40c3844e15342a980c3031203dc0a881e3001a3ef428c815f1bd22d720afc61906de088a0a8c0c3031215342a9815102be3ec4432415f81ee054420e82fd0186062c1d2839b0a8a154c10584f302be3774684846305662e5c5a08af515c60a7c26f89b0841703dc0618189031615342a285530bf2010428e849309ea37ac375851882bf057c59c415181ee377434380c3031215342a9851701ee06840d1815116ba3eb470188370416114412840f781860624030806500ce03dc008818b0a8a154c57d8b5d05223bd404484f482a32d0422b8b3a81ef15342a98517074a0e6c1d080f70de20acc1a08151168e0cfc56f8b8116f60a7c18e850314d50cfe1cd854d0e7e155c2a28553033e0cfc5d28ae9063a141c0dc8a48867f128c5768501063a29ac3358a7882a32b5442a8b0281871e2411381a1033e1e3c0618aff00c6053c1b485ee81871e24113854d0a8a068c0cf8ab91a061a3434586790d0e17bc2db8151057a0cfc06180810192094401e8ad108cd2ae63c4806100ca019c0318ad516022c0c1168b0701ee21562518b0c867f089c2a68553160e08b47e08b0082a3089c0d0819f02a22c1c1168b01164a2c346f48b03067e08741558854867f2c945868b0315720cfc42a4ab996062c340d1819f0436032442ac4a315a91e3e01f80d48f131e24346854d0a8a16ca3c4c1690c251dce70e89348c27067c0ce8e3085230a441288467093e082c59d446795c608b456c42918a9a155c2a2855300023ee442a4251967e08b45c3420b96e608b458f415f963a08b45b140d585223cf2061c18902be1e2a03ec5ff183d01ee717807b15ce01b4030807c80f738bc03d8b0b00c601c403ecab908b22dda03dc46716ce38bc008820b171601ec03e8ab9005e00b45958acf0c02035203ece2f00ce2ddc03d812108ce2d9c1058b8b0a9a154c3c78789159e01f40198b2b04a22d5428b8d9e80f7184c1138773168a119c5b38e2f009e082c5c5878f159e022c0dc8af900fa2ae4061807a95f3067c0b4893680f738bc027816d00f5184e3098ab90f1304843b98b4508ce2d9c1058b8b033a0e6c1d0819f0f1e021c56781b912a2069c57c818b16aa0cdc18b89728c271dcc1058b8b0f121a4c3094789833e06e44b540c38f12030c14f868317411dce717820b171601cc0328b771572116c71a44679f6e2ae4233877317253ede717820b1716019c5bb844d1c6b1a4c5c94e2f8ee62e4c717846316cd38be3b98b930342068c20d8e2f0056377471a8d0908ae2dda71acae703c62d141d2839b17420acc14f88a09c5f010455c877308da2e4a3c7c047091e38d23b9c20b0d262e2a2e2c03b0109034e15580d28417082c2358ab88417082c7178ae685fb06840d18fb6841711ac55c84a1093e2e845bb861d087d04a617e84f48187077c3c780d1041a082c06185c502521dca309cb4504662e4a069c1a3033e01ac06945ef8d1a1a2c2a2854d0b6e06740cf86130bdd3f0e4be81c912c938be0308ddc974f15bc1e0871895f73eb40338b5c95a32b440ce84a1174e2bec2d78e2e98f701cc63d4ad189422b427e0c00d0a312cb65968239172d184e309895103a62592309c1d9039625f22f7c19f033a3f0207bc01f0042184c2f7400f801e03da7e0cf8f13bd2d765ae84631f812d765ae845716c53f062258b729f5b17e40208fac9f7f0dbc0a186dd06753ef60d081a3083601040154fbb8e961b827dcc49f15ad3ede0f0803f00553ed635886e09f671ac43524fb18de214622f7c5ef0742154c31b85df0dee1bc43524b47968e2cec2518ad88f6f1edc05248c386c60c22181c049060522f6461851f11792aa6556844d15513ebe05089949f5b123421a44938342068c2494e878632296a736ce6d009a010454e4e6d955200fc58e415f865239b2028c05102be3a1a7d5c619044120b62bd83cf1059195e32686570bbd3ea63af83d50b063e2c6f286b11f3d20163f488048c771c4431d85589f4f15f404a808d0ab20e540d94fa59bb6010c3934fa383b2076c49a4fa1828e052c015430386063e0a781c55f1e053e7e32a864b0bbd3e761fc85a3029a070a71dcddb0b060f546d08043087238ec32a85109f370fe409d81be9f33168c09e81c09f2f168c09e81c29f2b0fac3358db29f2702a40154f9187f205240df4381815a06d2141c54f0a92146213ec283070209f27c7c95d039a25d27c6c57d0ec21ae47c5c3d50dc13a162b58e851e213c3e2c18f0e8e4f160c3934f8987623dea688c58307aa1d7c3704cdf97ba34441198cde9f0f) (q (ReplayFast.packedGroup 6 0x3ab61e78eac808b011402183048c7b0f3c31e84109eb30f3c1b98f589f6f0ec413d4e1d9f62387405a4fb18036004405a4fa78076001a7c5c579093a153c27c45ff8bfe00fc1824f73820e382479f448389063a4429a4f5f84622fb27adc26b0152215a758c62d1d6117fe18285ff03f93d0636487348d6b0b3435f86b515c539fe3888e7e828b05240a2802a9e7b0f3c35d8fba9c0315e47004f3988022d0277ac011019918f677a8aa48c6f024c31e411f8b060674787811f0c6e02e21c0c581079a0e02788c203066d2c7655883cd033a16046dc881d0f3a2c7456c4de987f237a2580c6c116010456360857d022938262ff8e0906092e4e3538b929dc70fec77145ff860a17fc1844eff879a0444185804503593a662378e989cb30efc13f8e590e352be61668af8822b04546d3438d8f5e0e326d7c3070bf62caa31cc5951b5d082631c83aa83eb042c0fa42078412081c77f414f80d2053a14ec3e310fa1f9414e87f49e07098413c4e3187ea1d6c7a54be787e636a20a6c5a3029a071a5f1ce3106752f4e5f18bd3046e2f9a77cc6710e713bde3e582789deb0c043934eb18c461bf230dc5951d610a562c18ddb052a144208fc70b0aa602e42d2861b023d3bb61f98410852f0a5c1834eeb8036087276bc549014e025a759c62d0e050b4626886cf0d6a0b42757c2cd066d3a960e180691b513a0e1e58111015606b2736c86f10fa2922735ce47037d392601d80829a0f341c5f64e3596b62e7c11b8b329c63188c0358220904f01844134e2f9a4e2fb411a8ce29c5736b439a4e29840a0d3c5f1415580c6055270ec01502a938660328dc49c0701941114df78dae154a6f4c6dd029a0cea6eec80110fa2e1a6e4c011043936fe7af835b043a01bc28d4d0797c208b460c4bd9859a2d8c683870f17b136f671486ae81b70b3c06d83049b63169405c8553038636a433286c7024202ec6de42a781760a9a6cfc3b50e2d340e35d8d108a7314e4398472f8ebe3c6214ec29d0e5d307e182828f03592f661668d0707ee1c445714ba5827a06425d0c6c1021e0c2a5cbc75f0cba10da193c0b90cda0c9a08fcdc9023d07d60fa830a972707a41834b8b87320a625c3c5951d652d1620085a5168903e60308069031d03d607c800301e92e0629f854f09392dee08782cf16ad2c960f38b2496ef19d405c4b7382420cea5b3c53d1ded0c86130832084d31c4413483aa96c70f2c0fb86bf060d002e09c800a96bb1d4c3bf4b578266133a5aac19716a306440318084969f132c72f432185921fd214ec38b053a0c82596c0c716592d2e69c8ccd062e355a1c0c11107012d1e0f48304968b3cfc5a0cda9011a2c0a32cc3cb0cb207dc14c4b3f80de088259dc5a51b6d2ce6080811100552c663c884f696030f34724447388e62c0a1d2c5530dae2c021cfc39f07260e9458c4b35873e0e4c1834b2d818a00aa168c2d10d492cae1838309164f01240fe48678daa219a592c2cf00552c7e35f86fc963b04040154b0d9b422c340d94b199b9e36fc1d54b1187be0f6c525442b808a10aa586c04301692c2e1e68b07836636840218e429607070c6d4806901992c062d284010aa6070c6d486d500d22f6257fc02302a91cfe2d284010e7d2a562be8a9495f709a46694af987f20eaa57ac7cb1f112ac61e68ab095db043c27b4ae98d8e1c02573c3fd1c312b8e2ef8adb15bf086c19c4adb8da21b6c2ef47ff84fe12143e6c7ff0f992b661e68da08cdf19bc33985de847f0f946d8409d847e027256bc19d1f4d1e76009879c91871b0446148558afa215256ac3c91eb52b462658f72959f12d47814ac3879a3b5a264c419099129ae2cc8a6a94930f9c5244437879e10da55ec5671df12ae61e48f40956b0efc7884ab18afa3aba3a7c5750e9d2ab61f98842903b067440e41c5833e071217cc3c70361037617c80dc8f2301343c84aa987923ce2552c5831f15095612a8e6a80e701cc6f445e9809a17a2550c3f31f2d2a762cf85b4953306cc7d280b4952b36840d9808d1bdd29e608981b491870b3408a88c294d70fb439846c3879e043c3618308949316447524a0b8b3a0fec39048fb8ae612e42d84855822a1e3e36084f48f130f4477545ef8eb61cda2f6c67500631d4c05c400f811600c400745578b3e1dc42db45538b4a1004390451d88de159429d449f8a7a151c249c6c11dd9119e09d83f9066d10de35d85d687430f241f98f5a87371b5437f43858b0206ca19fc3ff0cea1ce2194c6d31d050c9e20085a501721c843388e8281ab00fc12680d4864b0c9c1c3832485fb0e141c187f881bb037434f409d80ca188c04e4291839207444b2420b802237e20d0c0211c5500e62f6803881d7068449f80eb12b1068607880ed1269057e24682e682a301140af40c380f61a1c06140d3809a0352061c07b0186089c06981e901aa01340a88e6d08c62ad20a8c46d08ca2d8a069c1510186089c17e8291156a034c54a832904162a640068ac30a0615342a9851903c606840d1819f037205a450588fb031e00ac1b7804b1d1e2aa2194c0c305fa0a4406980730d1a119a148c0c305fa11b4148807316e601ac19f84a30cf22cb2148c22702a2030c17e820b08da15342a9800d0a3211646f48b72841706842a68553033e01bc19a8329086e14540ac415181860a4410581510741) (ReplayFast.packedGroup 6 0x5bc280809d0622380c5a5409d8dda1ba437886311abe33346c88b8f172231ac001805d000202746a58d3880bb08a41248d38800701745c78b9106b21fc43f787b501a21704308812f1a72000c0968d190001357e16c81ff20a5352e31884351d1215e463580871a9608a400086870552153e24d854f0925352e4c786dd131131ae37886ed1a9618cc831905d17e6142c6a984511aae19ec6af8de318d54176235905ca0c700440208bf308b237f46a9506180c637d282fc6310c2a126c75c8dfd08e21b3c0d0460b851e1e42215c28f085514263058508a0bb1a4c6ab4c6b894631aa6a5c6f10dda352c30a905c9a8f35342258d46989f35b42258d7c8b871abc2e18c4ea0bb112c2328bf3087e354a531c47d04ee298a0a7c3c7029d416e2a7854109e141662cd8ed4a0af15c427885470b6141562bc84f0a0a700046c882e51aad414603986dd1d1d413e2b884f10a8e16d2826c3c90bad412e3b486e09b4f15c46d34fd785963f5a765c2cd06c23b2a816c7631e9d144635d8510a053158c2ae8961205a40a4824c65b1d39411e1e487671e3141161a2840887ff0ffc39c50438c2e39a274ec75f0f3d193e3278cd283770fb40dd4e05843e08742e58e04852b0f4c14a479d833a1e72677c3d31d390dd61f28cee83eb0dd40fa5041878e3bb25abc0ff16ad2e1e1f58b8691870f34461503f8ae22a72017c02f00013b061f18ec09d6f0fb475b4a6987ce29a2537c3e107ba0f6c537503d877e1c5a58cc10f0d822c645d04a8d8a4a14ac5464ba186ee2e82167c0fd059d100e20183aaa07718942ef5039808e10d219ac3350a2940de2a7854109e914461e78510a06b0e5c6d45033872e0e3c18350318046005405a502f8b061442810c5312041024e04983aaa05b15842b189668523169c148502b9ca6126a814c5630abe257a57cc19f15f12ce659c8da0a04f14c42958946a04b250c811c52d13b540862928948859f134c167500fa01e25b280fc2e708621cec2fe830aa03b160c6ed808d1531406e2f885f5060d40662f98e8894fb406450c852714f94066296851f14350a46148893703ae2542148c291039a24d280bc98103a2253a80ac9370a5a25e2809c93903a225aa592c3cd164a0c2418381e11671089611285149a4710d400b85de8f67191c1308e58859f0b3c3d94d0f8ac2157c4f54ceb931607644a94bef8bf210c25edc067007e02125eac70d059a343a5e9cbdb17de2f54116823917a52fbe5ed823b04622f4a5eacbd5046633525edcbdb17de08a411a8bd297df348c1158bee97b733ac66e822f17b53e8e7d1895d03ae250a757c06900d63aba7c7cf8f03b2074c4a84fed9fda13ca808c98b03a625aa807c53512fd3b461f18ed0a01b40340e881db12e9403649b81d312852bfe00d8afe9d0b191c1df8e849f730074008811c99df164c09581ba8d671acc7dc479f8af61e7a676cced0e5a33ba529c3e107be294a805c38f0e4140263e3827a8547098415150079baa1c62788c2cb1fd10cf609f8219067938e672e8e8103591f263e482ea95a315f4568414f8afa06ca013cf11004e177a070c0e107550326064814e86630abc71c411f8802067438683d51b9e047a196c0ab020a06b2070c33101c1061e2a983c71dda10042d281c3065a3a9466d80b9033a1c3407083ab055e059c0d68f7f030d401610282a50fd60c92801c2cb1c253bd60098ef48197004c00880ca8193008c00e80c89e8308a400040278342009c0644e9d8cc61adc2eb40e181c21a8e35182d69c7b0f9c3648f411c7a3b421dcc3b91d3920ce39380fb10663e6a74ec5691d393c560f58f14a0030edc1658e0c9e2b0edc78a4fff81763e6a6eecddd08113fc62c081051fe1201e4038a489b870ed41a28abd1b8631f23e1cabd097e1f0a6d6cdad054903be09580ee9ffb0504030819485bb00ec0c642db83320b6c16e81a894f315f41e880ab14f13fee1f38f409ff3168c73a4f8b9d1a3cb472e85e91d023e2a7fbce8d1e5a175a7fac0991bb53fce1d782ee9fe302b40d748339f4a2cb231dc13b032114e631d8832853b21f4384853905393fbe1da87189fdb011c72146578d9e195a7f5cfb11c91195e36c86568d43188435044738a9211ca7f4c261076e1dea1b2c3bb0e350afe3938fa5023508267878aa507aa1c2c0ce83f31dda376c393836501ba0ae415f820885bf1f1c3bd82df04f53ed61e98fb49e23009400f80c885430e2c1648f1105413f9e011801d01993f961a483229fc71d5c75d4fe185960bb27efc4f309ea1af421a4fdd8d5a159c0768dd89fb70d241754f418b223d027ecc6dd0e053aa62bd8ea88f030e2c16487809faf049c0774fd585a60cea7e9c65b09a93d0e36488088f4b3d0c3d246618afe19827e8c6b90dfd3f3e33282b28cc3198471fc6b709a937de30b85de9ba30e4419d479f8d7213520a6c3f902990b7617182dd1ba209e216dc3b705b50a9e3ea82a68c6f1d4c6fb42af855e18da16dc79f0f461fd43e582da8f030ce410182a285b70e2c16d827881df0f9c3648e3f1491039e07380ef0f012f8e7cd813b17c6119a154c5f503fd0a96154838905493f3636e81431d1631ec28d4fcb8d7a1c127e4c56f01e23c227e3c6c70a313f1611c8d5a80af013402b4fc18f421f7c1754fbd80c203327ddc015003a02027dcc6bd0bbd)))) (q (q (ReplayFast.packedGroup 6 0x29605282e681a7114c069402d8112002401685f50c02114c5ba402d80120354044803f00aa15542a181fd051e126c173802c8113002409480890d262dd2044c15f00c600245828065167a01541ce83a301120d0c1188317066e2622094c45702d5022600485430aa20c442de8443011204a20b5c15f00c21a4c3418ae509462e620afc03f00aa0212069cb6508922e2203ec46908a22dd2016c02d08ba112c5b8402d96be11445b0400980aa00245ed807c8013083c0bb841d00aa1c442aa83a90a96150c0f0846d16ca180402b82e702d61a845a18b9d01a602945ca80090bce00b45cd40a580aa15542a180d30c16126a004c46d02ee083c5b2826d0c3a2e642a5841d03c2150c3888555075218043508b9d02d62d0c30180550f2209c422182e700ae057c6c78b95159a18d40168009173500b616c80551be60bfc57b8b5302f220d2004c02d03be135c23b82d90d321abc42c885d0eea1e3400480a480fb083c0bb8055156e2aac02b844300fa178c3608ac080fb05dc55b80a300fa171c1078aab04da0784300816b1546110c26b860300aa015c16c8177156e08f4429884f10be212431582310d5e2a9c17f8ac080fb07841078aab0c0205ac55181df04da187455f854b083a150c388855507521a84562860300aa015c16c804d02ee2adc2348ab302be08f455d885310a218d43f987fb0d322b046f9807d154e2a5c118817b863205ec1ac423d84da187455f82e708ee01543c8827102be192455d420f88c601540bb846517b62ada0bbc1e10bea08020b5c7110e1e107481d4055847a092c02a40a388d22aca02ac055014605ac1278633168609545ce820f009a0b04181817715ed0c0e181870082ef05dc417883517360b647c142558a96116c0f085430e2215541d4825516ca106c35085c188b22dd22dfc69517110956126842304a9116e126860104ab111c12a424f82d609343198ab684031c44387841d1bed05ae126816b08da17020b5c4570c02106c126862901461c442aa83a90a96150c0f0846d15462abc3508ac5063205ac7c3826d0c06093411382c10d1617a41818abb05b22a5c2f0817b1bfe212a0b5c54b0c02078420d85430e2215541d486a10e05028e12680a280ab093402a80a3954e093c2368b5280ab093c126822700aa116c2df8b431612183c0b5860d04aa20d416c80a305823e0c1008b9b0b96384441840a38022012457b80a310c118361278b4302d60b042f482d91069170e0c188348b7f0154236845b849e093455b8aa31536089c73980d1108e1f0441083190c1218ac2df86ca80ab093c126805508b62adc562862104da17062318aaa88b7116c310846d1739116e136846d041f11945b24055849a015413685c080ab0934127805516862a8c22d8b3c80ab093402a824f041e0c5c54d8b0908b62c12107c24f041e09345ba846d155d083e1138603041e1f043f9824f049a170c160860d08ae2ada306c24d044e05ac22d835904aa0b642f445c39536116c58445c18b822aac22c8b5e8b83112c2328aae8b7b115c5a6454f8a3221aa287c46308d22d8224ac1b308bf3e3c4be89df03962592229c49508a6117c5af449596e211345b0431188ae118c5af426d8e221c3c0f0841b0c02177a12acb7516ca113c55b42498792412a110c5fd1b4d07be3a38efc83271db41b98cf482df0f1c0d6412f879e15d4780412d8b3e0fcc0e1405da0222642002c00500ba302a04ec31706b21fbc04e80d10b7902763f887ef10b603442e140038c66000a017c50f1d71000e31886e90c2a1bb400180190022005c017804b008202748288221044604b456d86850cf609b4669863f206e1ca204ec6ed18d6000c017804b00821ba4378804d009e1a4c04e830b025a111c0c98a0d20a611ac61282e517c104b6096845908d635f2096cc1108a2302a04ec18302f62f0a027ce2f045e08a45f0402f8006004430a86ed0d2637e4007c00f1afa11746b340038dda000c0178693009d01762328d66809f013c5ff845d1821013e23584651ad900be3768c6b0006013c02e846b030618c474484350af231ac37886e90dda1a4c3438d7d1b22417c223883f0c162d2c69c802f000208bc733405d8c623a2421a857918d61ba43768c25181620fc2238bed17a205bc02d83170d261a1c33e905f1846182c3068be105ca08a41ac8e15041d013e22884590d263042002c44b08b22ffa001c6ed00060014349800f88761144627400580061bb40028d6708ba1a4c62740058c2a10fa001c003000a18c421a8e8918d61ba43768103049237d40438de31a6a31d46c58c49009e018c0ad8ccb062e003c12a809d006608a4733400f98d60c5c0ef86ed189215e431886e90cbe003c114809d05521a4c2a7400f82b6362c00781ff013a00cc733400f82b6135c16c83cb021e3b2c65488ff01ae003a002c0030dda0014305809c800b000c02e8631086a125463586e90dda04b41388103049237d40438d351b163624031815b0bce0b9466581ef062e0012096c00300ba18c47448c6b0dd21bb408180871b162c64172898680bb31ac376805c813b142c682405d8206092469a82290c163412001c63118d61bc437486ed013a366c2288d911abe000c30580008007366c02e82491bea021c031815b199a2d2c2808002813b11448308c6b0de218543768693199a) (q (ReplayFast.packedGroup 6 0x1645c2800708962dba003c0d1173e17cc098885300b22e1400385430aa21164563804118ba3a22098c0d1173e01645c280070a96154437881310a2a058422c844b158e2dbc12d80410f1505865878baf073a0e8c22c8259158e2d241a0825b063a2972098c6f109fe2eba068c86100b30024599805901a22e7c116818281a301644298afd000e002459983950a860e8c2a886170dee2eb418682e901a22dbc27c84e3122218c410040d1801e2bf40048b33175a0ba41d18395061a1c4438785430aa217cc2ef84f509c2244202cc1610a96154402c8b6f01a214642318465173e219456340d180b218646a08b9e80b3058400380590c4a185c5cf80d108da04c456340d1975e2e7c5a48b0f0a060c740b185f10df501660b08baf0e7a2e7c30380070a9615442368469158e2e440338d091f5a0c3c6f58ba917462bc428c85e1048e211c5a480d1053e0164106473d8e221c3c2f981a11bf1058639e8b9f0c420584388870f00ce21640d0473d8c4211b421f8ac6830739dc5a44007800e2b1c0c1846d173d17c62778afc8307000c37f8007158e17c40c182010e79060e0018baf000e2b1c5ad818300122ccc0f18b49106a0b8c2328afd09de2dba42cc859158d1cf622c8b848c33118c5b74259801e078c388870f08ae112c5cf8b6f0c3217cc2ef400796b60024599885b10ba001c5a4885f04b22e7c304886308c62dbc0208fad01062e8c2f08849108e1ed4068873d1a162bf40c28b0e90c7217c12c8b9f00ce218622b8b8490bf001c5a4885d16b6152c1ce83a310be01840318af1161e0cdc0e38e0e90bf21745ad800916660e542a183a30b8a217c042400790ba2d6c0048b33072a150c1d18fa70486001c42fcad3007a2bf418281b505c6069c514485d96b6002459983a70aaa0e542a183a3044e214c71a822915fa0c145a482e31f4e01943438ad31bea2e8c14c849d14c62dba17dc03d05f5216e5c8885b08ba2dba42dcb9110b60964020845102062e1242dc469173d214e0048b3310a62d6c71a823504522b1c5a48065007a218a429c00f044e002459987110e1e214c563823904562e7c5a481e30c32177c42cc5f30d262dbc2308b9090a7062c0434851899613c2427c3c10142375a425c1eb04f905760b28bb502ba2f1a41fca7d14fe2a0c2918a1c90631a9c688482f90fa2e1a3fdc59d0e451fc63a185348fdf1d8c21b47959a0e08ac11c8d3e8f1f08ec11b8be08f1b1db402f47758eda4102399c3f50e711ba6608822b1a711abe3b585b68d43340c15f467ba00e1cca32fc7631d7519261b68f768c6b0fd43ab8f1e8c5710f4252461d81322b3a30ac7491b3d1846060823e8c1b10047bf45fb8d262f4a2fac65b1e1d179e35d87631549178e1fc813b195d175e3608aec8b8f19747c245c38cb63e1227dc58307aa3c3c78c84fa8b830f4c32e85d68a3b0f4c76444fb8cba2a6224cc49d0d1a126223ec76708b719747a7445387861db4181444d88023e5a215c3cf061110762008b0288370eec6e58abc875314f46db435987de0cda181c3f31e6507be34180b88253162c0f740218d8a1c1200cc59b0a2d003e007812900420064162808484e30fcc703400f801e22ca127c37d0109003e1278695001d093e138800f0d22093a138c45d08c6112c007841d0d221a546bc400f8252008400c80850252095c094841b001e096413882a988960a3e22b8d7484e3107420d826d9ace118c6c242558b3e09462bb85b4801f003c203869308360944129c44b08ae3522128c41d0836092e6a7817788c63512007c129083a092c225846308ba35e412c824b08c61074225845d1af2106c0078177080e3532125c41d0836003c094824f04a205dc203824a82ef00640108129083a106c3c584fb0dee1bc428d84f70b7205da128c259049f107420d824f1aca11a46b1424f88ae11446b4424b883a106c6a384511a8909261fe8f96847b14f46d0420f88b211b42328d6483fb112c22b8bf882ef22f44988521125504a620d817708b2112c09484570d262fe20c9c463180505de0948177083a106c23684650d2635920bbc41d083604a45fa84630d26300a094c129083a106c0bb8bf508a22fda0bbc45d08963002094c465025105ae1e1819282bf15bc7788ba682ab11bc77841518f4e1472094c41d083611ac22c8d6281eb069c0b980f4821f06240aa40d5871e06b202bc575049101560318250805b01246ae4009805a0154173800900ae035422a844f16c1035655984491555015e34980d4801300b402a82e7001203545578b5f08c21a4c5b8405581aa054413686150c32015402b82d9088600b4004854b073a0e8c2a8812904a6043c19c851502be05ac22c8ac482d711645538aa309fe060418c8a1482bf2abc5c18b3d0b862d320a8c0d502a201542aa85430d1a10ac24e415180aa15542a1849902a2125a094c5430aa21e3a06ac0d5005a00242e08ab681ab0024016846d08ae2aba069c2911f86252a052d00d1296277c0e7897c81133e8c4a589df03aa2592016c00900aa00fc01682a900ae02241888b748113002402a802d00ae00fc15481ff0bf607e41ce815f00c2152c03181c70aaa150c147849d011211345ca8ae516122b3423e879481130c445b2402d82be01840048089005a0294069867d01aa112457084a31719035656e84a316d5) (ReplayFast.packedGroup 6 0x1e40748bc117861c545df81818d1a16e20bfc5d1002e3a24014811b0bba1b140f181e111ae238446d88d50d5a05fc46c842517fa34b41158cf882ff176400f8573097221a46fc844901e22342041c017003e020a0b9c173176505d60ba817f03022ed208bc005005221243b78ea30a8e16e42b885db0bb2174400b85dd0a96045c27984b90a8505a60ba817f02d22eca2a5c8490ede16e40f28ea30a9a152c0f383c707563c8c2ec85711e1a177441786e508161a4c38148498bf6212445781cf112a09563b58254909317ec45781d5112117ee002888c88c3167c00f802510e6070c1fe80cc800b001423088af058a2262230c017003e089c0428005115e39041bd81e303c217ea002c853000a2322127c61918f900161278895000a113e3a288cd089e336a002c24f112a167c42485d1002e007c3b58e9b010a3a2423080049093093c44a859f10a617442ee837d0ed618cc74d8020849f10141278343114a21241a8889910a6174400b85dd004a1dac31985b90e0a12e416086c5016a3df2127c85d080a21242bb876b0bb2007c75088bf1bd616e42e88017003e12e421a843d000a093c6a9485d880a1d043a288490c0a233242dc5711e190d660f181e706b121663aa860c88c3176400f8df888ab1b243f9444f803e00942f680cc889311242278ca508c2326a227c44f08aa3272224cbb9176e11245dd48538ec215d442983d510b206ca41dc19b0b2e20ea42cc017004a3b9478c80b490a7214c42c889103922232429c85910a63d5c42448538ec215d47508a9d1e1a214c1bd884910b315d43b08a9d1129214e2ec8017003e00a42ee81590dca06447e8811c909322bc0e58890908f050c745483b88de361a41bc7611d9d20d63b08575153920ce0ce870b07aa373a149c017004a02c414980b4905f06741f783c71b9d1fce1658fe48f731b4c366820d1d391ed632587b508ea14f42a48de5072618fa3dac38f073237942a0863e8f2f11ec66d478b83fa2fd2059c01b002202ca3c4c5d705ce2e8239ec2cd1ca10d86166836106111ce675186c48e231c1c2b387bc8e1f0ff4421441d8b4a107237cc3fd001d1ad63aa86048d67166c345c7610b691a2601c85348cff00e455e412d878e15dc5e2812d1b4119be6d48ea50651195e26981470a3104b6096804315590b7e16f83648c4b0ddc0c84619905e2002007c59f1086003c0e146078aee3a82302c5771e891516370853d0a8a1c846e783108be31b740a1851a80870234021800e8bc336a41c781b28bbf0f4c7da8cef1bca194405145bf8dae282a2dec06d1bf515567548e9d07220e3c70587390ce208322a8c6d70f2d153e41d8e9a801f003c6d54543801e348a287c00f167113e60078b2489c7003c3594145801e0512005c00f0015126e0078656892f003c4194495801e1ad2246c00f163911ee0078b2c873f003c1cf4327801e0c9a1d1c00f17b10ca60078a948623003c194430d801e1e22172c00f15c5096e007866e84b3003c56d4257801e3e82123c00f1bd9090e0078fa8841b003c7cf41f1801e37ba0bdc00f1c65028e00785de8057003c015409d9bf2174c20f407d8b421b543914059808210ca01cc82f10dd001e03e8039013a001c02c803900fa028c004846d08ae11a473b8b21155e2dc411b8fad16f219fc5be86050bc221243da81f11f4e2b2a051ce770b79027673b831080fb00e43148059000e00241d383950746034404e825d014605ec106807d08da2a7c5608463155617f427786891b1e0c1454b8abb15260a64171827714ad08362368aa682f711b4551407d80120e8c1ca86a7060e18a412e80d1073a11b454f82e508ae01f45578447066e2a6c18b8a5a82e3123442241319baa29aa04ec03900b2001c0b8800f058a0b0415d86950d160e542a5839d0a86143c02085b3026236a422f81b31b420bec277809d010606c407d8e890e7617447c941318a86152c2d98041072a0e74030813105f6070c7238494826315541ca85431b4240ac0984171800e1a5402c817100710346004817b01a22c6a0bdc009046e08c458a41718a1e01040b882fb09de021404ec0090a96154403380610a2e027441b417180822d4404340d1846e08b459b409d8a96154428b839d07460cdc0048395060e16f411b80d108ae06045bf8b3d160a027418b852114e5034622b80d08073001c348803881a32dfc1728b4c80fb2b140048a9f154e0e741d18aa3067208a47434039800e00e455b846b0b7d00e602c807d01a200e41218086807300245948b53168608a40b8803d00822bdc5b282e300721ee43f9820d02f62e72106c44708962dd203ec00700b21a545c4800916522d4c1ca854b073a150c1d180d1030a0c1457b8da10b660b8c2d58a2f00fa069c2238acd173a3e9c5a18339063229d2068c00700b21a545c4800916522d4c2aa83950a960e742a183a303861a2c3408b9501a2083401e804100760c1457b8da116ca125c56682e3034e11e4516420d972a2e240048b290aaa150c0308de305820aec7228acd0936083202cc0070d2a0162106c47b04ee267202cc059048e2e2422e846b00fa2d941068ab6848f001c234854b0aa21bbc051850f04ae010422b878b0a9e2dc2106c2570307010408141619fd2200a051c46d014504c62a1855110fd03465cc8b8909422b9202cc6f9000f))) (q (q (ReplayFast.packedGroup 6 0x14172425b800a096a12cc00504b1095e0028256848f00141234243800a090a106c005041907c600281f08603001418640a3800a028a015c0050055016e02d8e7c85ff0e4438e86a4809b013417f429393b2257c0e5897683cf15fc7e941e58daa1cfa0f1c3eb1b65078666f81e11a7608ac60941e1847208b45f4417d8dd20002068c3d511d100ce0458032809f013c6938cf104562fca061c2291a7d02c66ad8d27045a33c2040c6471cb614d2014c3bf0a6a191c76140278f2a341c67182331a2d00962cd8860803f15c42cf903f0d2a16ca00bc87510f61f7c3c38f04800b00a446481e3002e079c0f0802503ca0af416282c31142226444d801f112202c40618027114a07ac04088a907de0d6419c876d000a1b5c46288cd0e8630d467881a7009e0154647402783ca1db40f282c311360f0c06181e703c20c1c353801f112200a4464830501ca213c45a82c511320af445085db0bb217440f185dd08220fbc1fa83f31152233444a8027040a03446328d270372013c02a8cbc81a31d0c79388c4818707941618017004a007c058889111360b1444c82bd114200a4205840d081e030c0f583731149030e46485d10bba07840688dcf033e15340618b311592225438a81a7039a2cbc57988c506021ce2068c1e3126208141b488a8803f0794161889b058a226415e88a1005223240ce83c702fa233400f88a503d60344205840f1b9e24ac3a18005118903460f282c311360b1444c82bd1142007c45281eb078e078c04088a9105e0fbc06884110d2224b2040c1e303c208141a38cd4803f0f1c44c81e3002e007c0f0802505260204446837309f22f4c3798ebb115201e471441e58052079445082bb056e112444c4293879a041c1498f3e8893118446488af076a11241fe844f0bda233423c87b70e1e15dc00285fb161511e61f088491f2e22a445f834b100d0796457802908c20794227844883cb00a423088c903ca0b04457844908f222d42c085fb118a21742b08db90a8517ee2cf84b90d5d150e1ee88a5000a231442e884911520d146e18ef311721a9c5a78525117d11e6224889b0a6a22f44374449889222ba0f2c02908c222bc0f28449912a22cc0e785fb1ede22320f2c029115e118444c88c905360b1c05788b507a206742ed85d90ba2078c2ee81e70892079434386931066001c2a1816707f222a41028d431a7211e469741e583ca1c041a183510696282c4528af911511c061da88d518f91126014846105360b1c1e88449119202bc45a856b03ca007c0f0869118b61c0445483f91cd604ec3b587b68e03233444c8461115e0f7446483b5069631f4779880110061a9c43e88710ed6231442e812903621b1c45c8701157a0ddc452444f889e232246ac801117b21f414d801f004a2e1c0668cdb119920ce0f281e107a20a62014c029058a22bc01288bd0ebe23140ec84fb112100a641980250052116c44a8891039a2352419c8bd118a22bc45981d9112220cc1fe85c7058d01263c8804909ed0cd63a38a0086673a3c19a432f8ed63a8211ec7611a1906f6199832f0755032681882be812708f40e1406980d2024c064402d8c0200b2049c0cd037a024a2bdc6d105aa0cea266c57b0d721d7c74e86550c961b8437d83910c5a13340514a2d8c623f2a29dc56b08de14ea241c6470905122e0ce85a10996122c56840038dfe000c3824a298972393a41ec3d5205d0bfe17f883c943b03940d44a158ce21dfa3dcc75316ba0dbc36b866d0ce2138c37f45558e961ee435c8554892b0d8c24a484f8ada213a181c3c3060507f622c81fc941b0d247eb4a0b801238d22a5c5710a951ed63a687b4908f0dbc4234055807a015232bc5a30cad21462b88850837716640dd439f87320e7a2dfc7550b7d194e3298afa9263002458a492d80122ca2495c00916650e1e1f18db085b70ef416d420783be081a150c38705410a761f1829c8f030e1c3c042e587ee0b92488caff1c3912561fb84949203066c75b450f879a143a1d1c363074518e61f58638874f0dbc7ec439f874e0e7a193c753064d23fe35c8b4e91d31d2c75448e18d72344246dc3d50e9a3c6246cc3f50eae3dfa46bcb411ef91186457889108c2076446247b790ba22ba0bec1e503ce1c341fa83aa806700cc3db817c91ab22f446248d1868a0b2c7f9445b8ece411c1e4858308b62c3245ec12f000900a60cf870b005122ce44a88c503a622ba43fcbe5045a300a355c36f1f991aa63a18a488b931aac35485c890cb1d4c2a9484983c6079c1b7846688c32194448887f109204f423048499122212443fc1cb1129218e34185b89093212443184010b3a0094581484990ca233444885d90bba072c424887f0dc921264488849068623240e587450ade0ecc44a8ec5115222fc524888110e21c5c353876b0dfd2126464889110ca072c424887f9d8a2252424c405109221941bb88cd0e8a17642ee86e5117e22a4364876b1ac1219644881d51119218e2ce8f7490c31dac47d485f868a106a42ec88d03b62312429c2cb1fb918562b086148893067c224454b8b3616c2224c70d0802373a0bfc5610e8640f208bc66b01823692041c881170d00a61f983c91b9d001642980051092045c04182c502fe14bc42480170052001408b811b1d4e214c3b785d10bba1b1404182c502fe24b4488890111d2) (ReplayFast.packedGroup 6 0x11dc37487190c82232417e830b0fee203424080991efa3cfc6cb84e50ea6234c28f8abd1226240c7bf83d117150c2e17e85a90b5a16ac46485610e32190437484770336227445388d5033622746cb85ad104a011c05384390be60c2c44a88f6861715842d683830e2e1a9c28f8abd117e041c18548a7920e242c477851f089a242217ec5a90b5a16ac46485610e0e104c20c8417114e0264240880d10221fdc17e87170d4e379c0cd88cd11ab24bc47e851f157a24cc2698914914f16a42d685ab11923cfc45388d39efa22ea464c5610e32190437484770e0e104c20c841710de21dc3fb8811090202647be8f3f09ca209446448cd882623263a98b6c904b3df46cb882489cb24bc48a84e51215209679f819b0ac2209446488ef11e213961e88f2109c9232628f84011f2e244c3a983270d5a17f45d548259efa241c47b83d1053211140d68267020a002a185c3770615139620984190d5a2af441284e4917f244c36a87530df5208e45f88c9089a208c2c688d911e5208e22685a10ac21c1c2098419082e236448d891911e616040578db90336241448787f70daa0efc356882310de139438b80e50e82402c6d048c98a5624ba45fc8bf0c6a24cc28f892e917b22f4462489d9be22272462c52511811c662098419082e11fc408887705fa1c6245fc91d0a3e246a45ec8b50e86162c2b087070832105c45f81b1169e0e3c1d686a71f2e22f438b48bf916a1d0c2c588bb117e04f47cb8f99071e0f641fe84d3119201b4066808d036614fc4628e6091931d0c2c5851b118b1b1c398888110e2229e55e88a6917f162c2b087070826106420b88bf1b723cfc04c889703361fdc2d5880d090222da45fc7430b1615843838419082e229c55e88bd90de1fdc45cc19b112d22d6298888e8657168c265857d033a07046d485e104ae0e7419548b384c2078a374c6470dd1093e1da8745049d22be3af82430db23aca454c5a304e20fcc6ed8727114b010c0e148398daa2192269c13d020e1892080c4d3028e040441c48a38ce201f2450c415082e16242534887910e2e1a44dc10903623fc47be839101522d5c005802b071e03e607c81be91330ff419481be912b002c2224891878e3ca2446c1f10f3121761f0874506a61cca42cc3c707e61182419c23f118d10ae1b1842a8ebb10042d28b4102dd0c9610283248bb711146ed87270086336a11fc23f0a42176a39fc4b91c8108fe3ae873f047e247c42d891a8ebb08fc3ae88cf0b3a3a8a3aec23f125e1b2e24386831c811a2e3ae8604847f1a2c365876f047e167c0968e9b11d508fe2ed86cb047e23dc47182f910b908fe3b788331c8212c442c8577078e0be478f8ebb047d216636588929067176c294888e8bb7176c46046cb8bb61a2c36585850b223a8c49446cb90661a2c72084b10ede216444688f70d9615d456a8f57047f0fc411f46cb90b21a2c3b786ca911b1dbc78986cb912e06643848419082e232c2b787bd0d960af445148598d16167c75188ba90671a2c2ed88330bb61dbc74d859f10b223e442ec52911a521660e4888e909f1dac54e4163863a058a374c413082e15ac77885348bb7166c2ed85771ecd176e2cd85db0d161dc42dc88cf0d061cda345c73f1161176e39f88b10e12166c01286e90826106420a8417116e224c259868b0332165446585db0ff2206440884a508fe19ac32388a3056a2272424c5750ed216d2374c55b0b6a1cfc374876911ca15b448c46e98dd223b42b68924885f091c015842f09e51ee60238db48e7f1dac793873f116d1ede7348dfb0b96004421a473f8f721cfc42c87b6908b10d442847b78f6e1ad439f4833906614bc29489289067237429088de8f2b1d647348eb90f291ee63dc88c10a4222ea3dcc85b0e7d1e5e2b887650b62151c35c8e9d20ae211427a473f8e7e20d439f87b9112e23843cb473f90661cfc41987b9119e1edc7be8df10132232c2098745109223bc2598482909315ac38484130832105c0cd85990ff2204425984809067167c3dc882f8ae23d9a23dc3d10e4a029c6d080ab08f51a2e2ba868a8f7710cc21880110f751ee63dc88bb0a4214bc2cf876b0b6a14fc460888f1f3204f43fdce610a2e1b6418747b991761edc2bb876b1d42148446047b7912e1e5e0e588928f2b19c43fd473f912e073c44747398e8a2e1a399cdcb0a691c766ed90310d4108fe20b8917121a030411f8ea112511c3e3848419082e16447558a488e030b346f446f98b3e15dc2db46f39aee1202374c56f0ad6239a365c5970182105420b8819094e1abe25885b88cdf168c76a461590e21852144c289016917ee6ad8c19045e34fa2efc46f120110ae166842a8bbb19743a68f0e8bb7105c20c87bc8bb3167c0a281c28ba30f5480e45b38c821d04787455584d6025a2a6c3d10365150e1658f088a1f0e5c6e944e38eae1cca266c7550ff5018601d80611c6e0c0472441f385d207ca24dc6990d9507ce6de81f2800b00142664497800a155224ac0050f71010e0028042891b00142ef447b800a1be2007c005001d11e6002879688c30014337412d800a04b2100c0050401113e002850e889300142714145800a0512005c0050015103e002849a8817001424b43a3800a12521acc00509190ca6002847a864f00141934311800a0e8a186c00506510c16002831085cb)) (q (ReplayFast.packedGroup 6 0x277409c89fb07c2162c0ec896303b625243a489a1077e1c1c09880f913660b1c130875d06fa02044e889c3068a0b2c2048b5902c10bb64fc89a10262155c4fb859f025a1dbc7518963060627bc17689c28aaf26842ab89630332075c4a4837b02620fcc1df8707057a0b143b689b3131e3bb418182610722270c0f58be313a208141a38ec10cca16fc05c874313f516fe6938e0519e1155e1e389a102620af4162876d1366263c1818ebb1386061c71c89d103d627ec102874319c60c067a4821d00de2132098c13112f60c044ee81d313ee072c4b183f18ec2060478743018586268409883c90b7e25ec0cd876306f62b5475d8ab907b20fc44e889fb13660c04384826113ee07344b18f6d1bb63c3c4e180990c824002180c1310dfe2aa2098c5bf12f627e409889fb0c0a0c043c689dd03a6072c1ef89f712c63dbc6f889c313de155c20d478d860227e409889fb0b7e25ec1e28f6513ee0734411430193f204c44fd897b060227740e981cb13ee1ad44b1430193f2268409889fb07ea16fc4bd86350eae258c7a581cd0602270a302c13113f616fc3a0860513ba0fd476e878c8c0b1d0409889fb12f6074c0e589f70c0a258a3c6c9a1026227ec2df878d104718d44b1478d8e8216fc09889fb07ea3d2c4e1897b039a0c064fb859d1d463c344f785731e76279a098c5bf12f60fb4411882b0f1a27740e989f71ede270c0988df1060227bc20d8343068a0d444e8898f027e3b7a098c5bf104625ec3c689dd03a627dc7b789c3076a20ac1f689a1026227441a28409100621c429a8a2913cd04c64d0897b0f1a27740e989f7105616fc3b5836f0b721a4c25c870313ce1b1c09885348f1b0b0c3c689d10b7e208c415837b13420f1c3b682c50822263c1cb8f73138638e4419c1eb068e33c23c6c5bf10460f1c3c6482b904616fc4bd87430e8a27dc4ee8f6f1bbe390415e82c3058a270c72e86831366033c4d0898f03d619ac0608c5e904725ec4b181cb13ba073441189f6904b26844b1868d0972279c05b86471ea9208e4b18e41057a0b0c341868d097226cc4d089e7016e191c050866b1899176633588b28b7f16fc4bd8949039e27740e48963078e07444fb876f1d7627440a9812312f6073c4ee82bd1366033c0608c568b7f1d044bd8949039e27740e48963078e3aec15e82c513a2054c4d980cf131e021c09180c100f22ec22abc3450b7d04461e68bc50aee2b640888557160e2444439455787f21764046884285db3cec2ab40438e4e010c6ed413983a625ec0ed89490b4a36dc4e885ed1366111409981d912c615843a483b505da268413080811386370c1a289ef18fa3df409c88030132279c3e386471f110bb62d28db713a217b42228cdb08020f446f889ef05da270c31dc6ad05960d146ec80e5168206b2176ce831e7e023400540f98b161d1c0e9897b03b2258c0ed89490f12270c1fe82ed13a203e431d89ee81f306c47be8109072202645ab80f913ce1fe632385350c933a44567463b868a0f8420d42ed87fa04ec1b782ed13de042431d42ed876a2af4356886f10ea21f43ef8efd0d8e192419d898f059207ac1a882ec8f132ac479f8db913de02644f384b508de120c26e8e848ebb3e6c3acc0bb1f29020679f8db9013202044f3475183b625240ec896303a625ec3a38df113de1d4433f89c28ea302bc4f383eb1d06370479f853d014e002c0e0871981761c3e33584b51d690c2e0ed894903b2258c78589ef1eda270c39380e503a625ec3a383eb015e279c5c3866b096a11bc18588810c361f7405d8f9b09ba23444e846ff8d1a3902374c59f109111d62cf857708021d6474a868308e916fe2df89d08aaf279c2b984b90aad047e3a8811e8bdf336c2d284010e1a067c3ad82c30bde41040c38b77055e0bd43ae404983f23a3402446a58ed627da337c2b71365194e3b78eba8a131d5443180b889a31344051441981763e6220bc74b0a1110562fe8430847f08fc41981d703b20734458888f112e0e8455088cb1182161c20b8757088a154c0908414882f08fc0cc8417083220cc2b181d91162073444b81d7111e0e844658707154223042c387f90f06194c467870f11563e6c05d85ab1141105636384148ca716b441941578dae3b8c2a3860102ae1dfc338866d041a38fc051460185aa3eca2d4c2d1086e1aec1bb8545841a1b6437f45098e163cf421b83cf0d7614fc29e86550c96151418283970d4a1c8c338820c89cb0ddc2eb8ba10d82180437f8705060a1e24319866d0ca61e42002c0050caa192c245c6d90d9e028a23cc66d0f69105611f856f0e0e066420c8415082e142221cc87115690bf61f985a3114a09c211fc23f05fa231a07ccff101520e5400580f8861b04fc1ca41ab8356044c1958043061a01b433741c78b46095c0e34413865236a217ec89305fa14ac45d4395815202b40154139888a336c09c8f7d1fe211e472342fd85fa2384465438383620e3c7cb430b9102203c7fa882a85fb22d445e85610e0e106420b85a9061621bc3fb82fd1176147c46088b9089a233a17ec8bd05fa06c47be88cf116e0e5424588c486170c2c2b085ad03620eb438b86a7169e2312185c2fd0b5a208c0e9830b1b7222ec55e89150a3e2af4489844d11e10c2e49388f51242113428f892285fb16ac2d685a90ac21c1c2098419082e) (ReplayFast.packedGroup 6 0x251c07489c0891b160c36c8509091917c62f88e77108d1c061b187008ea30adc4d6474f896a2512296c94f0a5a27d238ec94d0a5a27ca37ec9db13c22af44de46598cb22b42371c53f10151b7e31f80a28cb33ba45a741f783ee2cd432c41a18dc61b7c0d0428d851a17ea369c3e10d9f0fac53445098d9e1b9c284444989961124245842d20a91426284883c866f0b4c19b4137828204da2abc0a70aad0c7e1cc8ea502f5051e2d183fd1b52070c0a3832884af081418f40698b4e01a412b82c308bd124e26585790925136623784d908fd095e15b82568ceb19d44334137826e00aa34fc96f03a224f231dc94503a225da2ddc1d112e115361f480c10e1d0bde09b80fb0321079674181e4859f05ec1d54257858616b4034900d053a0794034900d07a206c405785c704ae168436a87531dc61c8c33282cf03a625e44b7897112fe370c4b942cf935a27644f089db137a25d455e858d018212d42378ee684af095c4f181d31301095e12b81d312f225bc4b8867f12fd095e4d689e113b619fc4de41e5820e0b3c79f80a7005605043124069856e01a2079c9cd0d9a26fa066c3eb0e1d01a616180f3019a01a43a081e503b61d1c306894e83cb1d040f2860d13c5079639585c7066901a606680f3015e0f447ce85a3033e095c0ed893d128a25042af869f017615344a7870d0802176c2228ea5129a18ec49f80691682162425a846f035a0bdc2dd86411fde21bc40b84ab0cca079231dc40108c2251c2ed863b12991a7e7ce894107a2168c6d481c10d3e0e640a3814b128e15040158fa501563a0c4a681ad127e1ab407282cb068a37622a6c3dd015e1c644a241ab8356368212bc3d10b46250c12b89e30802118481142579286095c05d89ad1f3a272c1f180af0e56195a12bcf9d1396168c6d481c10d3e0e644ed854104ae3e9474189e10d9a26f22a0c0a7012e15042a646cd8692214a352c0bb0cad1a7e53c832a819b16b406643358d3e1d2419a469f93c61d0c4f040cd81e60e0c057808d0d8e3e647ce869f09a602ec7cb83d9089a195c36680a7019a3ff437786eb154a1a92366cddb0d4b1a944eb89b913ea27246e18a008d4b162c398888511121f543c386a5135226ec4c382050cd60a92352c3af08120d441a289888caf26b44f1870f13b1023614e8f99027a146c32b8e6100da14fc015808d0a991a7e14e8f99027a168c1be8ba5032a3ff407d802b011a153429f85171d2e1462079c5a701e60ff47cb82b5011103ce16080f28cdf3a5c73a40f385863e8c7ce8f990176113467580f312ae25744ad8969040a1d1c33740f385863e8c7cc8f9707b204f42268ceb1f3a168c0ec89cb135a278c102858b0d3e03cc1a18377137a0b2c35289e10e863f244ed8e750d8e3b4a352c5c10a3a1bac7a6469f889a278c4d68f9901761d0433740f3832a03cc0c8466f8cd636b45c34663803a004408d44e3860a19c427146518eca13ea248c4910b7118f61e98ea887ff1d341ff462387561a7c68843ff8cea1ed47b8853d067e1b4c36683ff041a38fa302ccef0609172607288d087ff0c141ff45bf91c21c722abc0ab005514263318651014511ee31186e486d70ff413283d1053a024c44c832900163b5c6d44093826603ec04943578eda3c7a196c2cb1f910c2e7d885c51ec50bbe2128480821b04340c842ed9132151c07d8c8a853b0f44196429586f61dd209cc13902c1087e10f85d50b961b14758428d84763d7a142c285051a0eaa11fc6330df908262bb847a840f08fc2e440e7847e039a0b3c23f040d058611f87fc827308fc3be4131847e1dda08fc3e30fe504461948f5a81f31994018408185963b42021c3f50eae3cca00fc131003e02044fd844519b6010c4b1874f13ee03e40ec89dc81f304c407c89490742007a07cc08113f6007c09881d703b6258c08f89dc810304c400f8835003e1c2c098819f13ee020407c811113ba0764185896313663db43938ddb052a0ff420580fb0d3e059a088c11101f302044fb801f1292075c0ed89631db22772040c9f7003e04c407c811113ba07644b18f6d138602041a289d11f36170c2e84081803e04444ee81d912c61c9c0728f6d138626841d883e101021024400880310fa1f7409486c710620ec409882f311a20bbc0f589d10592263c09d83f906d60cea088c01f074204c207cc9a113ee007c4a481d703b6258c4ee8763003e376c04c872701ca04c41f983d504122a9478784110c7a263c353864106863c544e14081803e04c43a085af0e8e2774162830307920e84161898f1fee270c4a489a103d6075c00089630d1a3c3a00fc13101f227dc00f850913f5007e00f80f90d49007e04089dd07c227e43a280f913ee007c09882c1056e263c4d9811112923b1481f89d113de0d2c2b38dc31de6270c35383770005044600f82b713660b044c7808113ba0f844fc8745076a0d5c6ee40f98102277400f89f9027227ec3a8866e81030b0c00fc9f905da277404089f70ed604c407c85091d8a007c4fd89d113de1d141f081111ede217c4e14111904a16e207cc9a1077e04c44a481d512c61be425c868313ce044405c89c310ba27ea040c9dd13420efc09881db0ac21d2409c81d9129227ec4b1858b07c21e244e180f9010226cc163869104c21d741be89d1068a0b2c2048ef310021a9c574829c8103))))) (q (q (q (ReplayFast.packedGroup 6 0xa6426084c3044a365c0b38d2e88531dac2cf8e9b0a42251a104c0b7100a24ec620864717de31420aac139106a1dca09cc76b0b7e04e42cf83a50df23a6c258894d129e1d140aa872504120264213c947127a221c17741558ad624ec4a386470a6a10940aa41398b7e1dac2bb8ea1003e12cc237894d0ad63c344a78139056e24f4480893682731d141da856b0e0e163c237843d0966222c49d89370c8e14d40cd867b10de21dc3348667102e1fdc40884a7098a131c77780bf017a109c21481388b7f3b942df489d8c8e227429a460d8b321832450ce6d0a69227657a8876870f31f440087d10fca0e1a44bc84301763ad244ac58f1ef10bbe2b2846f09660bba449c59904c21836335860c85c30b84706462b8b1e11bc259862a82a3066474f84bf02a11ec62cf8ea28a771ec429d488f81ca0e2a433c39304d62c32431cd6908ca30323c5c20f0f15201649a80a112751fbe1e88460899b1b5426647eb8fd605322f5c805101107ce2f581f28d231d4c3f7452d9db214b21e7c4370d760f3c5cb83731eb20b14348485f87863aea12bc2cb04ad21761fa86d71d760da46e84859824e049452247ef859a0fec36b8363067e1b42391c26105960edc0f5825720121f9a11fc3cf0d7610dc1b182cd0caa192c6d78259047d19c634887ee8ba711e43a6851d0b8214f467785d30d621c8c33880a2874b1d4c2f683a4908f0f44423411f824e047a429c52313b5095e1f18256908f10042d28460907b1d4c77146a584d61a921c5c3af03d63edc175c38b05d510ae35d842a84af0d3c12b483983ae25a2418c527003d0d7e1af8f608cbf0f2432f482b8a4e162400f474f9f4a392c39346d18e060cec19c86330c5a2cfa2c4c0070a622512003c0690b121d040038f810e1e3e8c2df83348b1314c43a786d10b46001c1fe8da9017601a4298855f105610147d1893b0ba21624237894d0c8e14d44378877102e2044253844b1ddd20ae15e894290470ec41d789968e97169c15e80888bf317e42fe904c8e3b1bac37146d18da2001a296c3d50b06376c7d287271d5214b2387c2bd000d1bbe4e48743138d1b4615e900c8d4b0fdc713464992a202844b6463b88463bba300c4251ddd03ce05d8600800f001c46c80f28547191c324414d87c60a8a079c0f3029a27b2079c14d000e18ec4a28f9d0b46075c4af88a910b227ac4f2874308a603ca151c2050545183606081e28a8b02ec066414d800e0534306893d0a8a22a40e8896e8c1b05340038545127a07444b789b9136e168c7ce88590e8626ac4d886cd08a626a22a2c93d03ae255a0a6c0070b4e1db435283c91e26151475d80690b7e034c05b82c507e605347fb86d1127616b430646d18232075c4aa895912a603ac368895a8d4b1c3c352894d0e86253a352c70f000e1db437783031f3a01a4352894d12761c1c13083bf0a6a253c4a0893f126a21bc1f582cb03321fd2387c0070dde01a40eb870f0d4a1c664b4874312cd1c3e00386ef00d21a940eb80070dde09c405d80cd12d11bbe387894d202e1d0c377470f80d207444c0897f12da1fc43a180388c1b24d44a0893901421832377c54d126d1b4610281eb1909151635d82d10fde0dcc2a24325869e0c92367c3eb0e123c4217acdbb05e91a961e383f30b4621645f38ef51c86114c0e18e4b03591a865008535134d1a461cb8dae8c1b081461c46059f5e255a04bc17b012d01860308e708a771c1c29d4601896a208a2e9c74b0c09138e2e984e28b531d7c2d444e58ea6139222ac3e708a9153e3a988a289931b4430041578e9a055a021c3c300850e1e200838688ab049c22a44418ae2153a12ec8e10d41077611b81dc82c31d4c22040c989920582002c0051d39001e806800703b624f400381db128a001c7ce883914de076c7d180c90c1a253c38c825c8c1b1d043a387490c1a2882064cf9d0191195e1d88c7c8a5b3ab4818811a800f40347ce80070a5a3e8c3068f9d13c61b3c32b86a504b9195e29683348bc3098474c452da01a3e747d180c9800e376c1ea85831d5a3aa403480c8865720543e78f7a800f001c05d8741065626b44e583e30ea6195a195c74103b61df449e89450e1e1d4c4a740079f46001c806425d8b4601a46d4838f04ba15f419580131619097638e852d204a076c49d893d128a035601c87f0812312d44ec400780d2168c0038feb01aa0702003c741000e1a4403482c70b460674813857d038217840a5809104b9145616886bf0145024628685590122027206ac2fb01aa36a212ec741000e0674265857d044a14542ac86ef0dce416c173825c8ffb1bbc28d46a3937203044c0414d9e92053216ac2d501450d6e3558dbe829b053477587fc859f1a8c167422586b60892412c78f1831208e2c48ecc901714f473c47fd829a37240e347fb808200f427947f380c6019c76a45fb8a821462061cd391e82355a058c0b1018608c411b8ce2851b17ec1468bf30466349a3dac0010f6a08dc1148d368f6b35541168d208187030c68b45419a821452010c69d0041025e0158557012d099e13385408f1b11b42318bf68f131afc31887048efb0f6c1ee89aa8eef162423784b5094d1dd61b780f68ec7146428a81411a1111267fc86d9089107be34a81ee8ebb1aac31983a68a1304f42d187fa89eb1b1437d4247848e13d2075c0eb12c2) (q (ReplayFast.packedGroup 6 0x45405589bd018605fc0358cda82ff0e8437740c3802a045405589bd0eda0dec16289870b56030a035cef51676336c3a080b905620dec1938631058a07bc4c381f900d5030e1f98eed07222f8c180804f09d602c434980c2802b0e9400a417d9c96198c7354015815604544de82c3015604544de876d002a411c296810f927e075c4ac406b8b5e1ed200ac0ab022a26f41f9819f00d60da41bc8301021e1bbc1bc83690eda261c0be8015004d043e4138fbb109a09c4087401583f207ec00980150b9e103416b81e282fb39ec04384b70d2605f2035c1150dde045405589bd0eda0b144c3817f060207dc0358f9083ef261c0bf8fab1b8a1c0a0f1c00904de07ea0bfc087009f013c73d828c822b04540bf8377064e1d4c3c4417f874a045622980ab13c6045405581e302fe07dc5cb833483ef107400f83350cd607dc10489d905de272a20ec5a9066905fe2f18377034a01a438085a913c2266c4e5866b170e220444288710faa2e9c3f8817f029a19044ec86a71316124c0fa8f971f3240cc7298443170214220f1c45312ba134c2f141158156078c229894308a6257441881152045105e153870e85fb3abc7c842a78b0221a417e81b283c702ac0f141f78e8215fa0f1c1d708a6250a06ac261054d02ae30d81d9015603544d48f6d12ad035605581d90c3603544ac85db1e1627244e0866b03c6171c4cb41e38e8e162c13081e3017603e67cc864281ab2e5c7b681d912aa035420b896881ab09847b6837703b2162c3a381f7003e19ac0f180bb0a3e2584361849f206902ae0ec861b015626a44ab84d31562007c28f89b08157076430d80d500d2007c05589591be2147c4e040ab83b20ddc05380f9015625a207cc1d912ce0ed43a4818d12b601a400f840501f20b0467540f98696055206ac3dd03b2186c06a89c7132e25643a484e51392336c05d8095137e14d443787d101f2395a04ac4450266336c22685a50e1a067c2c0889b083a02542ac84210c2b173c19344e584c2271c3a484e50d1226fa272c58b138e1d2433581e301763e6400f851f1136270206ac61b06ee03542728db91e7e3704687853d16823cfc04c8db9072e10045618a01134e27b435387b289cb07644b4844d003e13942a2c51f12c1035630d81d90e8e19dc2a280d51b8214f43a383cd03623cfc1bb8b41072e2b0c5c386a71102185454640d583b21d1c4b3895501aa257a2a2c4d31f3215144af46778e8e162c0ec8db912aa09840fb85e38a4a007a0fbc7591f3106361e58377033e0fe416685e316c609a412c40ab8b4a0ddc19386bf1e7207da053c1071e7e2b6405580a70a7a002c0e08fbd031919c64fa8a49139d19161be82c68c5739c40cb461b880a186c0ed8fa30bd2340c4a6457f8afe3ab230dc4050c36076c7d185e915623e7432189468c37186c0ed89408c370e942f4840503b63e8c49e894f0c360d2c49c862b04c20b0449d462b8e922ac44a3862b0c87147c00f462b8b1616242d1835902961d640e0461b876a1d2430d80690c3f055400f461b83b61d2449d86078c32195a2f4c1db127d03860cf870d080202e42a98cdb01c211122dfc2cb07c63fa430f45b787d23b1a217c579085d0c0e72e830281cf039c0d445b3826a3f5216fc3bb0e0e21c416f42a181760a82262c4c517be344c1198ce0899f0e4465940e38722038a157c01500220562070c2af01c11316262822d04722faa262cd3d0456305211dc75710b908be262822f046208ec5f4422f9a7608bc60944c7898e1e3443144c788ba11a42358bf8898b35645f882331a49130e025843487c30f8451e447986de2f8a182c57f0ebe196c26a86b11e320e3c3308479060a3be405142d385a603fc26744c187d63da224ec3c91eb21aec33844298afe3c6a213cebd11090f860f58a34860717a4796849c85df3fec40d862a853314247cc423f9d3e03c47e0422591a209843f087dd0f96200c13f85b30cad08263af823e82bf11bc384856d033212fc3de888110321cd427f84ae82ab0f84403413986964012085c7ab06e903f607e810b0055026e4a5809b128a055409682c302721dc4791815f129a08244a3415f8b3621220aac945044a0a644a781390ee23c8c4a3859b126a05544a6815f056a05ac49d8f3b127d057e25987711e46057c161880482ab0af47728aa902aa033c737893d016e201433b866b184d0a6646c8138844b04e40b3c7710c0d057e49b89471cde24f42cb846f1c9a0bba09cc94502721ec409c857108de059c4a7893702be007c2b584b312020af449e4167890e1a0c749415f82723c4c4a64139928a04e40af8167128e0b0c3b88209926a24ec79d8303127d059e09c815f128e1dc421282c3126a02dc402893b1e7624fc1e18373203e3aec0a98e1b1851057e00f8771057a0f1c096815f126e24f408b8ebb1281057e345894e8273057c0b3894d0ee23b9455486e9100a19044a3801f0aca1c24357813882cf2534770894e82bf16fc4a64139926e04e44a341558aea1da42db4139897e20ea04dc09b1285027e2bb832e8137252c4a281390ee605544a68429003e1dac750853f1f3a25042cf8e9b128e10941d2894f0e8a082449a82b708de1d1421285b90962057c32186450c8206642ca8f9d07c2167c49e84270cd62e1c04c809f0136186c44b888101760e3c1cc871110e6) (ReplayFast.packedGroup 6 0x162c7cc80bb1f2e09241ec8731110a1e0c256866b0eee26ba0fac0b90a4a07d400f41ef8a4a02e400f8aa1070607ba0fac13d033e15e426585a3089219342388538826704242be8e5f09e61af481c40ff913203fc0c84115868e38f2066c3af020102e615080b9019a045459d813304d617bc4e789b113b60eec0fa426b8bb629c453383b70bde09aa150c115016a2702135ca8103ea29da08ac115019907d61a28753070d04ce2f680cc812b038c04a40cd817204cc00a80cd13ea267c4d883eb170e19ac44287d5052a276c0fa8e570832007a0fac3eb076e040472b8fff139d04ce06680b901c602d407c89f50492007c4cf89e513e61fc4437887d022219c207cc0e307fa067c38587270b06102c1ea80fb161a09ac31140cd86520bb40fa80f90a3e007c05c8f991f2e0e3c583853f01763e7455086d3002a162c73086c70e6222044388abd136e03344f540f981720bb42e880f8822336dc09d836f054214f408282dd035d038e7f880e30266044400540e387fa22640e180fb0126151c07143298652190c55089e286530bb405c851f003e3e641248f9d0ba2005450089b91b86275a176c0b90b02190c5508f991f2e09247f3838f03660e543228ffc854336dc09d82ec851b1f4415042899542007a0fac2490c8504061a28154817302d4080819903b207d459d8289133e27044ed89cf077a0e8416589f30e0e2cec4e78cdb01761d5c05c8b770cca385c4d84289822a07d608081d903ea276c55085e283eb07640cc80b50a3e007c7ce8aa10492272c0f7899b137a26b4041c6cf010506b67ce801e822b113432141018a56258205ac0b50ac615742af8101022a20ac5038ab1143d045605a8115156240a208ac101016a15742b090290186179c4f94101816a156c6e09028816b06b405a80c30b12007c415828d1f45030e7d18ab105b20bbc80685a70202007c41f81db051102d60fa80b51b723cfc6e0853d06ee0b6400a83fd1b5239c406140b583ea2ac408a82d9016a001c16bc51f12f102d60fa832b1b723cfc7d89031020e0ddc05a8159032102d60fa8f3f1b720ddc083832b032e00ec05a826b1ce2370429e853f079a0b4431282bb1ee60ccc1cb833483eb06b416c8f8f002a0ca43608b1903ea0b5a194c1ad05b23e3c00a83fd1f2e007c28f89db03b225820f7c96903b2278a0d6c2d9035a104a0e3c839129d06b616c81ad057a00520d6c16f03de0dc41e1811505b2010c0b581ad0eda001c1628f4b1d7613f41cb81c70d4e0ca4437887d0a3e29445248a4683df114c08a8371073625fa08ac1b7039a07440e983a303de281408a8ab1084107be0f7840d036e0e8c0e984291e7e026408a87f913b110a61d181d3133507be1d181ef03a62782210c58914f9107615187f0881b10341d1c2d90746104e0b582ee874705bc0db8291039a0b640b581ad0a8a001a0f7c1d303a206dc1d18413022a3db455885891432147c0f74413874610360db8f8e87470dcc1cdc2c509390e0651182f914750de63a98f70866b0acc340878904b50cae08383cd033a0b341fb82f506c10ca6276903d144508d611a882517e508d611a8fc519e108d611a878f1a2d068e0d186a4863f3cfc6dc90311f620562061c0c5018e030a07ec0fd03210b5e1fe8b7b093e104a107c63105ad07f62c0879d089d064e3c5820f03fa064a0e3cb2b038e09bc58f42f59cfe0e8a0e3d01b165504061fe810107020ca47ad81c685df001c00a852705220a3655882898a3e251a140c53b0b6d09be2e785cb0dc908263b6885e800f001c00f41e38ece0f3a003c1e3015609bc10481cd08ee001c718806905020a240b7871885130f0c23b800706e238c40e68069050215341f4819b12d2269c0838f3f04c20264146420988ee001c71883710abe0f0c055801500d20a04144897f13021c1c1f5874312a206641e0896d201e098405088790f0a28741048534851b2804350870704130efc3238208851301a423b816f000d0a0623b85a9000d09be0f180ab050209bc0e6828912be01a40b742899c6207346dc90470e3207346dc8e3100d225a4449895484df0a042c481e3078602ac00a85a700d2411c0e880d31bc2184c49d894d0b023684137894f0e86224a140c1e3002a0a044bb88d905a201a41b883c31b7210a44bf876d08221e24162839707320d6c71282d705120a3216bc62d0cfa1a1c158ccd301450a3614680b1164e17fa144c74313010a060f183c3002a169c1b9876d08220e5c0698b01202909c6319870484df0f0c38683f50eb6168439b82f50821078e0f1801e841321bc43b87f50f960b245a3828083df20ac50d41e383de02ac00a85890b52078c19a826f0412074c2c485a91f1e01a479f897f12da026444e426f8b12078c2d48335041225d40f1854d13c508264ec81d312ed07de195848483df005408a41e385a21d4c36a854f00fa19b428a80a30c621bea0bfc75302fd04568068db91f1d02ae4d480ab002a078c16181e302de04520f1c96f03a626b20d6cba10bae0b143c8416f87860ddc083835702de0e5c1628e0882ff0ddc2a7839b00fa19b428a411592de07344ab40c381fa065a022c045011e0a22055c69f002b02ac2298015135102ae00a80ab1359005608a80ab137a0b0c00a406b833e0a741e880931b6e3ce418f81ad0756185472a4015802a))) (q (ReplayFast.packedGroup 6 0xdc00f84610a3e284a0ecc95903b226f206fc06b030e26f40e9897080d701ac0c38fa301be11342f140df80d6061c7c7406b80d6061c2d680df201a37c4000411b8362403206fc2d90b5a07bc2d086d500d20e2c00085810ea63dfc1c7881d1b42392c08d80df0a3107be1d181ef003d0e8e0c385ad074601a400083a520190e8e1d1806b80d60e921d1c187003e16b48068001036737c40d9406b8802169416c870d0b5a00041b5806a873716b40578000871716b42c4806900010e261b48f8b19e10e1e2d6800112750cc61fa87571db5061e16182bd0712236400f83c7058a0e0c3ad8387030e0e2c01b8581036a3f8c2dd81530b5a07441988973024e32da1c5c383070e24fc1c483c7058a0e0c3ad8387030e38e480980cf0b5a39bc63081eb12750e261c4838307490e261c18290870f16b416180b4870716b41c0c2c300010a060cd828082df0b0c0b743718c5e0cf21adcf130f3a116a011c02309f509761b7825915bd0086010826f0e0506d672e8e810369008e011825c867b0dbc12c8702859f03044db4093833e0f44752829d01260b3a19ac99f03d62632040c7eb01010cc64b681eb12d508ee36b836907ea08ec75d8b3f1b450b7603e866d0a9e168431884d105b902061a3808085ab2d743368a1506de1b5c1fd8f070aa21b4431882d4835f397474081ae85e70edc0f5835505e50ca6165826103d608141a38b130f4908fe1db81eb047d0a8e1db82a285ff151c17f432183d6098438383e305960d1c79a87150f490bc65b985b685df28fc0f58a38847f0b2c1a3823e838337ec1b3806d037d002e00581c0844b0d141d78ddb0e4e0264072822485d711bc44a880d0c0104ce0998f7c839b012417581cd14050bb630c82d285d7012400a8a0885bb1b543b1807c85a70ebc77d411585960452153c5670a850a86824879685130ebc15041fd956207f2142c3c7082d084e004828483e7167c3f740b9878e0a9a02ec5cb09c5012616c82ee800f0b64003403782b620aa00bc3d1183d000e01b81f28003000400181cd0511000e000801704260be420280b905d60e02000c003039a0002001c017058a02d4109801706f61db40018e8d05f202e402e8e250a4a20cc15e801f0d56256a000c017058a02d405c8971002e0af405a821300921db41bd82f9017238940f585250b56007c000835b0d2602c2109c213133e084c16982ed002e0bac1e3876d1d760af4162801706f626544cc89830a3e0d1c10282dd003d0bb605a899685d707344aa42dd86b6349a169c213051302e44b642138a56005c10983c706f602d44e0876d058a3aec71c898d1066273a109c52b017225e40e6896082530c8419d4091a08e1d9c2fc843080bb25c40e68958802f01744cd82130252017400b828913c20b4c16e89db02122b443cc84230132024424142dd8172005c02e812904262784323853510ee204443787070abe25d40cd858d01221362169c12900ba084c4f0853510ee204432382890c860b4c4ed42a384c209aa109c05d05123c2c29589da8367147c4ed412980ba005c4ec40d1876e07ac178405d80ba02e40d9405d83a60b74068812904260a2405c85a712fe403c323887510ee21ec3ef87cb0f0e0bac02e837d03220424151405d876201741508351071625cc072877485d70ec40a182a112e50b7614480b91e160a8e2958978842b0bac13c4213817202d44b8412983a6084a068c1d30512085408487990132084c09480d1017225fc151900e85a7042430e879885430f6c8224213802e02e44bb4129803e08541448109002e02e405a85a703a6260478581b10f3225dc4b8897f201e0e441c780990c8e21bc43b889d10fa1f2c4b786a9025225cc363836f0672084c425805c842b007c05c81ef83a60b5a00bc0b9002e266c0d9c1d312d9005e00b82891fe202d4150821503de06cc054852b13b604241be82dc8367278438389bd0b023df40d986fd13b60e441c7886f0a3e007c1db819b1f7e272c1f282cb0fea098415d89ac83df005c1508215016a26f405c82891fe2169c02e81f903d60bb404c80a903de0b4c4ed41ef937a07ac4f083b70d5a2af4437887510ee21f43ef87cb1e0626b428f801f0cea278c53586c703de272c178c3471fc10bb64de81eb13c20edc2c08f7d186206cc37e89db01ca0e441c788750d5a1f7c17882cb13963efc32142a1802e02e44ba42158b860a2200bc0b9016a074c4b883b105123fc42e1897f05420aec4b780cf06fa18cc00b80a9042a25e408482dd832204dc2f1421583a62af46e1886f12e621f45c389810ea6154200bcff10b0230c40d9801701f60e441c78393068a215c4b9821500550a860e980b9051202d44b885c312fe0ec47f885a700ba07e40f58351002e0264150897905a712dc000848f15a2178a150c3b1157a106c43b83891ded005e7be8c3112f20394356801715790a2605c8f8e84d70b2c1a3879a826b04d416941f586a2223a0f7c36f067a0fdc2d9802a817307bc05c81f506f609aa0fac1ef0802169405c81f511ae07bc16e80b507ae07d405c82a11fce0a2443242dd83de125c05c42a199b607ba144c4010e1a067c24a8331006109ae1938753145907d62f681ef8a4a0a240fa80b90a4a007c1c181ef012212d40ec895e83df07d405c8525003e168c09e8e750d8e132c28b843b03de) (q (ReplayFast.packedGroup 6 0x37c47be89a30132040444e89d313d20dbc00a40d580020f7c24a89d31be2268c13080c101b902ae2c9819b0042001c38380ab01aa03cc06f89b1097e159c55e886f0fee1dac23785b9097226ba079c7450a4227d206fc0d50156001c29089f501be27943b5856b0b7212c42ef40df815e224c4cf40d5800202ac010800713e226d44ff87450cfd02ae000802107be001c35a89f1136a02ac3a080cf018203544f480af1346098406e82d513a503760cd83bb0e0e0b2c1c6837481ab00040608741097e164c0cd846f05021c44095881913a6101c1b786d70efe31a43328507095d02ae0008567097e1ad41ef859303360eec3838abd10de21ec3d487f70f0e0b4c4c8837d018216dc2378375024227a44e980af07f61b5c09489a280d71b1c0554021800e1c4c16c84fd00d603541e382f90d161dc402f8e4106f61a4c01040d580d61dac12885b90a8e12e409980b58a42276a055cf7d0362042409a8395027e063c03284ce80d7000400383bb0e260b6402483c705f20b0c3b6835706f63aec16283d91c72087c0358a41149e28f45258a3507c21ab41a38b17065101ae16c83c71c72066c00089b513e21ab40354015826a0c340c84007800202ac003840505b226d400a89b6815702d4055876b04a216e42a384b90266030e29089f2816b02ac003840505b2005635a87651bb61c9c787828b002902ae00089fd0002001c4be819b015627fc3848d111f0a1d7c12185c70d6e192c4d180ad13a604ac36483450b7d02b62028371058d02ae00085dd0e9a268c55286a702ae020e11289d280d312c42b2883a800f01a404189b7000e01a404183c7011e1dc402f80ab149a19ac08a82c5146d02ae1e3877100be045c4ea408f800227f2041c3c71bb61c9c3b382c51db202640728f0f00be190404186ff000229645308f2f14d9020e39383c70ece017c55280dd0e1606746ed8f0f05160eac1ec82c5208e3b647d8821d0dfe000439383c70ece017c6ed8ed91e1e19040728099058a020c51e8a4b1e5e28d2041c767154a1a9c76c83c705b23e9416281f900be066c035c0011346274c4c883b7065101a6034806b13c21d942fa406b800201a42e18a8480d3001c4f0872b05b2160c1ea8ddb0e4e01247728b0d011e00563b28f0f0c962a942fb83d50e16067412186b10c5a0cf400a402384c218e200ace550805001e0008007002a18d4823873f1521005600080230002001c1ea88db150e2f140548650800f01a400380150e8201a41e3805f033a1c2c5528f0f1bb61c9c06e828b07560fd437f8036802b00042c780cf00d20f1c17c806b002a2a4452a8a8b151e1a8c3b8819b08de159425f8aef00be1ef40858a7a802b1a2c00a406b878e033c16c84fd033a1c2c6ed87271f4a03ec3b382c51db22a94787805f03f23ec414580dd02b20eac1fa86a318c2315c035812b05dd01ae53281eb14bd01a602486b513c5012600089de806f00044ff4023950a1ad45444015800218d454840078002280434589fc8003000400a81db03a610142d68fa3126e008c00f838b1f3a168c0618941127e0d14003893d028e07640e280ad1f4a30c4446894d01ca0a9c4a34007802a076c00085ad080a008c00f838b018624fc0e989371f3a25041a280691276001c303894e802b00dc0008015034a1d2a01bc015034a00041488007038e075c0cc85ad039a24f4011801f00d23e7449d80831281008e00084fd204100062d6800100d2178a00ac01500d6008c05a82bd126a001c01b80490b5a071c0878291033e0fcc239876d05860b144aa895303d624ac055801f1f3a168c700895b0d9a2582055c95306aa25540f58523141a25841c4895a8047008c15e80b4804701ac00a80b50a62008c06a80f30236007c49e866b11220b144a081151271008e07980ab1bc202a42c088690092037c0f88023000e046c00f85ad142222443b682c5142e283c1808205087a34d2079c0ab015e0e1c49e893701e609842d6860c81e7001c80b40ab81560e2c00f89450a3e251c0a782c30132107449d40d5809224fa05ac531128601ae2d68001058601aa036c3fd037e070c06280c70a8e14f4123406b92ba16b400080690366007a011c06d00e2213200ac10d002a259c08680150b5a008c8238037070224d2011c10d12ba0056011806b057a02d408d801f0b5a26dc1f5801505b20e0c4a68037141a02bc6f085810152037c4ea8b87134a21a40f888850cd603547c840b58b5a25fc0e88381129901ae4f080238b5a008c03581ef01e602d44a140f38b5a0dac000406b80d6007c2e1838a80d707bc00a85ad01e6272c506806b128503ce4d681ef0b5a02d43358b87128622141cd8f9b0f0603cc4ec41ef8b5a01ac80640239db21d9c0008022821b001c500896913c604344a7835b006d04362d68ed9000103fe1b7813b021a03fa0ecc0c51eb5061e3af802282fb04ec591411b95420a1206fc3f30b020f1c6f08869103a05f205ac5c3006d02ae003894e80d7171c00040078b5a037c05a82b70b5a037c05a83cb00d6061c2d38015000e117c08d82d701be01240c3806b002a169c2d6800708be041c56c853d107a3db405a83cb023602bc2c380ab03a627644f089db139612fc095828081bf01ac0c385ad03b2037c0f780010bd201ac0c389bc83df01ac00a84010b4a02bc03483d106d6) (ReplayFast.packedGroup 6 0x70c0008121058603ec07b808f01be191c16282bd08a6035407c872301050426096801f000e030c15e8891003e04b408480fb01f21b243358ffb0a46220c07787e91562047c0414109803e001c448810915fe0af41f9812d1606169401b4109909a02ec22282c3057a224400f812d01f6037c07c803704c21b2431c4105818603ec0418a0d006d040616580e91fb5026e0208e888003000404d40fb8002274a07cc001136903de00089e881e7000429940ef800227c2071c00112f9037e00089a281bb00044b240d580022642061c001129502ce05985c4801f167c4218ad7001d02be00089df13a60d144e240ad84b205f204ac3671bf621ac7dc818e80fb196c0f3880b0f722d9a010c001015227f43838039138a208c003801f015e27a404a807d13fe1d14010886f10fa2e1c4da82490be202b203ec0011346001c03e801e815f000405489fd0e0e00e44d189c51046001c00f80af13fe01f622686750ea605844be877d136a01f44e9819b04c2030406140af8002001c00f8039134602a44fe8647138a1d1429a886f10ea21dc43d887d0fbe1f2c3c38b87136a02bc14489d2815b00044e289d3068a02b2057c00106de0aec07b81f5132102a63938007003e160c35985c3000e007c47f8e3b1a2222bc37b818b0976131a04ac109169e132c0d88f7d015e0e44054809503123d7421786eb00ce146a061c66520050056003801f1f3200547cb40af9fe2063c61880a9026d02b600089c513be27f44f88b110835025e00089c513fa27c415389d2812b15f408484cb1efa1fec32c82f7032205041ca408d891e367201cc2c3007101a600089c513be274c1a2809480730adc003801f013e001c00f80390dba1b5424683d1036200044e289b513be27f44ff89d313e21d146e14039800e007c04680cf000e007c14e8267026e1b8c1978007003e0a7413381370a361b8c14183d11b4200e403385c7032a0d0c2f881b101ca01a404ac001138a277c4fe89ff13a627c4035c745054d01a6003801f053a099c09b828307a21b8c6d08039015e146c25d8067036210cc3a982dd098d008600089c5004227f201cc10501f6025a003c039020e001c1bb80691e7e36e46e0853d008a0ff43158da8808b01a401c8377000e0cac08384fd012900e601c8a29007202b42bb804500d2213c3b582510b72151c2588133138e26fc4cb897113821c1c03540ad8072001c7a980390d6a1dac12885b90a8e12e40998069015a011406a80c30a4227d44f2899f139e1d1445040d580d2011405680390ed609442a385b9097204cc2bb86b5000e0dbc15d81af018614844fa898d066a1d141a88cf0815b01a401c876b04a2151c2dc84b9026612c42bb884f008a278438389d9133625d44ed806b8c8e15ac0cd82ea808b0fc401cc083000e0af40008049008a00e43a2874100d6001c4e989ff056e17b41bc82bb067e268c4be854713221b1c09588090fce1f7406886a70d5a397c4f84039800201ac02480450776001c4e982cb068a01a44d180ad13d2038c4be812b01de27fc3a9833f0d8e00e2056c3db0e6501ae0248045000e01ac3a280011e0e27fa035c001000e02b415d811100923c1c5298045077625f44ff89910b260d4420d840913e2200443e806b1df902b602480450002001c783811107761c1c4f4897d13fe15ac0cd8593015a268c32385350cf621bc43b87a910fa204477e846f0fee225425e850513e206ec2be8109094218ec27940ad8002001c088897d0b26066c2b5870708de37c43e189f0814f0df4138409397ae378c62c4045800227f40248045000e024c03480f9000225f44e9812b0d92344440486a70fce1c9c3ee85c881271d7c6888f8504861adc325862d067901a615b8006808b00044fe8001000e0ffc4ff40398bd60a22003c00700723dbc4d4803909fa011409683c71bbe3a9c7a88e4106f603ec1f782c3058a12e41854045807215dc42780690b22011401c8f6f000e26f44b88745018217644cb80391ede001c6f88521138101a601c86b5000e3dbc4e4404580721ad47b78007138e272478588350ec2376c38489c112e23c3c24885b9013212fc3208069137d00e600089b5000e00e40b78082807300e404983771b723cfc0538099168a0114055c00113be27fc4f489a30e8a2272049c001000e271201cc001000e00e4041804506ee041c27e89d30126025618f8190812700044be812b0b260f3405789e9036227c425f8280808b3db404740399122001c04183cd020e230c1b0842b0d4e023c022800113be27fc4f883b50e8a159c01c8716808b0f34083836f059a371c0ce8bd51e7e36e402240838002271200ac38f160d001e0038255000226d4000808307ba00541dd8007012627fc2c88745012a04044e9409580021d147cd80bb170e176444089a310e237c4010409380020b643868095167611142d284010ea627a44e981211682154c16583451efa1b1c04989f10646268c35684390fcd020e0008007052a277a010cabd13e100560008007002a26dc41a89b4802b001c12a8001000e27f41d089df000234447c2875f0486171c35386b70c96268c0568082800f001c00a876b0b7212e41288547026614844bc4015800225f4003c0ab01aa00044da80ab0042001c00a80d58ed609442dc8547097204ca00ac00102120eec06a89ff0e8a)))) (q (q (ReplayFast.packedGroup 6 0xdc061805d07e6013c363808104120b1404180df01aa04340f583690eda3aec1c882bd06720cec65c806f055a06c2040c05d08a6037c015805f006e03ec1f380dd01861c241de819901060b2c16280d503d604043ed81bd0fe9013e08f82c501be00ac02f803707d609843b6805d07e6165438480c301ba0ef40cc80d5010203ec1b480c50e6a034c440888504061f743bd87d505921e046f4801f0a4603bc789808f0ade217c041810d01d20b7c179871518d6013a062c02b00be19ac01b408184c2165410280e480bf0e9402e402b80ba00ac3a9832700be0ddc3c4405f80ba18dc036871308021d4c2d287210d8e03ec01886650bda03e406f808301c2020408583d68057037c02e80dd006e1c242ca805f07fa0af4024811506de0aec06a8f97003e03fc6db8f9b01de14f42a480c7018a15a407e808306a207ac0788151022203dc04c8303190e0aac24c804b005503f609d836f01f9045602f82bd009203ec08a834b0299045601b805d00be0af4024806d01ba03ec06f83bd0e8a092430f405f81ba037c1de805d033203e402f80f7022a0fcc1d0837b0eda10440478453058a0e4404180d508f203ec1808205068e0c846934115806e03e41f580df04c216543848049022a03ec0368745170e2204444877b0f0e102418a831301c9045601b83eb04c21c2408a82c907221dec39788810e72023a08ac36f02760fe413080370b2a119c19d82030d8e039633580d387d6109c39a405f806e03e41f580df04c21c2402e80dd08ee15b405080b700be034c1bd80e481a700dc07c83eb0e12037c1de8199009202ac7c48f3700da1f147cd836f07f204ec146405f806e165438480df0c82191c047806d0ebe10dc74e875d010603bc0a8801e80bb037407180d300ba03dc2b6805f006e1c241f6845f06f60b0c06f80b701420af408f826101ca191c047865f00d903963b682c501be0ef40cc8e0d02360b240728115079e0f0c04783090d4e396208ac0d501be020c08a81eb05b630b20a6c2bb01a902c616080d480bf038c02f83e901ba017407b856d01a6066422f80430662020c1d683c9078a023c06f87070142191c130811b05c2396202ec05d00bf03e415e845e80bb02c4041829b00be0c1404787070ea6038c22f82c3058a017406f80d504760a8c07d40b180be010c22f405f88be017c14d811e80bf037407180d308be411c0478037058603e41bd859907da037c3b682c501aa017c041885f1e9603ec1cc80b105a2083c38187890d8e103c36c80a319a61994715814c80bf03e406f876d058a035413083c106f61c2413580fb07de017c1c881298182130431c87d70d8e1ebc17840af814a03ec05780d1874a00da057c04907b6030c1a683b50e8a0554204801f1002200c2d1887d10e22e1c07c81c5015e03dc29a82b701bd02be0fe8088815321f439a406d811e001606880050586030c0f180df208e0f243b380fb010600e405b819f058a03547fb834703d60dec616400581a2030c02480fb0ebe02a40028343015e2e5c416857f01be03bc80f80f7016e067c212840718810016024875f0152037422f81bf01060b2c002851d056e17042e9863d0a7e03e4353803701de03c446887db0fca0b0406a8ed10d8e1b24730801e800b01243af80a9037e020c16580dd076606641ed80df038e03bc00286b90f3e412424b801f0c82067c053803701aa1c2479b884b01f21f1403687e50251071e06f8049015206fc04182cb01ba0ecc0cc83db01e2071c35386b70d62234419387db0fc600dc3f287850e120ee43fa819f04ea097c13082730cb603e4124825b003e0aec32786c91e8607ec05180350a02188468041c781ba06fc04180df0ebe079c07b823f014e03520dfc75f172e20b42bf837701be03bc07b80b7033e407c2128c3a81a3056c068808f0112056c0c340d18eda034404741bd84c2047a068d047057a0b0c1e780fb01f2037c01c8083033e0374165834901d20b1406880d4828b21c43e383bf0e362e4c13d402b828a0cdc01541b585763824199850e83673bd46f14143820e050c3124175800204640ba41b199da33c2088c3b7022206a20d0c00709a6007a0cfc0f7014203720bcc179108905f64ed81d512c105e6428804b1b4d05ce0b98c9b08c6329a0b9c4570896327a0b6c16d08da05e4640416599fa16d20b0c14d0e5a0c920acc1591a6208ac67f4159847208cc66c415780e20d040d08eb8829f14fc1ae413f89fe140466841358d5a1312099c0c10f5a16da096c1bd1e6104a60908f42821f15dc003810e822f0f1c32940b1822e007a027c04f09d602c208fc2bd01f1046e1de8f1d04fd045665c8f2d1cf613ac11741118f461e843e587df0429043e750801e821b020c1aa80d4821305740b28172807300e4047808301f6042407c8ddb01321c9c0728583205a0ae432082b501aa3cbc06f41098212042e16280d4821300e40478ddb01321c9c072858301f6020c165834701a211f406f40d1876e09840f587c904f100e605c80e301f60f940cd8083078e1c1c1dd8109018600e400381b101be007c07786ad01a22ad407b82bd0b020b1407c81b501aa36fc19440d1859621bc43a87f50fbe098406880f905720352084c0b901c603ec0418123057a03e416280d504ae1fb43d785b6817304b41f9810915423e742d180b91152) (q (ReplayFast.packedGroup 6 0x8d2010c01d000a00ac1e683ef06bd0016002801d006200840bf806c80630014021801c800b00ac002808f006e00c43a280490172038c07d801d02de030c091816b01f20b1406a82c301be011c3e987e702c1011e07d803700620074002808f0e8a01240b580f9005605bc06180b901c6048c3a082c501aa0dcc16180df008e2ac40778523003e0b441308567079a10441cc83970b2a0f9c0a2864701ee083c78b87410d8e1c0a023c883110a1fa43ea8160806303ec018801d06e6047c14d802b0172038c1e6819d0eda05bc1628411018603541cc839d02460d3c1028cc1025a349a018c04701be00dc002808f00920ed4015801d079a2ac40778567004201b4083803106ee36e479f8dc10c4a038c0cb80f7013214fc29e8e710c8e02ac33d80f90cca06d2023c01d005600840f2806c806300ac0d0801c8043001404780af003900163898004803b00c4024802b0042029400e8031009200ac0108015011e1d14068401d8102020c018802b00920084061806901de03b41a9801d012e148c0d6401d810201a402380310056012401087130e9e0afc6ed8005056e00741fc8e6a80d300c4024802b0042029402380690062012401b80c5010501a60158847008f00ac03480ef0afa037c01880490112020c01080c300fa011c00f81cf01c604141fc82bb01aa06bc0f58087038210f403c8bd680d300c4024802b0042030c0238523003d011e00a8089006200ac02480210186020c02380ef01da02947ce8068808f01f404884cb005615f40188049004202940a3814b0026044c446804709e5024603e8031005601240108ae70149022601880490056008405285ed00fb037c07c808100620124041802b0042030c1a98657100221f45c3807d006d0206018804900560084052407d805600c40248021074900c60158891006101b60158057800e007a022c5fb0e0500e627a80158e261d7c00a806d0aea024401c862d0de21bdc11e86e10d0a083417f85b080730114048807d0e26005403685750ebe20d4772812f01621acc00f8007012a028c11e86b70dd610c40c98189016e00e4044808100ae140c62340a38e26060403640918e260054036875f0b721a34389801500da02c403e875f0aea1acc2dc84b1106a028c3af8713002a01b42ba8de507260e3c7c2804501221a743598f0d0e0611ec0588835025e037415d82b30196388c08e8b548147007c29089b112f2028c23789e48147007c30889ce81231c4c00a806d0ebe15d42da85490b720374318862d0d0a15d4048407d8e260054036875f209212e403e88fa812308f46f286b107261b7a044c521010204ac4e74081810233142258cc68103118c22b8cc280af19244bb40458e26005403685750ebe01140408057030e411c37b82c51e261ba409780911d42021c0a9808881031c4c00a806d010208f4051868d0541028e0c38713002a01b409780eb0e2600540368081047a19543af81e708621c4c00a806d010208f432a864b025e01141bf86330ebe1bec245818702323ae40b94081802a1c4c036812f008a0dfc1208713002a01b42ba875f0d621adc06e8081041a038405140818ebe1c4c00a806d01ba01143758575025e0dfc3198627153a0202044c001023203ac0b68bbd08c62eda040c713002a01b42ba875f025e061c35c8119065e16e40a9886b097205a40004045830e011404480ad01021c4c00a806d025e12e415d80d2815b0114389801500da1a3455440898ebe1ae43cf86850e0902060408713002a20d403640818e260054036804509720004097857501ba033c19780b1003e054c08c808910d60202044c15d02122164093812506a6290a040c119010203ac42c8c8318a6128c63f40458e2600547b5806c802b0054063875f0301005632f875f0112090c3168015030e01141d3801e802b022406385830cba196c00a81868113117c063865d01120dbc325865507f204ec056857b041a085c10d82c6818f3e140638ee50055031e3af80e91f0a037406390470cc23c640728391071e0e4c34b8cd30972028c0868088818f197c7c2875f018e37942ba80ff02021adc07e833d0111031e07f875f01d2040435b80a31f0a0e441c783c90e3e0434044810b06da0b1c063821b02ae0cbc6fd410b81460964172810a821b09641b7825d02170ce410b82c6820303743af80fd0d2e08f425d40ff81fe3e142ba802a81ff3e1401580dd0ebe03866f2839301c103f63af80e91f0a037431886930c5a18cc051865f058e00ac1cf857510da18fa074c6b1099214fc26a40e58c5a18c406e875f03ce3c6435883930561038631f85490b69037633c80dd1f0a00aa06ec6831ed5034e0438174818f18b436d86730436189a058c7610d721e7c220904f02e216e2040c1cf03aa254202fc435044210ca02ec9cb13b627844ae832d1379013e6858231050d00e622b813e806300e4015c02b058600ac027804901f600c41a580b08063037402e802b009e00c401b806d01f60adc024874507b60ecc6ee80f8806300c415b80f88063336c05d84450242012407d80310ea61994160855301aa1b1c09c404f809e022402e805f00560f4c32e875f0752379202fc04f009200ac02e808f00be06340418081006e1d14062c2b7058203e417680d48103017c59d805c80bf0224027c2c3005700ac044802b00be) (ReplayFast.packedGroup 6 0xde13083bf000a15ac259846f0c8e01f44b48ddf013207da011c6cb0009005e023803707da066c04b870905860124060866b00de26741df808f04c2008c7098017059227341f78369025101be33580c10b320fb40cd8709000a15ac259846f120212ac037801f10321e0c090859b0f7a221425e8fc70e6901260238097000a1dc416182bd058a26144d789950c8e012404886830d1a1a4c6c9846d1836021c1bd870308ae3a5c04d4049812e0af44d784b3008e0b0c4ca8647006e06dc06780050ee2012421e84a3003e02bc63b854b13622fbc2128c6e815f1a34349845718f1012602382bd0586265404b89af0c8e0b144c280050ee202443468693009235fc6c4872d006a026c056c46d1809026e0438e1906f634cc1188d50809331ec02480350e5a350c6cc822d0466346c5ed8c2080933a5c31081e1045e37e41b9801103f1011e15e8047002a26da023c0370b320fb40db809705860af400a89eb134a011c04d4037812e00143b882c3057a0b1401b8049015a00544bf40ad87d6001455686e9017627ac4d28595013719ac25985e0809300144db86e912dd00de3848005006e227c4c289af132a25bc2ca856b0c8e12cc23783bf01722ab4302895701763a14242819900fa203440a8d8704c6205c3d387cf0d3612ac25381a904fa19a421e84db01b207b40644037800a026c3578005155a02ec05c866b0b2a0fac01b899d1306255423784ab103e1f6415287b1040a267c4cc8049035900de33583eb000a008c72b86c70fae204c01b843b087a007400f409b800a25dc4b6856b0c8e12cc23783bf04c201f44a88ddf01321ffa03ec6470ad601f43e680ac812f1cfc00240919c820012047c2610b6e3cac260407d877a3d1a036c1d50001001e0028a29012e00143b586af002a278404889bd13b201f44ed809b000a11bc2cd801f0b3a278c2cf89750b0a152429e8901135a02c44ae80071286049404780af0f561f9c40c81bb08aa02ec4e5884100da15541fb843d03e2129410c8fce811f191c04740b1800a16744f189d908de166c00f859f12ea01f44ed809b120226b400a89e10162203c056808e816300142cd801f0b3a278c4ec846f0b3e25d403e89db013624044d6808f000a167c4ba846f0b0a166c00f843d1032129c0dc859d13c612943338669012202c44de409180fa276c2a3885501222572058c01513c2191c1df807d13b6026c002846f0b36007c2ce89e30b3e25d445680af0f5606ec05f80bd0a52250c003895d015a028440a8e850f4e039c10340af90e2203c29e854708fe0d9421186a709e102b605086470909026e002856b0ada27847c6895c812f00142cd801f012e257400385291285025e4ec801513c215ac002846f0b3e25d42ce89e30b36007c0d280b7096624043a84091800a01f44ed859f12ea127c0e4894280fb00142ce89e30e12167c4ba819b0b36007c2c284d7097e01f44a1800712ba15a43b58a290b722764258846f084a240437989ad0142023e15b899a80fb00142cd8853003d01761bd805c80f31b8c75040719d4201ae29f86e31d2e006202ec07d00e201e4002818903160d0c0478067010a010404b8293012200ac2128521003e01ac41b81cb13c20dbc1bb89bd00ba1ab4078874119421c74750406b8a42007c1a18043106e0dbc1bb8981015a25d44bf897300d625c2048c08f00ce02140208005031615c404887fa812f023c0338085000a025c2b887fb099621aa04bc07100f200141a189610a420ddc00f8043106e25444ae89590052259c1ef87450835023e03e807100f200140c4818b011202cc0478059012e1a4c04d40ad81e20ddc4b8409b81360294055c293084a00ae0158978814b327c0d38c3e8137026c051801f0a4200aa051c59b0a2e1ff429f85b48137289451384250a42327c00f84e10a361bac6b8409780fa023c02c8079016601c40c4818b08c6115c64d8c3d1986069c4a881b91b9a31b204ac1cb1315023e002818b0ae2023c279809189ee151c37a85b4811f00142b8807d0316010404185471ecd02267278004810715c47ef408199fe112c67b407d9452001203cc0050312062c420803b000e043c00f81030ff901c60c480050b3e070c1fe81b310e5008609f8020809f1824027406f8b2e04ca007c113001d01b6132886680d3010c3ca40558be6026a024c58f02bd011e167897e8087001426687550daa3a8400e86e300e2342201bc4ad0a6e12a2018ce7509961502015c9610396276a014c9690396278a010ccc70a06360a00ec59b02c9002600482e7088612247004017863a0c6c75f4005803a00143488037003a00ac00288c301de008402482cd079a067400a808f0ace1d1400b86a71b3e21bc43e8b8701f20fdc17a4017806e00840248015011e1d1400b80df006200740028363059a00ac1e68eff060e07a402180f904c2011c0148099070a03da023c0210062001400e802b015602941ac83f905f9010e00e800506c600ac1e682cd060e002401081a309f21cf40a480a4802f00740028363059a00ac1e68017011e160c6ed86bb052e144200bc005006200840248745002e0fe40524031800a0074015814300d9005e00e8005059a0d8c5b1802b033a0c441e6826904b22bac657806f003a00ac7418005059a0f340ce82130582005c12280db01aa01540bd855718b6))) (q (q (ReplayFast.packedGroup 6 0x37f40089019008e122406240318026000c6b780252085004e001802f001201ec0098d6f0d2611ac6b540138f6e030c01e805f002600446fc809d0b9610c427380e0805f2e545b485f3040100260018bfb182617cc30b8009041610d2004c5f3157601ec8218dfd00223a2402384890061000e03d862908da2fec55d8469181e000c60e84ef177e00bc05b8489004639dc01a8be9007e13f406180090ab207842868163179d00be2fe8415086a004c00887b7013a025a001c469181e2aec03d8003006a00bc01186211d7200f46fc801100bd008e05b84890141000e2348c0f157618a403d8699000602dc2448e7717d200fc27e80c3001215640f0850d00462f3a01fc01f06ce140c5e74003957618a403d82e717ba1eec26b8e7703c2000c5df87b7018600f6043873a807700ec6048457182d00ee22c846d1b05008e34c8022806f02b403e401b84a6092a00cc4ef032d002e06180d50032002c03f8435086600dc0414019803204f403580dc8033030c06a800b00320b141be815b0036027c05880710e060614289824b0056003c2128d671aca326c20381dd049a33ca00dc07f0036020a019cd3b18f20a7c6c9401b8186132c07181850cdd0066319800b801600cc044400b8016006c02e80c300c63ff403380650a3600647cc85f10a7e02ec01d80e500de331c6b281b912f213743738d80807718a4037817708c6330c0278d288067002c00d805d010a00ec01f803d0be22e940c88033010201a403a846319c9020664b8c950a16118c64c4075818e01a4314824b1d1e118c61d8d1d034e08b44a94069818e01d428980691a8901d603a8d450a16352203ac0c700ea142c00e84df016600aa03ac0c7012500ce02e8085007a06445d2803b018e17c401f800b0036056c0198e8f0a26142c03a8081011a024e26f802b01661c0a046c0c7010202340638d73014a34ac18c895a811b08dc0ee8e1f12a50206040823708c6328c6488319131102066568c93063208a44c44075818e023403a8c8908c6323203ac081034e01d2046cc3308c630ba040ccd708c6337203ac08119ee01d467d408188c6137c68a8319146101d61188319145501a626f8055802e00aa019c693007a00ec063803f001613f40ad803300d205cc23181a719e608dc4a940339aca02046538c4505c6137c07a8793105203ca00dc0c30182132c3f987fb0109002e061800b0fe637d2005c44300aa030c0c1804100ba01d40198cff19ce17c400d8de3010a024c09b800b00ca32c466c804f837208c402740338066108c061818300ba0254020801b1bc6021409b800b18ce019465f81b91a3e08b44b5403380aa030c0c18041006617c400d8de3010a04dc0058c7300ca331c0dc8d310452013e18b8a328067010402e8b55046e17940c18041030a006406f8fad1bea02346f1805900ca11dc074804f186e318c0198d3281d3332462a80331855039e09887bf04210396376851a8037004c00d8084805300a44c040978186139a041c0e5099606140414005812e0012035c06b000901c603880048147028c00240e5a0b2001203cc0790009006600c80048107020c00240e399d20012023c047000900960128004803b0074002405f80be0012070c1790009037e0a78004813f027c00240dd909e001206dc25100090186030800481b31e5400240d590c20012069cda70009034681f8004819f3a8400240cd9e460012065ce9b000903264398004818f210400240c59cc60012061c59b000903062b88004817f12e400240bd8b72001205dc5b5000902e62bb8004816f15cc0024031800a166c2a586ed006102ce3b7800481631dac00240af9f7237e2056c46d08ca35d204acd4f00aa3512036c96b012a254a007c0b7080a01b44df800f12ee001414981cf1ede0002036c0b9001e00140368001002e1dac087829280db003c4bb806d13da0724059406d80da1d1405b406d801e25dc03681cf13b101b60078977000a01b400f81670392257a036c00f12ee001450681c9139a045c4af400f816e0014007883513d5003e007801f000a167c03680010a4620bc4f2406d80da27b43a2800f003e02b44df80051d8a03344e6400f815a26fc7ce89cd068a02c44f5800f015e0002058c837000902b600280ad0002213c29f8571053202c44f240af80da092405740ad800a07544af8ab113ca148c05640b9802a27aa007c06d13da00140ea87450d9a257c50689e50aee007c265800f071e06ac5e2400f8aee07cc421800f1fda2102059c0050d6a257a036c0b7000a11d44af80b300d902de00b89d8816700142008f97003e216c29089e4812f025c82740b18a42007a057c9ed13d6093c4d740ad813e007a019c2770065008e30780228143388475c4087898613a42e58087003637e204dccb5179a08ac65d40918122115c056409790b61bec220826f0985024660984591afd023e0478bfb08c6304a047c46508da35ba043c5cd085a107a022c53d0a7e011203ecc1908c62ffa037c06f18da118c639406f8896115c638406988ae118c61e404986fa0172023c59b1c0100de2e5843e8047016c18e8e2c802f001415e8017006e008c36589b8806f001416180370d163b8424386831e4a26944b38005016e27ac25980a1008601a400f843d188500de00b80151401008e00b82c30046269c01b809713d9) (ReplayFast.packedGroup 4 0xb9c20a873b086610c45f780a70e0a005c00885cb0006088c1bb802f031e04f400e800f004e01b200ec97f0396259a007c7150e8a13144c9400b801602c4067800f00620652007c0330016064c05881410069002e0198089018602c406d80250086002c21d80cf00e200742ad813d03120bec363801704a600a4055800f080e0a3a007c00f08de165421d84b112ba25d41f6803901320184240806f101a128c054403988ae029201acdf9088e17542e5804506ee00e2019c0b10d2602f2018c3770186036c06580a300f2063c36c80ae805f276c4f0898b026a26f2015c521005500b643f8bd6804725d44bf87451301004e5de8457177100265e484631799000e00984590026000c004846b1af5004e0018009180a1144607400980061a4c04840038006108c0478003001211742328c0e80131a3c82180c30c2e0c3c6a080030192033405d80b9016e003c21280548007004c001802f001239dc018803d1a76077c0298023044e01dc0f0822f08860134016860b01a632ac6258e6906ce16f43bc8eb90c06333c63c8033006a0c7406b808b01cd008e73b8d3b016e01ec2358d8d0912008c01a803f06ce007c2818cce807f183c03d84fd018615642868ccf063a016c3e08e651042014424d8cab09de365201ec0310026000c017807b2086)) (q (ReplayFast.packedGroup 3 0x3ae406c8e6906ce004437d85d50b9607fc36280d100da0024005812b00450026004846d0135002e4e589d50e8a275a002c36f000e000c044801f016202fc3db800b001a0014219400d8df60b9c1be83770022012c006843d001e00742368bd70026006c603401d994e33fc6c0801b85d2261a007c1590059002e3db86eb0bfa105421a80d1055e008422b8021007611b42818bca800f01240588089017e1c1400380411dd1001e001886b0162006c0038407055209b2003c0170162001c0688003016a007a003c003002e007c02b80b1000e032c0154003818602c406580c30162036c00a8025008617c400580590e52) (ReplayFast.packedGroup 2 0x16202f40028017000602fc0008529003e14bc34a80cd02f9001600280c301721a5405d4005803e000c05f85290001000e0448693000602c400380050e061c1475c8019032500160038003002a007c058805706f60ddc1be836f000a064c01b80731bf6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24322 : (runProg 6 (evenMask 217) (s24322,get4 s24322 0) p24322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h36 h39 h44 h72 h80 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R (R Z4903 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1595 93),Z6848,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z188 u72 72),Z3882,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1120,Z5736,Z1120,Z1120⟩,⟨Z1946,Z7182,Z1946,Z1946⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨Z491,Z4286,Z491,Z491⟩,⟨Z1349,Z6242,Z1349,Z1349⟩,⟨(R u44 Z2198 44),Z7534,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4783 u8 8) u72 72),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1470 29),Z6594,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),Z7784,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z5056,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6877,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2615 113)⟩,⟨⟨Z267,(R (R Z3994 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1169 u24 24),Z5978,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1987 39),Z7254,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z512,Z4595,Z512,Z512⟩,⟨Z1382,Z6368,Z1382,Z1382⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7580,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3205⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4807 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z6674,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2420 109),Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1020 88),Z5230,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7000,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2734⟩,⟨⟨(R u39 Z320 39),(R (R Z4027 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6020,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u45 Z2089 45),Z7352,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u124 Z2988 124)⟩,⟨⟨Z547,(R (R Z4739 u8 8) u72 72),Z547,Z547⟩,⟨Z1412,Z6426,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z7625,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3264⟩,⟨⟨(R Z772 u80 80),(R (R Z4831 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1510 29),Z6761,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2494 49),Z3503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3852,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z5426,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u36 Z1831 36),Z7094,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2777⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,Z6140,Z1317,Z1317⟩,⟨(R u44 Z2152 44),Z7498,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3044⟩,⟨⟨Z568,(R (R Z4761 u8 8) u72 72),Z568,Z568⟩,⟨Z1442,Z6540,Z1442,Z1442⟩,⟨(R u45 Z2332 45),Z7732,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4857 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z6805,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2523 49),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z954,Z4924,Z954,Z954⟩,⟨(R Z1628 u24 24),Z6854,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2579 49)⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3886,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1127,Z5752,Z1127,Z1127⟩,⟨Z1951,Z7205,Z1951,Z1951⟩,(R u120 Z2880 120)⟩,⟨⟨Z498,Z4347,Z498,Z498⟩,⟨Z1356,Z6272,Z1356,Z1356⟩,⟨Z2215,Z7541,Z2215,Z2215⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z599,(R (R Z4787 u8 8) u72 72),Z599,Z599⟩,⟨(R u29 Z1474 29),Z6608,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7790,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z991,Z5075,Z991,Z991⟩,⟨(R u36 Z1725 36),Z6922,(R u36 Z1725 36),(R u36 Z1725 36)⟩,Z2628⟩,⟨⟨Z282,(R (R Z4002 u8 8) u72 72),Z282,Z282⟩,⟨(R Z1173 u24 24),Z5990,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2000 39),Z7264,(R u39 Z2000 39),(R u39 Z2000 39)⟩,Z2953⟩,⟨⟨Z524,Z4651,Z524,Z524⟩,⟨Z1394,Z6380,Z1394,Z1394⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7588,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3209⟩,⟨⟨Z696,(R (R Z4813 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1498 93),Z6700,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u44 (R u16 Z2442 16) 44),Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z5252,Z1025,Z1025⟩,⟨(R u36 Z1819 36),Z7008,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z347 u72 72),(R (R Z4042 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,Z6046,Z1254,Z1254⟩,⟨Z2107,Z7365,Z2107,Z2107⟩,Z3018⟩,⟨⟨Z555,(R (R Z4745 u8 8) u72 72),Z555,Z555⟩,⟨Z1416,Z6448,Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z7691,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3280⟩,⟨⟨(R u16 Z778 16),(R (R Z4837 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1530 93),Z6769,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2505 49),Z3530⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z5521,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7126,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u39 Z2804 39)⟩,⟨⟨Z471,Z4162,Z471,Z471⟩,⟨Z1327,Z6154,Z1327,Z1327⟩,⟨Z2171,Z7514,Z2171,Z2171⟩,(R u124 Z3080 124)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4767 u8 8) u72 72),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u124 Z1446 124),Z6552,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2336 45),Z7742,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3306⟩,⟨⟨Z883,(R (R Z4871 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1567 29),Z6813,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2529 49),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z4978,Z962,Z962⟩,⟨(R Z1655 u80 80),Z6862,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z3978 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1134 88),Z5868,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1966,Z7217,Z1966,Z1966⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨Z502,Z4442,Z502,Z502⟩,⟨Z1360,Z6350,Z1360,Z1360⟩,⟨Z2233,Z7552,Z2233,Z2233⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4794 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z6628,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z7816,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,Z5131,Z998,Z998⟩,⟨(R Z1759 u100 100),Z6951,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u124 (R u120 Z2665 120) 124)⟩,⟨⟨(R Z294 u72 72),(R (R Z4007 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1193,Z5998,Z1193,Z1193⟩,⟨Z2030,Z7311,Z2030,Z2030⟩,(R u124 Z2973 124)⟩,⟨⟨Z537,Z4676,Z537,Z537⟩,⟨Z1402,Z6398,Z1402,Z1402⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7599,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3234⟩,⟨⟨(R Z720 u80 80),(R (R Z4819 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z6732,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2482 u108 108),Z3467⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,Z5297,Z1029,Z1029⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7030,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2769⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4050,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z6086,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z7386,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z560,(R (R Z4751 u8 8) u72 72),Z560,Z560⟩,⟨Z1424,Z6510,Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z7700,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3294⟩,⟨⟨(R u16 Z784 16),(R (R Z4843 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1534 93),Z6778,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2510 113),Z3536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5570,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z7131,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2818 120)⟩,⟨⟨Z478,Z4203,Z478,Z478⟩,⟨Z1332,Z6168,Z1332,Z1332⟩,⟨(R Z2183 u108 108),Z7521,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z4771 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1451,Z6572,Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z7756,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u120 Z3310 120)⟩,⟨⟨Z906,(R (R Z4884 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 Z1581 93),Z6834,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2550 113),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5005,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6873,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2605 113)⟩,⟨⟨Z247,(R (R Z3986 u8 8) u72 72),Z247,Z247⟩,⟨Z1146,Z5966,Z1146,Z1146⟩,⟨Z1972,Z7242,Z1972,Z1972⟩,(R u49 Z2895 49)⟩,⟨⟨Z508,Z4519,Z508,Z508⟩,⟨Z1369,Z6358,Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z7559,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3182⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4801 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z6660,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z7836,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,Z5207,Z1005,Z1005⟩,⟨Z1763,Z6970,Z1763,Z1763⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z299 u72 72),(R (R Z4022 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 Z1232 88),Z6010,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u120 Z2070 120),Z7323,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z2984 124)⟩,⟨⟨Z543,(R (R Z4735 u8 8) u72 72),Z543,Z543⟩,⟨Z1408,Z6410,Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z7611,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3259⟩,⟨⟨(R u16 Z729 16),(R (R Z4825 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1506 29),Z6755,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2486 u80 80) u108 108),Z3493⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1034 88),Z5335,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7086,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u120 Z2773 120)⟩,⟨⟨(R u1 Z415 1),Z4086,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,Z6118,Z1307,Z1307⟩,⟨(R u44 Z2138 44),Z7492,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3033 124)⟩,⟨⟨Z564,(R (R Z4755 u8 8) u72 72),Z564,Z564⟩,⟨(R Z1437 u60 60),Z6529,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2328 109),Z7718,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u16 Z793 16),(R (R Z4850 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1553,Z6798,Z1553,Z1553⟩,(R u113 Z2514 113),Z3543⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3878,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1116 u24 24),Z5697,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1936,Z7158,Z1936,Z1936⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z485,Z4231,Z485,Z485⟩,⟨Z1343,Z6214,Z1343,Z1343⟩,⟨Z2187,Z7528,Z2187,Z2187⟩,(R u124 Z3096 124)⟩,⟨⟨(R u44 Z580 44),(R (R Z4777 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 Z1457 124),Z6584,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2360 109),Z7770,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3320⟩,⟨⟨Z930,(R (R Z4892 u8 8) u72 72),Z930,Z930⟩,⟨(R u93 Z1591 93),Z6842,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2554 113),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z4908,Z936,Z936⟩,⟨Z1604,Z6850,Z1604,Z1604⟩,Z2575⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3883,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1121 u24 24),Z5738,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1947,Z7184,Z1947,Z1947⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z492,Z4319,Z492,Z492⟩,⟨Z1353,Z6258,Z1353,Z1353⟩,⟨(R u44 Z2199 44),Z7535,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u44 Z585 44),(R (R Z4784 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1471 29),Z6596,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2365 109),Z7785,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z5058,Z986,Z986⟩,⟨Z1712,Z6880,Z1712,Z1712⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z269 u8 8),(R (R Z3995 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1170 u24 24),Z5980,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1996 39),Z7255,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z518,Z4599,Z518,Z518⟩,⟨Z1383,Z6370,Z1383,Z1383⟩,⟨(R u44 Z2246 44),Z7582,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3206⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4808 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z6688,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2421 109),Z3455⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1021 88),Z5235,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7001,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2742⟩,⟨⟨(R Z321 u8 8),(R (R Z4028 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6022,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u45 Z2090 45),Z7353,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2991⟩,⟨⟨Z548,(R (R Z4740 u8 8) u72 72),Z548,Z548⟩,⟨Z1413,Z6428,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z7626,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3267⟩,⟨⟨(R Z773 u80 80),(R (R Z4832 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),Z6763,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2496 49),Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1051 29),Z5434,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z7098,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,Z2778⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,⟨Z1321,Z6146,Z1321,Z1321⟩,⟨Z2156,Z7500,Z2156,Z2156⟩,Z3045⟩,⟨⟨(R u44 Z569 44),(R (R Z4762 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1443 124),Z6546,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),Z7733,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4858 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z6807,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2524 49),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z957,Z4931,Z957,Z957⟩,⟨(R u88 Z1637 88),Z6855,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z3973 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1131,Z5816,Z1131,Z1131⟩,⟨Z1957,Z7207,Z1957,Z1957⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z499,Z4367,Z499,Z499⟩,⟨Z1357,Z6274,Z1357,Z1357⟩,⟨Z2229,Z7542,Z2229,Z2229⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z605,(R (R Z4788 u8 8) u72 72),Z605,Z605⟩,⟨(R u29 Z1477 29),Z6610,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z7795,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,Z5076,Z992,Z992⟩,⟨Z1737,Z6923,Z1737,Z1737⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z290,(R (R Z4003 u8 8) u72 72),Z290,Z290⟩,⟨(R u88 Z1180 88),Z5992,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z2001 39),Z7278,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2964⟩,⟨⟨Z531,Z4656,Z531,Z531⟩,⟨Z1395,Z6382,Z1395,Z1395⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7591,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3211⟩,⟨⟨Z714,(R (R Z4814 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1499 93),Z6705,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u44 (R u16 Z2453 16) 44),Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1026 88),Z5253,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z7022,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u120 Z2762 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4043 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z6068,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z7369,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z556,(R (R Z4746 u8 8) u72 72),Z556,Z556⟩,⟨Z1418,Z6494,Z1418,Z1418⟩,⟨(R u109 Z2320 109),Z7696,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u16 Z780 16),(R (R Z4838 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1531 93),Z6770,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2506 113),Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z5526,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z7127,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u39 Z2807 39)⟩,⟨⟨Z472,Z4163,Z472,Z472⟩,⟨Z1328,Z6156,Z1328,Z1328⟩,⟨Z2179,Z7516,Z2179,Z2179⟩,(R u124 Z3082 124)⟩,⟨⟨Z573,(R (R Z4768 u8 8) u72 72),Z573,Z573⟩,⟨Z1447,Z6556,Z1447,Z1447⟩,⟨(R u45 Z2337 45),Z7743,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z894,(R (R Z4874 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1568 29),Z6815,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2531 49),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z4984,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6869,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z3979 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1135 88),Z5956,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1968,Z7221,Z1968,Z1968⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z503,Z4447,Z503,Z503⟩,⟨Z1362,Z6351,Z1362,Z1362⟩,⟨Z2235,Z7554,Z2235,Z2235⟩,Z3158⟩,⟨⟨(R Z615 u108 108),(R (R Z4798 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1486 93),Z6654,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z7833,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z5196,Z999,Z999⟩,⟨(R Z1760 u100 100),Z6953,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u124 (R u120 Z2672 120) 124)⟩,⟨⟨(R Z295 u72 72),(R (R Z4008 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1200,Z6000,Z1200,Z1200⟩,⟨(R u39 (R u36 Z2031 36) 39),Z7312,(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,(R u124 Z2975 124)⟩,⟨⟨Z539,Z4691,Z539,Z539⟩,⟨Z1403,Z6400,Z1403,Z1403⟩,⟨(R (R u44 Z2265 44) u60 60),Z7600,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3235⟩,⟨⟨(R Z721 u80 80),(R (R Z4820 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z6748,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2483 u80 80) u108 108),Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z5306,Z1030,Z1030⟩,⟨(R u36 Z1824 36),Z7037,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2770⟩,⟨⟨(R Z352 u103 103),Z4055,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),Z6100,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z7390,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3030 124)⟩,⟨⟨Z561,(R (R Z4752 u8 8) u72 72),Z561,Z561⟩,⟨Z1425,Z6512,Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z7704,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u16 Z787 16),(R (R Z4844 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1535 93),Z6793,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2511 113),Z3538⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,Z5592,Z1101,Z1101⟩,⟨(R u109 Z1906 109),Z7139,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2820 120)⟩,⟨⟨Z481,Z4211,Z481,Z481⟩,⟨Z1333,Z6178,Z1333,Z1333⟩,⟨(R Z2184 u108 108),Z7522,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u16 Z577 16),(R (R Z4772 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1452 124),Z6578,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2357 109),Z7757,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3317⟩,⟨⟨Z907,(R (R Z4887 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 Z1582 93),Z6838,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2551 113),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z5006,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6874,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2612 113)⟩,⟨⟨Z256,(R (R Z3990 u8 8) u72 72),Z256,Z256⟩,⟨Z1148,Z5968,Z1148,Z1148⟩,⟨Z1974,Z7248,Z1974,Z1974⟩,(R u49 Z2901 49)⟩,⟨⟨Z509,Z4527,Z509,Z509⟩,⟨Z1376,Z6360,Z1376,Z1376⟩,⟨(R Z2239 u108 108),Z7560,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3183⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4802 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z6664,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z7844,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,Z5211,Z1009,Z1009⟩,⟨Z1765,Z6982,Z1765,Z1765⟩,(R u113 Z2719 113)⟩,⟨⟨Z300,(R (R Z4023 u8 8) u72 72),Z300,Z300⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6012,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7326,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u124 Z2985 124)⟩,⟨⟨Z544,(R (R Z4736 u8 8) u72 72),Z544,Z544⟩,⟨Z1409,Z6414,Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z7618,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩,⟨⟨Z750,(R (R Z4826 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1507 29),Z6756,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2487 u80 80) u108 108),Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1035,Z5340,Z1035,Z1035⟩,⟨(R u36 Z1828 36),Z7087,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u120 Z2774 120)⟩,⟨⟨(R u65 Z434 65),Z4094,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,Z6126,Z1309,Z1309⟩,⟨Z2146,Z7493,Z2146,Z2146⟩,(R u124 Z3034 124)⟩,⟨⟨Z565,(R (R Z4756 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1438 u60 60),Z6532,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2329,Z7722,Z2329,Z2329⟩,(R u120 Z3299 120)⟩,⟨⟨(R u16 Z796 16),(R (R Z4852 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1554 29),Z6800,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2517 113),Z3563⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3879,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1117 u24 24),Z5707,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,Z7165,Z1940,Z1940⟩,(R u120 Z2872 120)⟩,⟨⟨Z486,Z4232,Z486,Z486⟩,⟨Z1345,Z6218,Z1345,Z1345⟩,⟨(R Z2188 u108 108),Z7529,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u44 Z581 44),(R (R Z4778 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1458 124),Z6586,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2361 109),Z7771,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3323⟩,⟨⟨Z931,(R (R Z4893 u8 8) u72 72),Z931,Z931⟩,⟨(R u93 Z1592 93),Z6843,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2555 113),Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,Z4910,Z941,Z941⟩,⟨Z1606,Z6851,Z1606,Z1606⟩,(R u49 Z2576 49)⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3884,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u88 Z1122 88),Z5745,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1948,Z7202,Z1948,Z1948⟩,(R u120 Z2878 120)⟩,⟨⟨Z496,Z4327,Z496,Z496⟩,⟨Z1354,Z6260,Z1354,Z1354⟩,⟨Z2205,Z7538,Z2205,Z2205⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z593,(R (R Z4785 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1472 29),Z6600,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z7786,Z2382,Z2382⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,Z5064,Z988,Z988⟩,⟨(R u36 Z1723 36),Z6882,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z270 u8 8),(R (R Z3998 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1171 u24 24),Z5986,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1998 39),Z7257,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2942⟩,⟨⟨Z519,Z4615,Z519,Z519⟩,⟨Z1384,Z6372,Z1384,Z1384⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7583,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3207⟩,⟨⟨Z671,(R (R Z4811 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1496 93),Z6694,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2424 109),Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1022 88),Z5247,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1815 u100 100),Z7003,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2751⟩,⟨⟨Z340,(R (R Z4030 u8 8) u72 72),Z340,Z340⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6024,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u45 Z2095 45),Z7356,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2997⟩,⟨⟨Z550,(R (R Z4742 u8 8) u72 72),Z550,Z550⟩,⟨Z1414,Z6430,Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z7688,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3268⟩,⟨⟨(R Z774 u80 80),(R (R Z4833 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),Z6766,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2497 49),Z3527⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3855,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z5453,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z7106,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2787⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,⟨Z1322,Z6148,Z1322,Z1322⟩,⟨Z2161,Z7512,Z2161,Z2161⟩,Z3051⟩,⟨⟨(R u16 Z570 16),(R (R Z4763 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1444,Z6548,Z1444,Z1444⟩,⟨(R u45 Z2334 45),Z7735,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4869 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z6809,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2526 49),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3671,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z959,Z4939,Z959,Z959⟩,⟨(R u88 Z1643 88),Z6857,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z3974 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1132 88),Z5841,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1962,Z7209,Z1962,Z1962⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z500,Z4395,Z500,Z500⟩,⟨Z1358,Z6278,Z1358,Z1358⟩,⟨Z2230,Z7543,Z2230,Z2230⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z612 u80 80),(R (R Z4792 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),Z6616,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z7803,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,Z5118,Z993,Z993⟩,⟨Z1755,Z6948,Z1755,Z1755⟩,(R u124 (R u120 Z2659 120) 124)⟩,⟨⟨Z291,(R (R Z4005 u8 8) u72 72),Z291,Z291⟩,⟨(R u88 Z1181 88),Z5994,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z2002 39),Z7281,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2965⟩,⟨⟨Z533,Z4666,Z533,Z533⟩,⟨Z1396,Z6386,Z1396,Z1396⟩,⟨(R u44 Z2255 44),Z7594,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3216⟩,⟨⟨(R Z718 u80 80),(R (R Z4815 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,Z6708,Z1500,Z1500⟩,(R u44 (R u16 Z2454 16) 44),Z3464⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1027 88),Z5256,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u36 Z1821 36),Z7027,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u120 Z2763 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4046 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z6080,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z7376,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3026 124)⟩,⟨⟨Z557,(R (R Z4749 u8 8) u72 72),Z557,Z557⟩,⟨Z1419,Z6500,Z1419,Z1419⟩,⟨(R u109 Z2321 109),Z7697,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u16 Z781 16),(R (R Z4840 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1532 93),Z6773,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2507 113),Z3533⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z5527,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7128,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u120 Z2815 120)⟩,⟨⟨Z475,Z4183,Z475,Z475⟩,⟨Z1329,Z6162,Z1329,Z1329⟩,⟨Z2180,Z7518,Z2180,Z2180⟩,(R u124 Z3083 124)⟩,⟨⟨(R u44 Z574 44),(R (R Z4769 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1448 124),Z6565,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2338 45),Z7747,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z896,(R (R Z4875 u8 8) u72 72),Z896,Z896⟩,⟨(R u29 Z1569 29),Z6817,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2532 49),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z4996,Z970,Z970⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6871,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z3982 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1137 88),Z5958,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1969,Z7238,Z1969,Z1969⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨Z504,Z4467,Z504,Z504⟩,⟨Z1364,Z6352,Z1364,Z1364⟩,⟨(R Z2236 u108 108),Z7555,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3169⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4799 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z6656,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7834,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,Z5203,Z1003,Z1003⟩,⟨(R Z1761 u100 100),Z6958,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z296 u72 72),(R (R Z4014 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1229 88),Z6006,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z2032 39),Z7314,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2976 124)⟩,⟨⟨Z541,(R (R Z4733 u8 8) u72 72),Z541,Z541⟩,⟨Z1406,Z6406,Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z7604,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3237⟩,⟨⟨Z722,(R (R Z4821 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1504 29),Z6753,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2484 u80 80) u108 108),Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z5312,Z1031,Z1031⟩,⟨(R u36 Z1825 36),Z7059,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u120 Z2771 120)⟩,⟨⟨Z406,Z4058,Z406,Z406⟩,⟨(R u93 Z1293 93),Z6106,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z7490,Z2133,Z2133⟩,(R u124 Z3031 124)⟩,⟨⟨Z562,(R (R Z4753 u8 8) u72 72),Z562,Z562⟩,⟨Z1427,Z6514,Z1427,Z1427⟩,⟨(R u109 Z2325 109),Z7706,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u16 Z789 16),(R (R Z4847 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1536 93),Z6795,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2512 113),Z3540⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z1105,Z5593,Z1105,Z1105⟩,⟨(R Z1920 u103 103),Z7144,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2822 120)⟩,⟨⟨Z482,Z4219,Z482,Z482⟩,⟨Z1336,Z6210,Z1336,Z1336⟩,⟨(R Z2185 u108 108),Z7523,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4773 u8 8) u72 72),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1453,Z6580,Z1453,Z1453⟩,⟨(R u109 Z2358 109),Z7758,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3318⟩,⟨⟨Z923,(R (R Z4888 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1583 93),Z6839,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2552 113),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z5007,Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6875,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨Z257,(R (R Z3991 u8 8) u72 72),Z257,Z257⟩,⟨Z1161,Z5974,Z1161,Z1161⟩,⟨Z1975,Z7249,Z1975,Z1975⟩,(R u113 Z2921 113)⟩,⟨⟨Z510,Z4531,Z510,Z510⟩,⟨Z1380,Z6362,Z1380,Z1380⟩,⟨(R Z2240 u108 108),Z7578,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3202⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4804 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),Z6668,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z7846,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1016 88),Z5217,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u39 (R u36 Z1770 36) 39),Z6992,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u39 Z315 39),(R (R Z4024 u8 8) u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6014,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2083,Z7331,Z2083,Z2083⟩,(R u124 Z2986 124)⟩,⟨⟨Z545,(R (R Z4737 u8 8) u72 72),Z545,Z545⟩,⟨Z1410,Z6416,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z7620,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3261⟩,⟨⟨Z767,(R (R Z4827 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1508 29),Z6758,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2490 49),Z3498⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3845,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1039,Z5357,Z1039,Z1039⟩,⟨(R u44 (R u36 Z1829 36) 44),Z7089,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u120 Z2775 120)⟩,⟨⟨(R u65 Z440 65),Z4095,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1310,Z6132,Z1310,Z1310⟩,⟨(R u44 Z2150 44),Z7495,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u16 Z566 16),(R (R Z4757 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1439 u60 60),Z6534,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2330 45),Z7725,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3300⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4853 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z6801,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2519 113),Z3564⟩⟩,⟨⟨⟨Z175,Z3880,Z175,Z175⟩,⟨(R Z1118 u24 24),Z5732,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,Z7177,Z1943,Z1943⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z488,Z4251,Z488,Z488⟩,⟨Z1347,Z6232,Z1347,Z1347⟩,⟨Z2189,Z7531,Z2189,Z2189⟩,(R u124 Z3100 124)⟩,⟨⟨(R u16 Z582 16),(R (R Z4779 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1459 124),Z6588,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2362 109),Z7775,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3325⟩,⟨⟨Z932,(R (R Z4896 u8 8) u72 72),Z932,Z932⟩,⟨(R u93 Z1593 93),Z6845,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2556 113),Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z953,Z4912,Z953,Z953⟩,⟨(R u16 Z1625 16),Z6853,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u49 Z2577 49)⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3885,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u88 Z1124 88),Z5746,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1950,Z7204,Z1950,Z1950⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z497,Z4343,Z497,Z497⟩,⟨Z1355,Z6270,Z1355,Z1355⟩,⟨Z2209,Z7540,Z2209,Z2209⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z594,(R (R Z4786 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1473 29),Z6606,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z7789,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z5066,Z989,Z989⟩,⟨(R u36 Z1724 36),Z6897,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2626⟩,⟨⟨Z281,(R (R Z3999 u8 8) u72 72),Z281,Z281⟩,⟨(R Z1172 u24 24),Z5988,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1999 39),Z7259,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2946⟩,⟨⟨Z522,Z4619,Z522,Z522⟩,⟨Z1385,Z6378,Z1385,Z1385⟩,⟨(R u44 Z2249 44),Z7587,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3208⟩,⟨⟨(R u16 Z682 16),(R (R Z4812 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1497 93),Z6698,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2435,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5251,Z1023,Z1023⟩,⟨(R Z1817 u103 103),Z7007,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2754⟩,⟨⟨Z343,(R (R Z4031 u8 8) u72 72),Z343,Z343⟩,⟨(R u88 (R Z1248 u72 72) 88),Z6028,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u45 Z2096 45),Z7364,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2999⟩,⟨⟨Z551,(R (R Z4744 u8 8) u72 72),Z551,Z551⟩,⟨Z1415,Z6434,Z1415,Z1415⟩,⟨(R u109 Z2318 109),Z7689,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3274⟩,⟨⟨Z776,(R (R Z4836 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1529 93),Z6768,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2502 49),Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3857,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z5492,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u36 Z1834 36),Z7119,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u39 Z2801 39)⟩,⟨⟨Z465,Z4155,Z465,Z465⟩,⟨Z1323,Z6150,Z1323,Z1323⟩,⟨Z2170,Z7513,Z2170,Z2170⟩,(R u124 Z3079 124)⟩,⟨⟨(R u16 Z571 16),(R (R Z4766 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1445,Z6550,Z1445,Z1445⟩,⟨(R u45 Z2335 45),Z7740,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4870 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z6812,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2527 49),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,Z4951,Z960,Z960⟩,⟨(R u88 Z1650 88),Z6858,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z3975 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1133 88),Z5852,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1963,Z7214,Z1963,Z1963⟩,(R u120 Z2883 120)⟩,⟨⟨Z501,Z4427,Z501,Z501⟩,⟨Z1359,Z6292,Z1359,Z1359⟩,⟨Z2232,Z7544,Z2232,Z2232⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4793 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z6626,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7810,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,Z5122,Z997,Z997⟩,⟨Z1756,Z6949,Z1756,Z1756⟩,(R u124 Z2663 124)⟩,⟨⟨Z293,(R (R Z4006 u8 8) u72 72),Z293,Z293⟩,⟨Z1190,Z5996,Z1190,Z1190⟩,⟨(R u39 Z2003 39),Z7285,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R Z2970 u60 60)⟩,⟨⟨Z536,Z4671,Z536,Z536⟩,⟨Z1400,Z6390,Z1400,Z1400⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7596,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3233⟩,⟨⟨(R Z719 u80 80),(R (R Z4817 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),Z6712,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u16 Z2455 16),Z3465⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u88 Z1028 88),Z5293,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u36 Z1822 36),Z7029,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2768⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4047 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z6082,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z7383,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3028 124)⟩,⟨⟨Z559,(R (R Z4750 u8 8) u72 72),Z559,Z559⟩,⟨Z1421,Z6502,Z1421,Z1421⟩,⟨(R u109 Z2322 109),Z7699,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3293⟩,⟨⟨(R u16 Z783 16),(R (R Z4842 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1533 93),Z6774,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2508 113),Z3534⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,Z5531,Z1091,Z1091⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7129,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2817 120)⟩,⟨⟨Z476,Z4195,Z476,Z476⟩,⟨Z1330,Z6167,Z1330,Z1330⟩,⟨Z2182,Z7520,Z2182,Z2182⟩,(R u124 Z3085 124)⟩,⟨⟨(R u44 Z575 44),(R (R Z4770 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1449 124),Z6568,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2339 45),Z7754,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 Z3309 124)⟩,⟨⟨Z905,(R (R Z4883 u8 8) u72 72),Z905,Z905⟩,⟨(R u93 Z1580 93),Z6833,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2549 113),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z5001,Z971,Z971⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6872,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2604 113)⟩,⟨⟨Z244,(R (R Z3983 u8 8) u72 72),Z244,Z244⟩,⟨Z1140,Z5964,Z1140,Z1140⟩,⟨Z1971,Z7239,Z1971,Z1971⟩,(R u120 Z2887 120)⟩,⟨⟨Z506,Z4487,Z506,Z506⟩,⟨Z1368,Z6357,Z1368,Z1368⟩,⟨(R Z2237 u108 108),Z7556,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3181⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4800 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z6658,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7835,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z5206,Z1004,Z1004⟩,⟨(R Z1762 u100 100),Z6962,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z297 u72 72),(R (R Z4015 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6008,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u39 (R u36 Z2035 36) 39),Z7319,(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,(R u124 Z2983 124)⟩,⟨⟨Z542,(R (R Z4734 u8 8) u72 72),Z542,Z542⟩,⟨Z1407,Z6408,Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z7606,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3258⟩,⟨⟨Z724,(R (R Z4824 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1505 29),Z6754,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2485 u80 80),Z3491⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1032 88),Z5314,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7067,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u120 Z2772 120)⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,Z6114,Z1304,Z1304⟩,⟨Z2136,Z7491,Z2136,Z2136⟩,(R u124 Z3032 124)⟩,⟨⟨Z563,(R (R Z4754 u8 8) u72 72),Z563,Z563⟩,⟨Z1430,Z6518,Z1430,Z1430⟩,⟨(R u109 Z2326 109),Z7711,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u16 Z790 16),(R (R Z4848 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1552,Z6797,Z1552,Z1552⟩,(R u113 Z2513 113),Z3542⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3877,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1114,Z5691,Z1114,Z1114⟩,⟨Z1924,Z7147,Z1924,Z1924⟩,(R u120 Z2869 120)⟩,⟨⟨Z483,Z4227,Z483,Z483⟩,⟨Z1341,Z6212,Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z7525,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3093 124)⟩,⟨⟨Z579,(R (R Z4775 u8 8) u72 72),Z579,Z579⟩,⟨(R u124 Z1455 124),Z6582,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),Z7761,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3319⟩,⟨⟨Z927,(R (R Z4889 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1590 93),Z6840,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2553 113),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,Z5022,Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6876,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2614 113)⟩,⟨⟨Z265,(R (R Z3993 u8 8) u72 72),Z265,Z265⟩,⟨Z1167,Z5976,Z1167,Z1167⟩,⟨(R u39 Z1984 39),Z7251,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z511,Z4551,Z511,Z511⟩,⟨Z1381,Z6366,Z1381,Z1381⟩,⟨(R u44 Z2243 44),Z7579,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3203⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4806 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z6672,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2412 109),Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5221,Z1018,Z1018⟩,⟨(R (R Z1812 u100 100) u103 103),Z6995,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2731⟩,⟨⟨(R u39 Z318 39),(R (R Z4026 u8 8) u72 72),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u88 Z1238 88),Z6016,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 Z2084 45),Z7344,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2987 124)⟩,⟨⟨Z546,(R (R Z4738 u8 8) u72 72),Z546,Z546⟩,⟨Z1411,Z6418,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z7622,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3263⟩,⟨⟨(R Z771 u80 80),(R (R Z4829 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1509 29),Z6759,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2492 49),Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z5362,Z1042,Z1042⟩,⟨(R u36 Z1830 36),Z7091,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z6134,Z1316,Z1316⟩,⟨(R u44 Z2151 44),Z7496,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3041⟩,⟨⟨Z567,(R (R Z4759 u8 8) u72 72),Z567,Z567⟩,⟨Z1440,Z6536,Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z7729,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4854 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z6803,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2521 113),Z3566⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,⟨(R Z1119 u24 24),Z5733,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1945,Z7179,Z1945,Z1945⟩,(R u120 Z2874 120)⟩,⟨⟨Z489,Z4267,Z489,Z489⟩,⟨Z1348,Z6238,Z1348,Z1348⟩,⟨(R u44 Z2197 44),Z7533,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4782 u8 8) u72 72),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1460,Z6592,Z1460,Z1460⟩,⟨(R u109 Z2363 109),Z7782,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3326⟩,⟨⟨Z933,(R (R Z4897 u8 8) u72 72),Z933,Z933⟩,⟨(R u93 Z1594 93),Z6847,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2557 113),Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24322 ok24322)
