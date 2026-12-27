import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s32146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 7969885260326791331908) (lf 57349)) (node (lf 1515685) (lf 1080987066810892384) (lf 1515685) (lf 1515685)) (node (lf 57729796874311) (lf 9371954894725486215220) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 138004279394384) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004103) (lf 3490135) (lf 9445804952201567518828) (lf 13490004103)) (node (lf 1466419) (lf 7822284264148849655836) (lf 1466419) (lf 1466419)) (node (lf 15973564614) (lf 8265105225299742343240) (lf 15973564614) (lf 15973564614)) (node (lf 139104396091565) (lf 9002839845076273135624) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645553156100) (lf 864780749122306076) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639157) (lf 112160789856286) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 1130522262853320712) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415253) (lf 8707836057283482812428) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946329101) (lf 963869282075697204) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 8264961095818015064110) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 891802896575283236) (lf 16980386013) (lf 16980386013)) (node (lf 115457138711704186634616894) (lf 1098960780235767830) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335435) (lf 3391789) (lf 8707908145663846449220) (lf 1335435)) (node (lf 15772016811) (lf 17046986878) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527523827993837576) (lf 9371846809433940754486) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6912794663) (lf 1062977065811017832) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3162467) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 9298077833243826683932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 117661435084876) (lf 16309199059) (lf 16309199059)) (node (lf 13503584177088541573222) (lf 9445624753240890982408) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7822230220957683957892) (lf 1134996726765027356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564861) (lf 7822203208151649861676) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 1062934733606715404) (lf 53332287348809) (lf 53332287348809)) (node (lf 1103514964915290292) (lf 8781388847497343172622) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 104464276209814) (lf 918841539252813888) (lf 104464276209814) (lf 104464276209814)) (node (lf 17248559289) (lf 8855355985369596788782) (lf 17248559289) (lf 17248559289)) (node (lf 6510338137) (lf 1130531060959739942) (lf 6510338137) (lf 6510338137)) (node (lf 70927023743041) (lf 891802891542118436) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221568645) (lf 3309881) (lf 9076770970644182138950) (lf 13221568645)) (node (lf 15906218125) (lf 7822194192156302082076) (lf 15906218125) (lf 15906218125)) (node (lf 1679563) (lf 139650191573046) (lf 1679563) (lf 1679563)) (node (lf 1621357445551800392) (lf 1153059509825962102) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 96217938911371) (lf 3482023) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 138548935098396) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771155) (lf 9298239993616737894484) (lf 134704738771155) (lf 134704738771155)) (node (lf 1974385) (lf 8781713103371979554824) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 954849988058832926) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 105564659515436) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 1130485979774369812) (lf 778333) (lf 778333)) (node (lf 1144050111280365750) (lf 9076861011850404134926) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351843) (lf 1144019866924638272) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 7084369478396991160372) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 1130538758749208632) (lf 827427) (lf 827427)) (node (lf 1157564759124345056) (lf 882796791798988838) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 1099008059235991632) (lf 4764917767)) (node (lf 16040583343) (lf 7379508363183486566428) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114897932) (lf 9371909865326282195008) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 9445399573259522048008) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 663565) (lf 3506557) (lf 663565) (lf 663565)) (node (lf 135802505322663) (lf 8264952079822667284510) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 138554572243056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952559) (lf 9002839847275296391180) (lf 17248952559) (lf 17248952559))) (node (node (lf 14563844233) (lf 918841537910636588) (lf 14563844233) (lf 14563844233)) (node (lf 16980091061) (lf 117659287601196) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1130493676490096662) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672121417788) (lf 9003074038853966594068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10846928735012479320070) (lf 13691805772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736542807803314182) (lf 7896107282434980642868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 1130538759554515012) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 972878680488017976) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 9076689904751377694788) (lf 548871)) (node (lf 1515657) (lf 15033983072) (lf 1515657) (lf 1515657)) (node (lf 57729259986953) (lf 139650057355316) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 134148203872283) (lf 16443547845) (lf 16443547845))) (node (node (lf 1646729) (lf 3359067) (lf 1646729) (lf 1646729)) (node (lf 16308936883) (lf 9298023790048298139676) (lf 16308936883) (lf 16308936883)) (node (lf 130855441318030) (lf 131954818023496) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127393965) (lf 7969876220142187741192) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 918823944650850332) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 116558836432926) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415255) (lf 1130534357481406472) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724904574675183108148) (lf 9445795892225754628108) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 846763051944411276) (lf 12080144436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 8265006131814288850990) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1130522264732368932) (lf 14832803997) (lf 14832803997)) (node (lf 141304358953151) (lf 9076843001849941131286) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1089541) (lf 3359023) (lf 9076897070334237114436) (lf 1089541)) (node (lf 59926403964965) (lf 6420178592157042720796) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906183) (lf 8265096208204882935862) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 1153049058358591592) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3211625) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 116558702215196) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 9371954907919625748556) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 1071931485487497224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47830836371463) (lf 774708756708950046) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 7527082324569524437036) (lf 2056381) (lf 2056381)) (node (lf 1549291054346960968) (lf 1130538755796418572) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 69826975260759) (lf 828740402130911246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6509813789) (lf 963877535526600768) (lf 6509813789) (lf 6509813789)) (node (lf 614467) (lf 9371900848231422787630) (lf 614467) (lf 614467)) (node (lf 8657838161) (lf 1130537658029604902) (lf 8657838161) (lf 8657838161)) (node (lf 70926889394241) (lf 1044925280483409956) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 9445777909713082318918) (lf 11074183301)) (node (lf 61026049810471) (lf 94568469331996) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 9371846814931498893376) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 7969624018563054534664) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480967) (lf 3162487) (lf 10671480967) (lf 10671480967)) (node (lf 65425170161703) (lf 8264916051025648255006) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470319253) (lf 123159664394326) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856913489) (lf 9445804897225986129928) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 1008913529518686238) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 109962706092076) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 882786895388696596) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 9445840929321540042766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10773348927599370608674) (lf 13422362691) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907571875973) (lf 8855256909476329340980) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 107757508788251) (lf 1892581) (lf 1892581)) (node (lf 1157564758318907584) (lf 1062940778772955174) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 1108019656671526992) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 8855247889082935050268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 9371954901322555981888) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 675614716265152520) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 100066161770526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 137997836312584) (lf 1761367) (lf 1761367)) (node (lf 17248952553) (lf 891789697402585100) (lf 17248952553) (lf 17248952553))) (node (node (lf 118757323341960) (lf 1080971124496269356) (lf 118757323341960) (lf 118757323341960)) (node (lf 9298023808193998979228) (lf 9371954890327439704108) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321749) (lf 1130512368188047382) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 7305658333195195957270) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282355879) (lf 1008922871206674499) (lf 12282355879) (lf 12282355879)) (node (lf 13490512007) (lf 7896125296833490157620) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 138001997496390) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 1098979471933440056) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1071964470836330564) (lf 1204357)) (node (lf 1044936279761125512) (lf 1144037461594194016) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745221) (lf 105565330604086) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 140754333728848) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 7896107269240841109532) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 139651399532616) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368015970476) (lf 9076680864566774104072) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295474325) (lf 1008895937198424092) (lf 14295474325) (lf 14295474325)) (node (lf 516157) (lf 8855446048566051340318) (lf 516157) (lf 516157)) (node (lf 1108004270019068102) (lf 1153059502443986952) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 134706483601589) (lf 6051207674188580175886) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8117414155484147122316) (lf 900819985864613942) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 7822320302841473335342) (lf 17114325167) (lf 17114325167)) (node (lf 9298167940976408625308) (lf 1130537657895387172) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153061709118619838) (lf 7305658340891777351716) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 1062958370958999622) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 8264852999531353325596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502109321) (lf 9298122883533751631926) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 1099008059235991579) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 3195245) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 117658213859356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 139651667968076) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735727) (lf 8560262102494514708488) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777044238822162438) (lf 810734798842003486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 98967589650476) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 137998239399950) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798732086116386390070) (lf 972855590743834638) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 532509) (lf 1080969474624847936) (lf 532509) (lf 532509)) (node (lf 1663171) (lf 8855446057362144362542) (lf 1663171) (lf 1663171)) (node (lf 15101296856) (lf 1130512370469748792) (lf 15101296856) (lf 15101296856)) (node (lf 141304359002305) (lf 1107975676206120996) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1062968266563715152) (lf 1105927)) (node (lf 11142328842320922066958) (lf 7822203199355556839452) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388872717) (lf 9298077853035035983936) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 9445363544462503018504) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739465) (lf 3449251) (lf 1006739465) (lf 1006739465)) (node (lf 135802102669491) (lf 6641611579735509680158) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 138552827412566) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577380161132323242064) (lf 6051171644292049518604) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7896026205551422750854) (lf 10940039198) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 8265060173910305767468) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 137998642053140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 8560181044298291658772) (lf 2072827) (lf 2072827))) (node (node (lf 11611185285) (lf 963882476215304259) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 7527136372163099492404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 1130522266879852612) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 8707908129171172032550) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 9003056061838852423768) (lf 13355835527)) (node (lf 1581231) (lf 7527091322972686172188) (lf 1581231) (lf 1581231)) (node (lf 990904631520952460) (lf 138551351017536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630988) (lf 9445471630853560107016) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8855301933377975222302) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1130484879457419272) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 972854491232206860) (lf 16577896691) (lf 16577896691))) (node (node (lf 118759605043336) (lf 1144008874291871788) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362592287) (lf 9372080991117006307372) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 1130533258909286422) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 882787995705966614) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100617059360903) (lf 14227767363) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 9298077846437966217268) (lf 15503777927) (lf 15503777927)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 9003056044246666379320) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 8560262135479863541828) (lf 1204359)) (node (lf 7181033515) (lf 1135039060579942512) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852041) (lf 7896107283534492270646) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 1130534362850115672) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 7896125283639350624284) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965257) (lf 8855392030659290234956) (lf 7583965257) (lf 7583965257)) (node (lf 62129856929839) (lf 8560181037701221892104) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626117) (lf 1080971123422527516) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 9298239963929923944478) (lf 516147) (lf 516147)) (node (lf 1108003719927611542) (lf 1130504670935449612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 134705544077493) (lf 7305649321597894688782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86441664369572064459407374) (lf 1144014369366499382) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8657575993) (lf 9298059828740921819182) (lf 8657575993) (lf 8657575993)) (node (lf 8523604055) (lf 1130511269750145062) (lf 8523604055) (lf 8523604055)) (node (lf 70927023841393) (lf 7305793448880598712356) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1153030364848586822) (lf 4630683653)) (node (lf 11611185293) (lf 9371657643955939688476) (lf 11611185293) (lf 11611185293)) (node (lf 8560262138234951729288) (lf 9371954895824997842998) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 9298167905236374257692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 123159530176596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 8707908112678497615880) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 878307491057238046) (lf 14429642899) (lf 14429642899)) (node (lf 1400987) (lf 100067101294636) (lf 1400987) (lf 1400987)) (node (lf 15101272277) (lf 1130534357884059662) (lf 15101272277) (lf 15101272277)) (node (lf 140204310323415) (lf 1107963581578215438) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1297089473536049180) (lf 12885450816) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 42336097181701) (lf 131953073193006) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877)) (node (lf 141304224686305) (lf 9003074047650059616292) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 1062977062656868432) (lf 4764803079)) (node (lf 16040452267) (lf 9297942725255005323292) (lf 16040452267) (lf 16040452267)) (node (lf 100344237589254090412032012) (lf 9298113881832055013440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 7305577260705321746440) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435940873) (lf 3391869) (lf 5435940873) (lf 5435940873)) (node (lf 100617327796375) (lf 8264925058224903012382) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 9372026976508780085344) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363565) (lf 8707610877302113878028) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416376969) (lf 1144001175226966046) (lf 12416376969) (lf 12416376969)) (node (lf 12953559197) (lf 8855392013067104190508) (lf 12953559197) (lf 12953559197)) (node (lf 1810587) (lf 1130534358286712852) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 1098959680724140052) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 1080976068271767619) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 8855301945472603127860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 9002893914660080746552) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3473749) (lf 9003074085033454960744) (lf 1122313)) (node (lf 1974445) (lf 9297978754052024352796) (lf 1974445) (lf 1974445)) (node (lf 16040681671) (lf 112163608428616) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639725) (lf 9445480638052814864392) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1220629) (lf 1220629)) (node (lf 171528109367350) (lf 109961766567966) (lf 171528109367350) (lf 171528109367350)) (node (lf 103367511405016791359471638) (lf 1130504670667014152) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 1098955282677628940) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 1008901984982138926) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 98967723868206) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 1153059503383511062) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 8560181045397803286550) (lf 2089087) (lf 2089087))) (node (node (lf 1515687) (lf 1080981565829988419) (lf 1515687) (lf 1515687)) (node (lf 48933166964805) (lf 117659824472116) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 1153059506604736582) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 9445804923614265196600) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 8560181070686570725444) (lf 155653)) (node (lf 1351817) (lf 1080987068958376032) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 131953475846196) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 129752774836304) (lf 16443613413) (lf 16443613413))) (node (node (lf 1122437) (lf 3178841) (lf 9076897092324469669996) (lf 1122437)) (node (lf 3691421747) (lf 8265006121918684200988) (lf 3691421747) (lf 3691421747)) (node (lf 13557612686) (lf 117661166649416) (lf 13557612686) (lf 13557612686)) (node (lf 132507057627309) (lf 9445561702846107680776) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10537312403) (lf 864776894858919964) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 9298077834343338311710) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748119) (lf 1130531058946473992) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329415221) (lf 9076770938758344933388) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127663780156267462668) (lf 1008905279020490804) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 100067235512366) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 1130512369127571492) (lf 15101304989) (lf 15101304989)) (node (lf 115457138711704186097745982) (lf 1107967979624726550) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1597579) (lf 3440941) (lf 9076843027138708570180) (lf 1597579)) (node (lf 8633859947400709554314) (lf 17046683715) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 7822338321638029361206) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 9371864809538799108124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 8855446073854818779212) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834670) (lf 972852292208951304) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 1134992876326379548) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 8264925065921484406828) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 1130533258238197772) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298262528114529304756) (lf 9002749776382260445198) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 104464276209806) (lf 954868679756505152) (lf 104464276209806) (lf 104464276209806)) (node (lf 1153027620231151800) (lf 112161863598126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70925010280529) (lf 1062940781927301158) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023611969) (lf 8560181053094384680996) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 8707908146763358076998) (lf 10000375941)) (node (lf 130303739076749) (lf 7895981168451274506268) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551784008) (lf 6789032397843495747592) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10671480971) (lf 3195253) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508503) (lf 139648446742556) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530389) (lf 138552693194836) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 9003074032256896827400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 963857187447791646) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 9298023798844391161900) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 1130493676355878932) (lf 761931) (lf 761931)) (node (lf 1144050111280234678) (lf 9445795893325266255886) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368227) (lf 918844280247222339) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 7379517383576880857140) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 1153059505665212472) (lf 942183) (lf 942183)) (node (lf 1157564759124345024) (lf 891803991053746214) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 1108015258624950352) (lf 4765048839)) (node (lf 16040452239) (lf 7527082315773431414812) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 8855446067257749012544) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722712141) (lf 6124994647185017716744) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 663561) (lf 3539325) (lf 663561) (lf 663561)) (node (lf 135801968320663) (lf 98966650126366) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 139654083887216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 882782498147827724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14564139157) (lf 954857684640227372) (lf 14564139157) (lf 14564139157)) (node (lf 12684992669) (lf 8855446056262632734764) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 1130494776001740822) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 9076861015148939018260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144912193109418018) (lf 1135019264605519939) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 1153029265336860699) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 1044936275599687736) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 972885277557784644) (lf 77978150488493595035746308)) (node (lf 1908921) (lf 1135030262339436640) (lf 1908921) (lf 1908921)) (node (lf 48933703852101) (lf 7379562420672666271798) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 134150821412944) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 9371810766343270563868) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 9298239987019668127816) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 8560172030501967134728) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525670547) (lf 918820090991370268) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 8855401012569777553438) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 1130537656016338952) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101521842143284) (lf 9076897039547911536652) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 990878240020267148) (lf 1135006070465912884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 105564793733166) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 1130531060825522212) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887615) (lf 9076861016248450646038) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3408175) (lf 9445831951809099235396) (lf 872488965)) (node (lf 59926403915789) (lf 7084261378811794538524) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 116560447045686) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 1153059508886437992) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3260777) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 9298113862040845713436) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 131955086458956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 1098953083654373384) (lf 16175194347) (lf 16175194347))) (node (node (lf 47832447049751) (lf 774706001822973982) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 7896017206044386557996) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 1153059502712422412) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260727) (lf 882783597659455502) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 532511) (lf 1008911880586788928) (lf 532511) (lf 532511)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 106390194929471084095537232) (lf 1130538757541249062) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70926084087873) (lf 1062939679261327396) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 9076861042636729712710) (lf 13221666949)) (node (lf 61026049777679) (lf 6715398554930970476572) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 7822338327135587500096) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 8707493781512778776584) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 8855211861385427648542) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 9298167937122211463254) (lf 121510599237829) (lf 121510599237829)) (node (lf 70926084186217) (lf 9076897037348888281096) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118208171532423) (lf 1080953531370700830) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 9371846803936382615596) (lf 4094074909) (lf 4094074909)) (node (lf 778267) (lf 1130511268542185492) (lf 778267) (lf 778267)) (node (lf 2056315) (lf 738671708118220820) (lf 2056315) (lf 2056315))) (node (node (lf 10773348923200854310916) (lf 13423370312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 100067638165556) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 107762542051396) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 1098969576328790054) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 1153055653616320592) (lf 13355786375)) (node (lf 1433773) (lf 98966515908636) (lf 1433773) (lf 1433773)) (node (lf 121509793800333) (lf 131954281152576) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 9002686722688942260232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 7527136360068471586846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 138004682096667) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 7969885229540465754124) (lf 1990771) (lf 1990771))) (node (node (lf 118759605059732) (lf 11544059948) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564735) (lf 9372026947921477763116) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 137998776270870) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 747680006884605974) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282290311) (lf 1080980466318344259) (lf 12282290311) (lf 12282290311)) (node (lf 127008023060679) (lf 8265060178308352278580) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 1130522267014070342) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 1107986671322398776) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1098986069003206724) (lf 1335429)) (node (lf 3154485291) (lf 1144037459110920259) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 9298023804341949300790) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 1130531064315183192) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 109961632350236) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 9372081006510169096264) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 9445615746041636225032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925125) (lf 1008913529384468508) (lf 12147925125) (lf 12147925125)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 972895731106496662) (lf 1130484879725854732) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104664461525) (lf 6125057700878335901710) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 1080963973643788342) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 7896107279136445759534) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 1130538757407031332) (lf 6510338135) (lf 6510338135)) (node (lf 1153061709118554302) (lf 747687703466000420) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 1071965570347958342) (lf 2483134469)) (node (lf 11611234445) (lf 8855148809891132719132) (lf 11611234445) (lf 11611234445)) (node (lf 1044953874296258756) (lf 8855446061760190873654) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781927) (lf 1130537662727225452) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3162479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 9298122869240100470812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 9372081008709192351820) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194287) (lf 8707836055084459556872) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777044239291965446) (lf 819741998096760862) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466539) (lf 9297969755648862617644) (lf 1466539) (lf 1466539)) (node (lf 15101272279) (lf 1130531059349127182) (lf 15101272279) (lf 15101272279)) (node (lf 13798700558169410289718) (lf 1044913185855504398) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794653) (lf 1080969471201927232) (lf 794653) (lf 794653)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 140752589652184) (lf 101165472284728) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304358904033) (lf 1153011673150914596) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1098997064119550032) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 8264925057125391384604) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 9371864829330008408128) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 8707502788712033533960) (lf 7449960491) (lf 7449960491))) (node (node (lf 122893) (lf 3187075) (lf 122893) (lf 122893)) (node (lf 135802505339063) (lf 7527055295275178770462) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307415701) (lf 139652339056726) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577380161132323209296) (lf 8707502790911056789516) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10134659209) (lf 10603749406) (lf 10134659209) (lf 10134659209)) (node (lf 8389107741) (lf 112161729380396) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 1130522263658627092) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 9076689878363098628116) (lf 2089211) (lf 2089211))) (node (node (lf 12148056197) (lf 1008918477656555596) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 7822284277342989189172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 1044942876092203076) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 9076861025044543668262) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 9076843038133824847960) (lf 11208417415)) (node (lf 1974447) (lf 7822239228152575868956) (lf 1974447) (lf 1974447)) (node (lf 1062962225558880396) (lf 139650862661696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091627) (lf 7305658325498614562824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 734173611149213724) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 105563719991326) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 1130485978969063432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 1044912086343876620) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 1144008871808360492) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 7379508373079091216430) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 1130534358420930582) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 8560172038198548529174) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8486322024707295297670) (lf 1135023662652096579) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 8265096207105371308084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 1130534361642156102) (lf 7315693605) (lf 7315693605)) (node (lf 3162391) (lf 9003074058645175894072) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 8707836088069808390212) (lf 1335431)) (node (lf 11745468587) (lf 1144046255204073539) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1130537661385048152) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020136461) (lf 3473761) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864357) (lf 8265060165114212745244) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096337) (lf 116561923440716) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574823) (lf 8707754990291166740488) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670533) (lf 10940022812) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 138549069316126) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 1130512367516958732) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 738668409583337486) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 105014031999119) (lf 900825483422752832) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664705601592) (lf 9371846805035894243374) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6376054815) (lf 1130512369261789222) (lf 6376054815) (lf 6376054815)) (node (lf 70927023841377) (lf 882795692287361060) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630814725) (lf 3178809) (lf 8560262136579375169606) (lf 4630814725)) (node (lf 15906218149) (lf 6420241642551826022428) (lf 15906218149) (lf 15906218149)) (node (lf 1044953874296258696) (lf 131953610063926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621357445551800420) (lf 1153059509289091182) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 2080497671) (lf 3375473) (lf 2080497671) (lf 2080497671)) (node (lf 9002857885867424645268) (lf 131951865233436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 9298167936022699835476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 9003056017858387312648) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546503) (lf 900806791725080606) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 7527136367765052981292) (lf 2056347) (lf 2056347)) (node (lf 14564368585) (lf 1130538755930636302) (lf 14564368585) (lf 14564368585)) (node (lf 140204310323383) (lf 1152999578523009038) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 138550143057966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1130533261190987832) (lf 876645) (lf 876645)) (node (lf 141304224686273) (lf 9076861023945032040484) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 1099005860212703312) (lf 2617368583)) (node (lf 11745419407) (lf 9371729701549977747484) (lf 11745419407) (lf 11745419407)) (node (lf 100344827885064449117683724) (lf 9371900858127027437632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 666607517010395144) (lf 16040943787) (lf 16040943787))) (node (node (lf 663567) (lf 3416479) (lf 663567) (lf 663567)) (node (lf 135801968418983) (lf 95668115193886) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 138553498501216) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 7231952416195958210572) (lf 16175194349) (lf 16175194349))) (node (node (lf 14563860617) (lf 783720904101576748) (lf 14563860617) (lf 14563860617)) (node (lf 16980123837) (lf 116559775957036) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 70926889558125) (lf 1107966880113098772) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1368103) (lf 1080976073842098252) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 891813886658396216) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899020805) (lf 3359063) (lf 9076861061328427384936) (lf 4899020805)) (node (lf 16174817453) (lf 9371765730346996776988) (lf 16174817453) (lf 16174817453)) (node (lf 13624729743) (lf 9298077857433082495048) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091621) (lf 7305739390291907379208) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 774704902311346204) (lf 46732801187861) (lf 46732801187861)) (node (lf 171528109367348) (lf 7896125284738862252062) (lf 171528109367348) (lf 171528109367348)) (node (lf 103367511432038939215052822) (lf 1130511267736879112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 1107962482066587660) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 11677491246) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 7084369475098456277038) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1130494776941264932) (lf 8389369885) (lf 8389369885)) (node (lf 70927023792239) (lf 972859988790345750) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1368201) (lf 14362001475) (lf 1368201) (lf 1368201)) (node (lf 57729259987013) (lf 8855446060660679245876) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 118757658394704) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 9445831945212029468728) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 8707755023276515573828) (lf 548869)) (node (lf 1908901) (lf 15033720928) (lf 1908901) (lf 1908901)) (node (lf 57730333745223) (lf 9298239976024551850036) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 138004547862608) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3277145) (lf 9445831973799331790956) (lf 13490004101)) (node (lf 12282405043) (lf 8855301932278463594524) (lf 12282405043) (lf 12282405043)) (node (lf 15973564558) (lf 123158724870216) (lf 15973564558) (lf 15973564558)) (node (lf 139104127590605) (lf 7305793433487435923464) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925139) (lf 878307490923020316) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 8265096195010743402526) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415303) (lf 1062934733338279944) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 9003074034455920082956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 1080971125033140276) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 7527136368864564609070) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 90170356006948) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 1153003976569520150) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3457325) (lf 9445777908613570691140) (lf 1597587)) (node (lf 1417261) (lf 17047249022) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 8265060179407863906358) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 3342691) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740181) (lf 7896161312436369653788) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 123158993305676) (lf 16309215443) (lf 16309215443)) (node (lf 13503521126143666995246) (lf 1044909887320621064) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650327059) (lf 1144003926019784732) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 1549287205854937160) (lf 1130537656284774412) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1135041811574325428) (lf 9076536752677232869390) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253981) (lf 954870336271843392) (lf 253981) (lf 253981)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 6510288977) (lf 1130533259983028262) (lf 6510288977) (lf 6510288977)) (node (lf 70926889525345) (lf 9076689887159191650340) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 9003056051943247773766) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 109964048269376) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 7305541231908302716936) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222795) (lf 3277173) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 9372080982320913285148) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 139652204838996) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946257) (lf 9076861008551869251592) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429905047) (lf 1008895937332641822) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 9371810775139363586092) (lf 4362575901) (lf 4362575901)) (node (lf 761883) (lf 1130494775867523092) (lf 761883) (lf 761883)) (node (lf 1112522164304265398) (lf 9445804900524521013262) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 963880277192015939) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 7896026217641687826484) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 891820488761327684) (lf 843843) (lf 843843)) (node (lf 1157564759124213952) (lf 972868784883367974) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 1153051255569743952) (lf 9597689991)) (node (lf 131403384971407) (lf 7822230220953321111580) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 7231799291609604079624) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080049508360) (lf 3359103) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7010591510958326464662) (lf 7379517371482252951582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 9372081028500401651824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177961) (lf 7969876222341210996748) (lf 16175177961) (lf 16175177961))) (node (node (lf 14564139145) (lf 963864884029186092) (lf 14564139145) (lf 14564139145)) (node (lf 16980091053) (lf 123156845821996) (lf 16980091053) (lf 16980091053)) (node (lf 1126020867216195738) (lf 1130504671606538262) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 141304224719085) (lf 9445831925420820168724) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10847144907794593103878) (lf 1135019269370642508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052551) (lf 109963242962996) (lf 14430052551) (lf 14430052551)) (node (lf 8929278100447367282850) (lf 1153059506470518852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1062950674377605176) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 1044942872669454404) (lf 1106053)) (node (lf 1908873) (lf 1135030259721961539) (lf 1908873) (lf 1908873)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 138005084799056) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 7527172387765978988572) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 9372026963314640552008) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 8707745983091911983112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10537312389) (lf 918841536836894748) (lf 10537312389) (lf 10537312389)) (node (lf 1515701) (lf 117658348077086) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 1130538755527983112) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 9445840928222028414988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990895282651873428) (lf 1144013269854871604) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 9298023799943902789678) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1130533259848810532) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118619886) (lf 9445831926520331796502) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 972886377069412422) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 7526983236581629083676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 8855401025763917086774) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 1071986464089030764) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3309929) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 9371900838335818137628) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 9372026965513663807564) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 1107960283043332104) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256632915856606773254) (lf 783715955963707422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564843) (lf 8264952087519248678956) (lf 1564843) (lf 1564843)) (node (lf 119311441764553) (lf 1130494775464869902) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975031351) (lf 8707745986390446866446) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 794655) (lf 1008911876090257472) (lf 794655) (lf 794655)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 1153059504457252902) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304359002353) (lf 1071946878650286116) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 9076897071433748742214) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 7084333436405832597532) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551710789) (lf 8265060184905422045248) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145161) (lf 9002641686692668473352) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745353871) (lf 3277175) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 94568603549726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007239381) (lf 131955757547606) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695761) (lf 9445831918823750402056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 1080950779504255006) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 7822338316140471222316) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 1130512368053829652) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 828743700665794580) (lf 1024123) (lf 1024123))) (node (node (lf 10773348927598900822020) (lf 954875276826345539) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 9297978767246163886132) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 107760394567748) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1107976775717748774) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 1153056753127964752) (lf 10134610055)) (node (lf 12953444525) (lf 7084369465202851627036) (lf 12953444525) (lf 12953444525)) (node (lf 130305886822541) (lf 9298239982621621616704) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 738665111048454152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 7822284265248361283614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1130480481410842632) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 8560181039900245147660) (lf 7986913395) (lf 7986913395))) (node (node (lf 972878684649324680) (lf 11543273516) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592311) (lf 138550008840236) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 1130522263792844822) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 828744800177422358) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503646887) (lf 1080980471888609364) (lf 15503646887) (lf 15503646887)) (node (lf 15503909063) (lf 8855355988668131672116) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 1044943975603830854) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 1153022668267192376) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1107993268392165444) (lf 1597573)) (node (lf 7181017131) (lf 16107462768) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 9371810780636921724982) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 1062968269717995608) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 9298059818845317169180) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192777) (lf 7896161338824648720460) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 891787498379329544) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295408773) (lf 1080953531236483100) (lf 14295408773) (lf 14295408773)) (node (lf 499739) (lf 9298167906335885885470) (lf 499739) (lf 499739)) (node (lf 1108004270019068054) (lf 1130493675819008012) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664461493) (lf 6789140487533087719438) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563215) (lf 12215148598) (lf 2080563215) (lf 2080563215)) (node (lf 1581121) (lf 8265042160611307880494) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 1153059504323035172) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678910) (lf 8560036937906308562980) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 1098987168514834502) (lf 4630618117)) (node (lf 15906218155) (lf 86871887822876) (lf 15906218155) (lf 15906218155)) (node (lf 972888033719779464) (lf 123157516910646) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15503777959) (lf 1153059509154873452) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707914) (lf 3244399) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759956) (lf 8855446047466539712540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 117661971955796) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718443) (lf 9002983960264349253640) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 7084369473998944649260) (lf 1466523) (lf 1466523)) (node (lf 14564384969) (lf 1062934733740933134) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421719) (lf 1062927584633421838) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6510092317) (lf 1080971125838446656) (lf 6510092317) (lf 6510092317)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 17181712604) (lf 138001057972280) (lf 17181712604) (lf 17181712604)) (node (lf 141304358904001) (lf 8707908128071660404772) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1108004263508508752) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 8855220867485170778140) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 9076437670186895654920) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435940877) (lf 3219847) (lf 5435940877) (lf 5435940877)) (node (lf 135802102669479) (lf 7822203200455068467230) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 131956428636256) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577380161132188991568) (lf 7231790286609372577804) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12416376981) (lf 1134993975838007326) (lf 12416376981) (lf 12416376981)) (node (lf 12953559221) (lf 9371864818334892130348) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1044916484390387732) (lf 2056435) (lf 2056435))) (node (node (lf 99517413499013) (lf 1008918473160097859) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 7896071253637961613364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1130531062973005892) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 882806687403638840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 9076861052532334362712) (lf 13355901063)) (node (lf 16174817455) (lf 8264961085922410414108) (lf 16174817455) (lf 16174817455)) (node (lf 1062970472097464460) (lf 9372081002112122585152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 747672310303211528) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161436819) (lf 711654507528044572) (lf 14161436819) (lf 14161436819)) (node (lf 1405158271937331252) (lf 9298023791147809767454) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103366625961301253300994070) (lf 1130493675550572552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 1062926485121794060) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 864786796906020910) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 7896017207143898185774) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 1130537656955863062) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 8707745990788493377558) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368229) (lf 1144030862041055299) (lf 1368229) (lf 1368229)) (node (lf 1646665) (lf 116560312827956) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1130537660177088582) (lf 7852564549) (lf 7852564549)) (node (lf 3277079) (lf 9076861034940148318264) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 9002983993249698086980) (lf 1597575)) (node (lf 11611234443) (lf 16912769148) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 109963377180726) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1130538760896692312) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167620109) (lf 3490145) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864341) (lf 8855355975473992138780) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 9298113888429124780108) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 9002902895471056437256) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 139648580960286) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 137998105182220) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 7969732108252646506510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 855771350710796430) (lf 918839888039215168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559295) (lf 7822338317239982850094) (lf 17248559295) (lf 17248559295)) (node (lf 8523603999) (lf 137999850012710) (lf 8523603999) (lf 8523603999)) (node (lf 70927023841345) (lf 8560172045895129923620) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3211577) (lf 8707836089169320017990) (lf 9463472261)) (node (lf 12684992653) (lf 6715389547731715719196) (lf 12684992653) (lf 12684992653)) (node (lf 1044953874296242312) (lf 9372026953419035902006) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282160193960349040712) (lf 1130538762775740532) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3154239495) (lf 3408241) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 9298239962830412316700) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 9371954912317672259668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718383) (lf 9076842994153359736840) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282224791) (lf 918821190502998046) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272265) (lf 1153006726288506894) (lf 15101272265) (lf 15101272265)) (node (lf 140204310192311) (lf 8707908115977032499214) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 1135012667535679552) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 139649654702126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1130534360702631992) (lf 942181) (lf 942181)) (node (lf 141304224555201) (lf 9445831934216913190948) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 1108013059601662032) (lf 4764852231)) (node (lf 16040452263) (lf 6715425576528734748700) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 8855401031261475225664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 8559955857719852957704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 106505) (lf 3441021) (lf 106505) (lf 106505)) (node (lf 135801968418967) (lf 9371729702649489375262) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 139653010145376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 828739302619283468) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14564139159) (lf 864785690951942188) (lf 14564139159) (lf 14564139159)) (node (lf 12685058221) (lf 9298113870836938735660) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658419772) (lf 1153002877057892372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30239724199943) (lf 13691543628) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504451858498) (lf 9298023803242437673012) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 1098986069003108379) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 8560181064089500958776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989884648439812) (lf 3408215) (lf 9076897090125446414440) (lf 1188989884648439812)) (node (lf 1974465) (lf 7379562406379015110684) (lf 1974465) (lf 1974465)) (node (lf 16040681615) (lf 8265096218100487585864) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823949) (lf 828737103596027912) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801122309) (lf 783715955829489692) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115288719541) (lf 8265060166213724373022) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 1130512367248523272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056519836713138) (lf 1152998479011381260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 864790088998453300) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 7379517380278345973806) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 1130504672546062372) (lf 15101305045) (lf 15101305045)) (node (lf 69826975227967) (lf 1044917583902015510) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1908903) (lf 1135024762163740739) (lf 1908903) (lf 1908903)) (node (lf 40136939708425) (lf 123157382692916) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 138003205521488) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 9445840952411284226104) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 9002902928456405270596) (lf 155655)) (node (lf 15637880997) (lf 15033172035) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964745) (lf 138550545711156) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 138004682096720) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004101) (lf 3342681) (lf 13490004101) (lf 13490004101)) (node (lf 12148170899) (lf 105563585773596) (lf 12148170899) (lf 12148170899)) (node (lf 15973531790) (lf 9298167929425630068808) (lf 15973531790) (lf 15973531790)) (node (lf 139104127590573) (lf 882780299124572168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408787) (lf 900805692213452828) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 8855392005370522796062) (lf 1515703) (lf 1515703)) (node (lf 119311441649815) (lf 1130533257969762312) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781667380) (lf 9076861010750892507148) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 121506572181645) (lf 12080930868) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 7822284274044454305838) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 137999715794980) (lf 16980353237) (lf 16980353237)) (node (lf 141304358953199) (lf 8560262110191096102934) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 9076861041537218084932) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1144052852273938499) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 112162400469046) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 1130538761970434152) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3178857) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 8855392004271011168284) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182190) (lf 1062924286098538504) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47830836371475) (lf 1144000075715338268) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 1549291054346977352) (lf 1107962482066153484) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023543) (lf 747675608838094862) (lf 2023543) (lf 2023543))) (node (node (lf 4362330141) (lf 963875879145463872) (lf 4362330141) (lf 4362330141)) (node (lf 581699) (lf 9298113871936450363438) (lf 581699) (lf 581699)) (node (lf 8657838169) (lf 1130534359494672422) (lf 8657838169) (lf 8657838169)) (node (lf 70926889525313) (lf 972867685371740196) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 9076843028238220197958) (lf 13221601413)) (node (lf 1433647) (lf 8855211860285916020764) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 9298059838636526469184) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 630578719991365640) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 3342709) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258007) (lf 7527046288075924013086) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 9372081013107238862932) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084202601) (lf 9445795890026731372552) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 100615985488019) (lf 1008893184392585246) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 8265042159511796252716) (lf 8389140541) (lf 8389140541)) (node (lf 778323) (lf 1130504671472320532) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 9076897040647423164430) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1466531) (lf 13423108168) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 8264961099116549947444) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482770506746634698944) (lf 1044926379995037734) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134560903) (lf 3408201) (lf 1108016358136594512) (lf 10134560903)) (node (lf 131403384938639) (lf 8264952078723155656732) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 9298167925027583557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930661) (lf 7305586267904576503816) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 139654889193596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952557) (lf 8560172032700990390284) (lf 17248952557) (lf 17248952557))) (node (node (lf 101165137297544) (lf 1008900880973979692) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091037) (lf 9298167914032467279916) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 1130511268676403222) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 738672807629848598) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10847144912192639614982) (lf 1144026463994478659) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 9371846808334429126708) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 108862053679174) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1071957873766563896) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1062957271447371844) (lf 1138821)) (node (lf 15637880969) (lf 1135030264486920288) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 138005219033168) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3473755) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 7822320292945868685340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 138551887888456) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 9002893888271801679880) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147990677) (lf 963856087936163868) (lf 12147990677) (lf 12147990677)) (node (lf 1581241) (lf 9371909846634584522782) (lf 1581241) (lf 1581241)) (node (lf 135804116066455) (lf 1153006725885853704) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 6051198666989325418510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282651873420) (lf 900819991971561526) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 9371810776238875213870) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 1130534359360454692) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106302) (lf 7231871364596804927524) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 1044943972181082182) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 7822131141761518780444) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 117659958689846) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1130534364192292972) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3342697) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 8855401011470265925660) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 138552156323916) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114734831) (lf 1152996279988125704) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256777031044682629126) (lf 810737553727979550) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564827) (lf 8855247897879028072492) (lf 1564827) (lf 1564827)) (node (lf 14564384981) (lf 1130512367651176462) (lf 14564384981) (lf 14564384981)) (node (lf 13798732086116386390102) (lf 891790796914212878) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6510092319) (lf 1008913531800387648) (lf 6510092319) (lf 6510092319)) (node (lf 1630403) (lf 9371909855430677545006) (lf 1630403) (lf 1630403)) (node (lf 140752589652184) (lf 1130511270958104632) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304359002337) (lf 1098968476817162276) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 1044953867785797712) (lf 7231862348606289805445)) (node (lf 11142328850567594852390) (lf 7527055294175667142684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 112163071557696) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461640) (lf 9076428662987640897544) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 3342711) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730988573316399126) (lf 9297933719155262193694) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237781) (lf 9372026971011221946454) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577380161132323242088) (lf 9445840926023005159432) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 118209782145159) (lf 1080971123556745246) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 679963) (lf 81369229385748) (lf 679963) (lf 679963)) (node (lf 1040507) (lf 891794095449096212) (lf 1040507) (lf 1040507))) (node (node (lf 12148121765) (lf 954875284275494988) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 9371765743541136310324) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 138001863278660) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1153012772662542374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 8707908156658962727000) (lf 11208351879)) (node (lf 16174669997) (lf 7379517370382741323804) (lf 16174669997) (lf 16174669997)) (node (lf 1062970472097464516) (lf 9372026958916594040896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 8707601867903835865096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8265006123018195828766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 1130481580922486792) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896947) (lf 8707754992490189996044) (lf 7986896947) (lf 7986896947))) (node (node (lf 118759605059720) (lf 1135014320024813612) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592303) (lf 139649520484396) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 1130531059885998102) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131228) (lf 7305793441184017317910) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503515783) (lf 14228414548) (lf 15503515783) (lf 15503515783)) (node (lf 14430036103) (lf 112162266251316) (lf 14430036103) (lf 14430036103)) (node (lf 7047258149) (lf 1130531063107223622) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 9002983986652628320312) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1153029265336959044) (lf 1138823)) (node (lf 3154468875) (lf 16107044931) (lf 3154468875) (lf 3154468875)) (node (lf 57730333810761) (lf 7822320307239519846454) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 1130533263338471512) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 7822338307344378200092) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 8265096220299510841420) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 7969885227341442498568) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 1080949679992627228) (lf 14295670933) (lf 14295670933)) (node (lf 1007677) (lf 131951999451166) (lf 1007677) (lf 1007677)) (node (lf 1108004270018969750) (lf 1130494775330652172) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104664330421) (lf 7231862345302922264590) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6375596055) (lf 12214362166) (lf 6375596055) (lf 6375596055)) (node (lf 4362592313) (lf 109962840309806) (lf 4362592313) (lf 4362592313)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079)) (node (lf 2105473) (lf 828752496758816804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 1107994367903793222) (lf 2483200005)) (node (lf 130303739125901) (lf 9297870667660967264284) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 9298167919530025418806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 1130537662861443182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828892453707908) (lf 3285391) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002839869819446395028) (lf 123155772080156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 8855446078252865290324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 9445705818034183798792) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 864777994370547742) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 8264961094718503436332) (lf 2056371) (lf 2056371)) (node (lf 123709622493385) (lf 1071941932995690510) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421687) (lf 1098956382189256718) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 794689) (lf 12886237248) (lf 794689) (lf 794689)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 17181712600) (lf 1130522266074546232) (lf 17181712600) (lf 17181712600)) (node (lf 141304358772929) (lf 9076843009546522525732) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 1153040260453302352) (lf 2617319431)) (node (lf 11745452175) (lf 95667980976156) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947140) (lf 116561118134336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 9445372551661757775880) (lf 15906726091) (lf 15906726091))) (node (node (lf 122889) (lf 3375485) (lf 122889) (lf 122889)) (node (lf 135802102669463) (lf 7895990176750040891422) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 9298240000213807661152) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 738667310071709708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14563860629) (lf 1144003926154002462) (lf 14563860629) (lf 14563860629)) (node (lf 12953559213) (lf 8265096202707324796972) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 1130533258775068692) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1062930883168305172) (lf 2056427) (lf 2056427))) (node (node (lf 125906229502117) (lf 1008918479804039244) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 8265006135112823734324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1062957274601717828) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 8707746009480191049784) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 8781713156148537688168) (lf 13356032135)) (node (lf 1581229) (lf 100066027552796) (lf 1581229) (lf 1581229)) (node (lf 1062970472097415308) (lf 8855355999663247949896) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 8707610875103090622472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 878288799225069596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171527639580724) (lf 9371810767442782191646) (lf 171527639580724) (lf 171527639580724)) (node (lf 103367511432038939215151126) (lf 1130494775062216712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1071933684510752780) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 878307492130979886) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 8264952088618760306734) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1130538756467507222) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 891795194960723990) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532105) (lf 1008923970718318659) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 8265105214304626065460) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 1130538759688732742) (lf 7852564517) (lf 7852564517)) (node (lf 3326231) (lf 9445795916415010439224) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 9445705851019532632132) (lf 1204363)) (node (lf 11745452171) (lf 16912449603) (lf 11745452171) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 9298059833138968330294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 1153059507812696152) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167751181) (lf 3514795) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 112160655638556) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 9371900864724097204300) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 9076689871766028861448) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 9372080983420424912926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106603593) (lf 1130531059214909452) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513849524) (lf 8560027918612425900046) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87421510402190) (lf 918839882200670272) (lf 87421510402190) (lf 87421510402190)) (node (lf 17248559293) (lf 8265060175009817395246) (lf 17248559293) (lf 17248559293)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297)) (node (lf 70927023743073) (lf 9076680879959936892964) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 9002983994349209714758) (lf 10000343173)) (node (lf 15906349229) (lf 7527046286976412385308) (lf 15906349229) (lf 15906349229)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 1153059509691744372) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154370575) (lf 3457393) (lf 3154370575) (lf 3154370575)) (node (lf 31339772698647) (lf 9372026939125384740892) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 131955623329876) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 9445777875628221857800) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429708439) (lf 918841536971112478) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 8855301941074556616748) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638600) (lf 1153059502846640142) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280365782) (lf 9003074035555431710734) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 352291) (lf 1144019869408149568) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9372080992216517935150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 1130537659237564472) (lf 827459) (lf 827459)) (node (lf 141303419248833) (lf 828753596270444582) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 1153049056546455632) (lf 2617434119)) (node (lf 12819226767) (lf 7084360458003596869660) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939107644646129676) (lf 117660629778496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 8707529810309797806088) (lf 1941613) (lf 1941613))) (node (node (lf 5435924489) (lf 3473789) (lf 5435924489) (lf 5435924489)) (node (lf 105015642742935) (lf 6715425577628246376478) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 9372081019704308629600) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 8707691942095406694412) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416360585) (lf 918828892922937388) (lf 12416360585) (lf 12416360585)) (node (lf 12685058205) (lf 9371900847131911159852) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1153059503249293332) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658288700) (lf 8707908119275567382548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 56628540203047) (lf 13690830915) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 9371810779537410097204) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 1107993268392067099) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 9076689898154307928120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122439) (lf 3424599) (lf 9076870070726705397868) (lf 1122439)) (node (lf 131954281660588) (lf 7527136358968959959068) (lf 131954281660588) (lf 131954281660588)) (node (lf 16040648847) (lf 116561655005256) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091597) (lf 8560117987306438590472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182981059645083369476) (lf 810733699330375708) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 8855355976573503766558) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 137997836746760) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 8560262104693537964044) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 918833285130903604) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 7822239238048180518958) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 1130511269615927332) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186634747966) (lf 1062931982679932950) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15637733513) (lf 1144031961552699459) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 9298167918430513791028) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 127553751547984) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 891820483728162884) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p32146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a903d1db00b24816456920380fa480644987e485db18c403583f285d70bac19582eca3ff00f48d95159837645628fec71b05121a528fdc1bd23e147e60de82c103ce45f432051f78bc217548fac50707e547ce8bf807ca3e3186402f81e6a3df06f407482bf03ce04c48f6c819057722dc3fa42b785760c8c15b51eb87ca14428f4c57d0b61479e088858909c14796357878ca1f70e4487d47258882120a38fc705155114de2be85370b611a5639285cd0e3d1a4634a85cb0d21478e3dc85b4a3c31d342bb809f0eea19bc11891df91be20964608824a3bb121c2408095019d476e30b863ea3b3229c46991d790b61e2a8eac21304a5474e30681d8898f131c2b248d984261a7412988d911b620aa8e8c6550d7d473e04680aea39b1bc438e51cb8de2182438e41a3864e0c840d151c98186009a8e3c2d305a20cf28e2c09f1de9470e1c5838f03e547061d6860d03b2042408e8027014a0f628dfc38905c946f62e485cb0d7d46ee302846d0d2942b6129874f215946be42588ae904346bc41051b98c32018c31f87cf8f9e229a8dbc6170c323f0a0e5c1bb006608ac0e551b5811a033a8d9c08d016546c63a987510f891d1e37887208e871d0c2ea8746a35f236c47450cd82f243342b251ad8c6607ca8d5c57f0b6146a62d891a78aaa12028d2c3ad0afa15fc1ec51a38b0616c28d0c8f110930c7c4298848a33f23ac41cc8d11071467631587870e8143f61c790fca3371d0439f82e30a25063e0bb818ea3330e0c35f5197836e46560d98a86a3270234058519182fa05dc05846fd89421bf2461c8d51185463e3c387c8a31b0b040f347cf8f9e462e42d83e0a313006c2f2478b8c420f861d383e084c309843c586bea30f038c77d5185874e018c1f148c5901a22dc4625183850a0cf28c0c1c30c5e17928bfd0b10fbd140e0798503095545f685888a6a2f7216c46987dea2f3106c2008cfca2ef36fc14c8d5aa2eb12dc8b9c8dd10ef234443b4b07954e0694583509f8e9a427a8b8c6bd019e120a8b7c3ad086245b602083d6a2d717943aa86f70ac945a602583d6a2cf2ad40d28b10a2cb0dbc1cd5163874a0eea76ac03300763b528b0c8d310b5457e0dd81ca8ebb1d343ae515d8e9a0d343ae46f38eaa1bca8adc3a50bda10341dd46f38de615928acc2990bde00dc0e651578bda104431f515585ee454e40988d31075454610d8093019d02de1c98792816b02d400780b6a16f0e2c85b514f8b0a0f0423847138ea61cf43c8470d8e261c342f2477586a219bc3b0454382f20682230c753070e1edc3c8862b06b616043ba86552285116e22d854308c145362b485230b55452e2bb8669213d45263a987b7228f0e1c3c94cd999b231a4631879918cd33668a38cd90f3a335a8a3c7a10f4e337a8a2c58b0ee9450e3a887730eea1bc430185e4a283012c1e9513fa12e225289ec3910f2944ee2ff83d0a27317bc0e551378a0a0fca89ac4c509ae1592899c2e310211b1e30986c70c8144c639985bd0c7d44be37882d70e8944b6146833ca257161423a5129850a0b9a893c80b1079446614e8fae800f001c000911905ed443e0bb910ea127424c54f809f14911e563a98794a24b22dc41f51238ef63102890c49f0ac9446607f91191079447e302846907a14476302846907b1446e2c28564a23323543f748b391a622ca88bc80b11514456306804d07a9215e44988569017235440548118de21d123eac7d51021025e0be8096a227027404f8a46a22322dc442510f8aca0ca40c8510d8afe442e2208470a2130d6c54a51078ea607cc31786330f2944160e181f28ffb160c3fe411b86c60632085c11b0216009a881c107022a009a0c6c589031944062c284dea1ff1af424250fd82f203340d150ed82ee43b287dc7530d7a1e4a87cc1c30c6a07ca87bc5890222139a875c17721d51fc645b87f0a1eb16042c18aa0a1e71bc438d50f18ea21dd2877c8d510a921ee473887a9103236c410487f913e22023ebc7d710fd43960bb90e4a1db1634875c359031d43a642b8893101d42562c69094a1cb163c872478f8ea61e3a873c85511aa22a2872c367031d438e32a868ca1c322fc36850df906a234446e50dd8c4a193a86dc5fd0e3a175432750d98b921d023edc7db11c123963158740917f239447388ba8fb31f6445f50c5869e431286bd09711ad09a61998268a1ab02a40c750d3838a071c19e50d18ea20d943448776a17b0db485e50cfa1860e6a866c0f30341432e427883391b620ca864c3b10766159284ec49d09ed1b5684e86d4a18f19ac11850c58af619ac3b050c3a136213a860c35f217f043c84650bd85060b3285dc30702dd42e608b8170a16f05e409e81a0a16b18241eb50b3901242c6469881290a323c41cd87dd8fba2142450c7cf1142171a856d0ad0f0542be0a0816ea15b23b4417c8c1105d42ae1c883830f8542a612988bb1053239c41450a781d6009a852c1790345428e24f84e0a143074c108509f8da21d8484ec8bd2137236c46c480191ce200284cc8ef100b227c402509791ce239284ac177015a1ff61b1818e8fb71f6c3fe5093813602745a950918bb6172c1b3858f211a06343bb810f0e4106360bb81110319423e2ed85d302f2068409f813d0e8942360bb818ca11702240b85089888611ba19cc65d06721592843c4470901) (ReplayFast.packedGroup 6 0x1b7c37486e51f5a3ecc7d5861b0ca2079c40e884b11721a94350824b0ef63c6c7d8847b226e143c2858fa71ece159420991ef1f363d2c26b9168a2ff05947d35119a23239b41068fa8a23344640288fa107be0fd47d4840707fa3e9c7cd83bb22fe3ebc7a592930c5218947c98fb1250e232c7cb5287853a4872914c4410ac9487616091552319446688c88cb84163ea245ac8cb116944667d083df1f5244647d38407250d44667d492871f420f7c7d483fd1f3645fc88c9228a2ff17fc8bf51199f4246dc7c98fa907be0ff47cd85ff1f2e487403183f51e964a4c2ec86251f62463440a88d50fde49b41d68047011a0f5c01384ad09a2039c88c80fea5273e847d483df07fa3e6c2ff83f50c9e1b7c93683ad008e0f542328480a523463437688c7903a1c2442588c6a51f1ecc2da51b783fa3ea28bfc4d3236d210e4738843063d1f8e3fa88b70fc50f7e1ef917f00d639b4946c071245149463139250a51712cc292517f9f5245fc1ef524b8de21cfa8bfc20b00fe45fa916c4ed24951b5e2fd86550dae1a3a8bfd22d1cda3e848bf8f66a4970e9c925517f82de3e5c028921d25163e4c03e917f25114a2e0379228a49718849259289857e48ea1efcfa907be4a1e1068e6ca4bf06b4293461d80c6187491d44e7a31a1bb4399925f1039138e271855309cd49fe031927e8c3b187440e5271875a0f5a925d23d07c547ce2c4818a8b8b156c28845c1a36a3c6a1efcfa904163e5c2e283df249649c40fe807d1f261f94449881b250a46347b38fb12496189c1d785c10b72143c1f984251f3617d47d786f10e8a0af41718f9300ae47ca942c5c10b724a0e15f81e6a50311b41ec5249875a011c92443df87be3e8293fc23d247a463293ec059231549d62208484a31b06f48c6524ba4ea4832169c2c1057e492c7d842d185a20b4c119527b8df21d0293cc6f9067949de2748742834306848da45c58b8a49c602b81fd1f2517162e2926d81ba3b5a2e2d2711f4249d42e28fb103fa3e4c30f81bd00fa1f94449881b03ce0b0493651f3a3e6079a214c627075e10a293ac3af1b0e36140148031005a3e6c7a585ff084a0f541eb846b08ca131a214c42923e949ce2eb85d9004d49c602c85c51f6207f47c9926f1ece097c02c81fd23163e4a937c3a70596482491d923da47a2182924c46d07a917160fe8f9307be3e8492485c524db082c7cb5249875e18946c38d85005200c49068f9b0bfe10941f983d50a161d1e23584650ac9171689b8fa700ae01f43f087e511aa224c42a881b1082492402b81bd0c4a079c17b85c50c360a447d687470dbe3e6c928c5ff24a149ae2858564a4d301f40168f4aa317462c03e43df83fa3e4c02b820b1f2e462c9348fa700fa000c1ef825f1ecd0f7e02b82bf09da04c43fa88b707bd49a60fe8f9300ae462c90e807ca26f0ebc3128429226d095e12b82350126088a933c5810b6149960a2816ea4c7118c2b242e180b208f216dc2db05c20cf2930c1811525497e42588cea4bb235445185c6a4b7234c4645259811e061419e525789b60aac39052558b4e3eca929c1bd00ae463630f918ca4a31094327524f874a00c41de51b7875a46da926c6f10eca1c6a924c2bd057e4924925c50f1ecd492631383af07e61d1421286f11f363ebc923c031243d1d1e01883bd243e12b47d785fd0e8d49160de861f0596079a921c1951e3546de02591b6a47706f431081e6a43b00a4018802d1e963e6c26983ad0bfe46de21783d6a3171f9c30ec84b10c61e2a11ec3a70c3a13ac1f14069847a462c8db8e6d00d63e842028fa702ca3e5c90b8faf00d23e4c0338f670cc605847a551d785220bda8dbc0d708123c6c0388fa0a31701448c58e6d00d601a47d08f93236e475c46988a70c7d462e7d5805101ae3c6c037807100da3e4c8db8fa11ece462c46988a70c7a1b0436186cb1f5a3ecc90e923aa4830e4c2a15211a4222072331c2bf053a45548fd43bb801a007430484d107ad08f67d580511f36198c7368031082a035c78d806f00e201b47c991b71f423d9c90283ba846708f4119833c8cc73e6c028806b00ce01a403291b71ece3e4c78d8663000600e47a5819523da057c7cb521da43a20728f6c1bd057e04b48f681e68cc73e6c0358fa100d23e4c0338f67236e3eac0288662a47f1d0c3a2862b229148f6449881aa3b305940af8fa71e9613b4074920a8cc70fec8ec83bb837a0fec1d2863d0d821b0c3658fad1f6648ec40a881d11aa212c451885510c60eec1f192090cc613a47d885c70c561e1c375873ea47706f40f3921303ca0af47d88247247318ac3c3919d246f176c35f5235848202cc225846d1f3600c41dd5231801a005c2f49230a46748bc31f92319f5617b41208f9b08da02ca917c5e90c7d48b6736922b80da48a606b8f1aa44f18fc912d161114d097e0168f4b01d600c47cd83ad241a00a46c38d8501ae3c6c0468027038e0714912833d0336097c8da5225847a06148e75223837a18642e352218d1a176c38d521f874a17d425783bca43b212c43183e087bf0e9c42f83dea2db0ebc213916ca4371bc430485e4a43312c41de52178c1213448b750b5875a42d290ac0550262000c03e5213859647ea908c84b115e18ea907c3f5084618fc2f68f9aa41b00bc0158ed6a4170e9c1f1812f0576217a904c61d09e2)) (q (ReplayFast.packedGroup 6 0x228e2758c82908308fc73681f91f26015c1ef8e6d11963e9c7a588411f62185416c8f9b22321f9c42588af0c7e179c9178fab0c821b042f58faf0d8e3b5c06e8e6c8d8f0f7c120846d23761a3c3b286551f661b1c7d6484185be08fc42081551e95210611f82df05ae39b41ef88411f4218c440881f91f5e3e4c2f5861900ae18fc45891189083016494b911885bf232c7d38e6d07be3d9c02a88411f260b7c7d884ef05964a3216fcf67172639b44658fa7047e01544208f9305be01f49068029000a44647a583df0c320b647cd8631231e22a446a885525320f7c7b38b930c6208fc4208f930c3239b44658fa700aa0b647cd82df22323d2c03e8029241a463c45388d3102647ec15e88111f5e17ac0de81e5048e22a446a8855114600143188e6d07be361406b8f1b08fe06848da808d1f5a0e4c91a87491f561bac3289222a31f0eb41ef92330042463a5c9c8cb1f4e0f7c31c8fa1087613b464142df87be18643f387e51096224c457881b0c7e484c2f58fb105be3eba420c1f9047d0b7e1ef82df1f2618643f387e51096224c431881b23f60af440886311f4211ae1d391b685bf18cc16a8810847f0f7c31c823f04210b66018920522ad08fe5c991d700ea0ebc4658e6d07be18e40e1863507e610f490d80531e3608fc7a580eb0096009c046926c847f475c5c9863500ea070c736921b00a63c6c12d81f305b20b7c15e83af08fe3eb423d83df10823ec430a863911960fcc21e8f971b0e3614003823f115622dc41f82f7053a03747d78ed70c1247bc023846b07b108fe1ef8d871b0a18fc91786410d8e17ac7d586c11f663ebc12b876523de0cf4234823f0d21001e6c38d85095a001c14e91351f5d486e8eb8e6d04be0f7c4208fb10c2a18e44658b9323ae01d41d7863507e610f473687e7109622bc467863f245e19042de85eb1f561b047d787311f5a1b1c7d98765237649b2398c1c304ba19540f986bf057a1de439851ef8de6159407984aaa37709048dd484187be18e44658b9323ae01d41d7863507e610f40e18e6d1f2e4a6c94f825b1f5a3c6c3098053108247ba8ebc8cb1f4e39b47cb83df0c723d9c9058fb123ae0842905c4ef24ad475e5c980770c6a39b47b3805523ae01f490681c31cda361406b8f1b04b646d48e181a0a3af0f7c31c88cb172601dc1d7863507e610f40e18f970fce212c45788410b72184c3218fad0d8209748d6920b09b121063f2889310821f9c42588af07be18fc91785e70bd63eac7d786f1243619547d686c71f661d943a291d70e39482e1ef87370f0e1ad47d991810d9618147d544d9a46e1cfa263c4d9098d463e02583df0c7e48bc2f385eb1f563ebc37884db24360f6433b871a972739b47cb8fa100b22e4c7b3929704bf01f4915825e972739b47d0805911960f7c31c843b1f4e48b42768f9324162e4c12d929c919739b41ef9281119613a428285071f623d9c92b8f97231e4a861659268a4af0b0c8c7d2572263185489848cb9cda232c8c7805724d307e47c95231837a092c0f2518fa31e3d9c0ae88ca877b0e941de518f919639b4934928107be1f9c3f2884b112622bc40d918f1f26186490991fb1f620af431888111f5e483e2f5863ea31f07e4465c8cb1cda015c7c980551ece014494080531e36096c87c80dd1dae04f48da48cb87be3e5c9408639119618d410848cb91964a041d78e6d07be01f4018802d241a3e6c7a5842309a645041f9846d246201a2465d281075e39b41ef87e7231e212c028805700aa014c4578f931ece3c6c31a825b07e64a6c465518fa5020ebc1ef87e70fca212c44988af1036463c03a92a11f6218548c6920f1f2618d41f952a187be18c4350920f0c2618647d6929f1f254a560de81e6a31f1f94449881b0fce212c4579281075e0f7c7b392831f2601dc31a918f07e6232e4658fb0a50706f430c9282a31f4a0431887e5112621043f3884b115e0ebc1ef807707e6483c2dc86130c863eb412e90f9057a0be436083950a7a0e648c78fb284af196412b520b848e0f7c30b83a71cda01641f1885b11a61f7c42e88d510aa01f40148003241a482c2e0d299032602fc2e0526982c649a2940cfa11cda4a544308893115a4a0493652959cda016494a528187be45a48ed8faf0bda3e6c268804725014a7e12e929aa53b0974243529b80e6070c17191aca53339b41ef8017246248d40345281875a0f7c30b91db245e179c9408faaa3af0af48eb52978fce212c431929587be4a4e30b83e0a51b18640de81e7103a212c898c8af119e44c292bc84b0fce1fdc90a46e580aa44643f186e4a4a3031401351ef84be01f28dbc4ed07c546be03a83f2a2d317ac8ed51538de2182492b5119805a01f27d4c75b19c1232e30a920e916346bc3f3477b8d7a44f2372c0e902610f7e46583de885301d421444c389861592350c3af00ea143c1f9467180be47ba2f8d15305f1139e46688b7103246321efcfa9041a39b488c928d236e3e4c7cb8e6d00ae06f47d491190c4e0ebc1ef83f507e613a416986a11f5e139c7d891370a1e3e9c7b384131f3617fc92886c10dbe1ba43728fad1f663eac30d86510eb617c40f391ef102a3d2c46a804b11620f54225867089cf015c30f84e68d4344641ef83f51f52189c1d783f31f2e46dc7c982d309d239b402b81bd1b0e36142fe864f0d82) (ReplayFast.packedGroup 6 0x60453540078fe6000c09683af05da3ec41ef8619000e3c6c02d81591f2e0b7c2dd40078fe6000c0968067075e0fcc2e482ed1f620f7c30c847b05be05647cb82c10b7604b400181530fa23d2c7cd800722d90b7e6c2800307be361c2f585ed1f5e13147cd41e78c3206f416f81e68fe7022400147d187be1864096800302a617047a545258892159226bc5550909131602083af0c1245b41ea84d7098a48a2096c00303f604b217cc51b01f205aa096c12d02670824001412d9ece3e4c02f823f07be3e5c29282bf07ea47ec409881911a622dc41d87f5025a3e9c17c87d1035604ca3e8c3af0fe6000a096cf671f263e5c15f83df23f6206445b87f51026234c41d805f00060be40b08f4b01d206ac09645258fa23e9c7b3823f075e000c1ef8f970b7e3e4c0de8619057e47c440e884b110e22bc8ab863f1f36179c213916d095a14943f9c4e909de0bb47d847d18fa2059400147ef8c2a0b7c90947d187be000c11f842b1f6218543e88f970b760b62215c42b075e141417647e78aaa120a3f2c60524911f4600183df0bd617b47d792171f351cc6425881c847f08fc1ef8fa10c2e0e9c00187311f4e10140af81531f2e3d9c27683e310c2224c40d85bf25063e4a398c00302c208fa363c6e7048908fe1ef8fa10d8e101411f8617074e000c0ac8f6709da47641f1885b11a6220c92f472f888211d2372d17d0c791b1e001917f047d0f5e32a9086847f3e8411f83df1f2e3e9c2028f4b21160f5c7d79169053a12cc45588b7107e221417d81b70a510f5e00183df0c2e3d2c7d384050b823e6c02083ad0c120f5c37292491f561b1c91746e59e96361476b91f324c11b1e1ef84050d4b185c3e745c18072455c8738730847f3e5c7a583df1f42000c11f83fb1f36485c7d7815b1ece16fc3318f928b7f07ec001423f800608fc0ad8f668b77463416fd17d0c7d08fe7a58f971f42000c11f82d983f63e4a12fd2250c7908fe1ef80032506198c40e8faf1096485c4578f9b0bda476a098c55b0a3101a62208480800739b41ef800307ea1054204841d1f363e847d383ad00d2014402b80551f263d9c31a91f480d339b41ef8003083a3e9c11f8163047e39b41ef8003083a3e9c0ae8e6d1e9600b411f83df000610747d384091f423d9c074806909d214147d892a102621fd445b881923f649a2034c3df1cda000c20e8fa708123e8420a8f9b07ea01a41ef8e6d000610247d0823f07ea10547cd841d1f4e097c7d892a10c2a0eb41f985c90c6a18b47c98fad037a484c40a881d1032235442588b70fa222bc45c87f5025a064c16c863b0b7616fc352800b048e092c04580cf1e350b661ef8e6d082a3e6c1fa86c31f564924936425f875a0f7c31883f300d301c41dd8f1b1f5e17ac03480d10c0a492476b423f9cda0f7c00184151f360eb420e8fa708123e841fa823f09a6012c1eb85c904be3d9c28391ae84bf39b41ef8003082a3e6c1d6841d1f4e08fc26983f500960f5c3048faf228210247d08f971b0e361412f84e90a0a13fc7d8861505861bb439988c9119e234c425883b0fee110417b81310aca0a44073858d0241097e73683df000610547cd83ad083a3e9c11f84d307ea012c1eb86050b92179c2048fa100d20fca11fc00307ea39b41ef84151f3610247d0841d1f4e3e5c1d68d871b0a3d2c0b3850700ea0fcc8fb85c90c6218d47d88f93243a4a1c1488faf09a20f4439184410b1647ba0f9c8db10e9000e73687ef1f26015c1ef87ef1f26186416f83af047e232c7d38e6d0dca3d2c0018f670a1a097c16c83de80071b947a58e6d11963e9c0f987ef1f260f7c30c82d91f36000c31f8641245e179c2f586c11f563ebc363920d00fa1f94449881b2426454c7d840038dca3d2c1ef8e6d11963e9c11f87ef1f26186416c8f9b009606f427488a9114e22b446a88d3112621543f988130fca079403e8247000a000c90685c1025d1b9673688cb1f4e08fc0f982df0fde3e4c1ef861909d244643f3884b110e22bc46785270c7e19042cf85bd0d821b947b3850f1f621cbc3bc879f1f660e843e446e59cda232c7d3823f0fde3e4c1ef91190fce212c274888725163ebc3f288931036149c9098fb10dca49523f7c1f903e51b9637883df005a446437280e90fc21f9c15e88d51096467442a87ef115e3eb430987311f3621047d588b18bd21b0c31e48418c1249343b284ad23960a4407f4731874a17b490c41f3847e39b416f873100a2015c02a80531f263d9c78d81c30c6a096c0f9814d01ba46d476b473185be0ebc4658fa71cda0f7c11f8731108214342878fb10c2a0b6412fcf9b116222b444987e504bd22c602583df1b0e361431f922f0bce17ac7d58faf09b60f6488e92629083232c0b747319f2e0b7c4658fa71cda0f7c11f84e91e9644643f387e51096224c44388af119e206c94585271f5e167c420850f00ea3ec430a918d226218fc91786411f260af42de8fab0d82070c31a81f30e5e1cc4138913d0f3e3ecc3b287c6908308fc27488cb1f4e39b47cb83df1e9644643ef88d30fe61f94449881b05be3d9c90592830dca03a47d88f93057a04bc0e18077235a096c92142df91963e9c73683df047e13a431c8fa108760e9c30b805907c60b64430885b1f36224c46988ad0fbe18fc917807d0bce3eac924920c847f08fc16f81551081))) (q (q (ReplayFast.packedGroup 6 0x420c0a9829b05ee0afc7c550d1821e0d7c863c58d211941fe01d85ef0c7a22a4877880b22c6457c225822523fd1e2e364907f03f63f4c23f904b08021e2c43088ad0c3243161018fbb0bde18fa7b3c61903c911de02b911888e711cc2aa847684cf099c3179104828f009c0a380ce899f3d9c01a44a989521be407b44c3899e130a235c06108d542f63199132a1230cf411bc2371f6f19647d14fb3904a0c7a7d8c2850561088611085e49f5f156c2424fad89b60f627d5c5d30d153e9e32d8fa3811e088a7d0c38521493e7e2c68f1c9f3b113c8ad4f998afe16ba792c38d06793c8e2c085c09e43017c94147ef8bda1fba1f0cf1f0b71097e1f086c904bd0176044805c9e3f229c78cd1610f153c5630b83e10bda489a789c5ed0c7d3c462f486cd0c79361e2bf846e806b00d46c347318bea0ef2321c4d324e1019e2ff83d480bb190c7cc806700ba1cc40fd8f111e263c640b28f15057e187278ec359211932061c2819c8c87019c7cc8f1900ba3c4478e84ed0e623202176c38b0339019e398805d000601ac176885f15ca3c6c321816501b63c4478a8f251e3e3c4c790805f00cd3c3e24284411dab02440584ed1850e03da321c05d0e623e643218f1c8e63000c76a8ed10006036c3984ed78dba193a768c06b10be036c7684ed580ba000c7cc8f111daa083476b4ed580d6217c5728ed51e3e3c4c0b08165242e3c3c78a86631e453e6e312924a9f33036c0014f978b1a062a7cac5851f27137c2ad84709903000c2d287e71901190e78882ed1e4a13bc641464187aa0f4c30484e08b73190c2dc86409f23136c85a4f8f80d6217a78bc445012d36066c08d830ac91cc678c83f71e2d0176001805d007a1cc27b3d0e71e9717b431e4f1b8c5a0fca76bcf1f08023c62768cf1f081a3c5a02ec05d000605647684ed59e3a105c78f4ed181b63c52736d23d107d361e228915a8a5314a43c54b938ab6120a431c58303151cc606d80e11da114a6431873103c90b4e26b85b0847f0e4c85240678d92234a02ec2d302a6056c0338003041a07ec76a80031b0e2e4c02e852901b63c4c7878f1f047e3c5a6c3c3af07e6176431680271b0b11242424b939b0e000a572c63507e5217e31383f285a704dc09a815302b6000c10681fb10be0b4c06d8f0e85a7019c0018ed500060b4c06d8f131e3e3c5c310812c85a7000c2d282d31cda3e742058ae485a7000c2d2841705a62b941f984c50c2204b47cf82c11f1d217e0fd820d02b6000c6c2805d1daa14a61ff85a51726185c1f0885f22c24444453852923b612b42f392709dab036c78e4e6d9f2a3e8c16084c51f6d36160018d851b0f036c78c47e78fce16c26c2c06707e61724316927507a92e4e06d8f1e95cb306c57285b1034a160c53748e7a19247ba46dc6332335235630c91ec91a718648fc48d18812481a467c1c1238123363a6914a8b7718642dd44d98c561362465c057243923261a891e09183070c88343398eae0ce245cc757212122de1a890c6915f10148b448a580ae4a1a44fc05f25092276031926e91270e9c904489180c64a22130c6e104c1223e0dd91388eeb1d343ba446188c24522446c58d21a91d8e3a68762839306ec0e441cd837607320c1c17303050efe1d283be91170bcc85e419982ea06620f0c1bd03c10f8e1d383e283cb06f40f241e3837a078a3bfc74f0efd1e163a787848f031d3c3c048538e9a43123afc74d0ebd1d863a687608f071d3c3c147ff90a61ffa423c89f108d222644f889c90e3227c43847d391261f4a430c89310c121be460886e8fdb23043f6483591a220d2422c8db10891f3646d87cc90d7236c435488391ce220a41bc8e7106d221e45b88cc8017234c00545c7914a171a2a8c88d0aa122164478550910722242a8484791221542422c88b0aa10c7e423831e8f9b211418f400b8f9a002a3e9c7d3001521d63b286032441216e2ed868c90ab05dc8f9484b8a5647a2420c07523ed20fe031923a85db0ebc17642e1880e0b8240ec1c323851bf60e091d28be71d5437e41cb8be6072a281c3b30a05204e3a991e48f17018c3c547fd806e3b523fbc75122891fd61d691408fe71d4c8a347d1875a447a3c9c3ad22391e461d6913a8f1b05dc3fe47778afe43d207bc17b01ed088e0e282228ee71d4c3c647718ea61e423b7c7530f2506260bb8188831705dc0c5419182ee06420ecc1c103b10f4e1d683d287b30eb41ec465d8eae1972389c7510ee51a863a887708b831d443b743f3875e0fca147c1c7051d12ae1d984aa833f05e40cf419d82f206722dfc7510eed0f561d683d487a30eb41e844c58c621a8212bc1c504ad0f7e1c68712816f1d4c05b43dd80ee43e216fc3ad22290b662c590d085a73e447cc823f8c3204b202ec05d00c63c4a099c333065a0b9a079c617074e489c1ee4007826a009a001c003000e3e8411f806305b1001e2df87f3000e03cc0998f9681e703cc7c9412d88221702079c2d3025a141c7d38d8500060f7c6c38153028a03cc2628f9b08221f42079cf4b05e23ebc15b829d1795001e001812d000e056c7d340078fe6000c0968067075e0fcc31685c907be3e4c00384111f3601041ea8441090a000c0968067075e0fcc2e4804107aa11048b685850bb236146c384c50aca131c7d780f31e96009c0468ed702b23e5c15b91f3053a) (ReplayFast.packedGroup 6 0x237c41292890eed305e9048af89063307c4188c16983f0d6c3de8e72982f069454a483186b24afc73942c795f20dfc1528b49058e06945378359031a160c8bd908d182e02640878bc3069220c460f87bd2212197c924838316fa084c34e92c3817e4b0694482531052207a924c7bd0746058c2db4831869219ac3cc85730ec2237c412928904e22df2163c2c70d3a1dde1388b96858f0a9457c8b49058e20c43bb87970f3206949248c8f06b616bc5cb8a93070642340b183a2a493160c924510986b643c23bbcb490b3a0dfc0d280db21c2197c335866d0eee4b041ac9108a5834ab454a8b99211a16c41c1816307464afe3de8c8e9063069484c859d06fe20c447488030f0a0664393812319064af62998a918a2a2a362a985b09063426c41885330b62159c2c1857f0b022a5454687990ee920c684c8c82858f2be42ce837f0e9e0a945a4817504264af495f909904a620ac418882f034a20144768a9103321e141ac8583211a0b1c08787cd06922f8295fc0bf15f14af61098533017e16741bf8253106220bc40288ed03324acc3c281230f2e1c9c2d992bb8aa6145284cc59d06fe1cb484c52b986aa0c2c1d1526da4da237295bc69d25654ad60a282e8a5670dfc2ce8782a56319b463d47ff870e1ec41d1434f821e0622050c34f01421c143ff88e3250d4abe3de871321e244ee301913b0d1d4ab63de90f0a46f175491b52ab8aee1d82954c6f709554a9e2c192a0a54b16043de85b4a13304ac3c2909903314a8e8fa8c88a5431edc2da529f8b0616d294ec57f251d46be2be91aea5330d6494bc0f903114a2e30586070b7d4a261098230a50f19bc2bb8762a50b0d9c87852838aee1dd2940c44108dd49be1b3818ca1bf1c1486f526d90ee12ea934c1f1237d498e1b98780a4c30d34382875e854b0a9457c51efa1c21b442a491ef117948b634e88cc8cf316041b287af071a43c43b8876f0cf248b28f9c36523e5497e3cb85b6a4af1a743c152558c0a49c2926d0cf0ebd49262c08a94a4870e6c8618760a33b467422b519fa33e1e0291ac583246948f63d785b2a47719a422b52358f1a423402180a30206009a86fc34d21be1d7a8f9c58123e548ce30483d4854b0a940d58c44a45b18ac8a151f7894603da8f9c7b923e50a9690691f724120d5c0bb917b0b060a9484651f7a3ee3242915c30f00fe05ba913c3570f62488e872858f048243c2910c10f0569486e0e782b2a3ef47dc906521987da1792906c1ad190947de8fb9208a41714cc2d85209834a2a4a903c5390b61481634e90e0a3f312ac0c351f78b060d5c8bd909504f609b412091f921e23224647879923ed47e664487bd0f2e323c8fbc59d06fe2e5c05f869d0f0623b44178253062631e4168c49311990a961ab8753070e1edc119877107461be407682a505a20a3a8fac58323d947ce34090f0a3e3238444485aaa1c343843c151ef90d611728f6c7bf0b69474e3a7872d0506474a8f2c6f30e4147863968ccca1bf437c151411d823a42328ecc66f1579475e43b84b6a3a746843c244c1898215928e1c5831e3947063968780a3770a0c4215063a0c6115a050c3490ae202848dbc0fb030546be29585b2a35b21bc3fd487f90fe23ba8cec87111c1466e2ed868aa31f135434a517f86fe06643c081230e4e0ba28bdc58321d53da62c1818e9ce70e0418283a29cc73da4739806300c2398a739cf691ce6017c7334f6980aa015c02c8f689f1f015c203862100fa45ec1f1442d885a3e3a7c5cfd305363e2a8bec03b1fa643a490f4187808604840bb81870ac9429e03690a6a2d318840f2515381da0a3a133c06f04cd452e30c80571ece4a548a3c28306ea0c7e129882f063d1cc625a8730a28b186431f51418c32455a89dc5db0e4144e615f82f4a267210c40f8230820312d414e8100a18b183486246f58dea0a3a898d12505ed449e43e84f2a23f011c1e946438846190a88ec60d009a0f6288ac2230679196e32d8222a20f00c403e50f98d8216e287ac5db0b961c8286ac50708462b92862c04d24e1420e8739162a0ff13fc2b240ff81fe073283dc24b1ecd233e46780aea0eb134c3fa425f8c26097a7c8c04b1f21418e4378884a09711ec2b24fd385363f4a813c5fd0c9d3fd62fc91629fa717dc0e64443888619727ddc28505d13e2e89382f681ff435407f4ec581d6150a01ad063006a038c7624f63a2c6439c31e4f4180720a640e64f1f80be0afc94a4f1990ee154242cc03b07f621640e64f07827203da42cc80b1152476a258c03b0bf212c414c88590faa0732258c4b107793b5e78c88088a1b14342b2478b8c463b5a01ad063006a036c7a04035841a41ec3c59027006a103483140358f1600d4813478b841a41ec83f81fb1fa61e2c1fa842720963c7c862478b8082080c7dd820d20f61e2c78380330bde08247fa81fb1fa641d47b18f9102a6420c7c5829b00be07348599282a0eb08247fa820d20f607ec7e990f520ea080c7dd907f22b2202c45490c5082e418a86ac7f1101941fe30c81fb1fa500d610681fb20f63f4c3c586191e0e431445490ef006a418a3c5c03d20c61e2c0fd820904063f4c7dd861921aa409c206907ea1ab3fd486a841720ea43d60ad8161242e3e2c7b18663210543562f786191fea18f445488a71156202c78c912522b2412c7b184271f22)) (q (ReplayFast.packedGroup 6 0x4aac5a8936b27114e7e0e185e4a73b0ccc19282b281830304013530187624c029cdc5730ec54e663358b50a72f111c32e5395850e009a9c9d36718a94e462c283c126c613729c7c44126714e362c68190a717156c2405389992e4a0c5ab53878c621d126d1c753227a159431886f70a161d122b1c5590ac6368c23a5385808e10f29c0d08d2702063a110d0d304420cf29c1c37106da2b9a9c0c04301654dfe0c7908d008646ca9bec28906794dee2e685c90e894c5e1d89316a6f3011c1ec53779152202c0e453758dee17929b9c3c108dd4dc6049822289c70f0429d84e2a6df1e9c66a536d87261e529b5c5730cd61d829b0c66f26c14da616b8542a59b14ec966536786be04729b2c66909261b5495553638ab611ba955c66925550a9e1538244a6c3027c118535f8d561ab42f2535d821e0d7c0c8535b86be42329acc37d2409233e02688cea6ab4d4c9aa532788024c9a98cc6e726314c7630c931ca623015c03e4101880e4c4201cc0390201097e200825e90b317e442c4f1587f63c5246ac05f11a94b9630492e4a4af0df492b509d8b264272458c61311614cae2f593129ba717dc9954dc59b8a374a95ac38d25694b8624f92e0a4430d7c910522386ca488a90dc35d243511de20e8476a0f7015c83d51c186f24702943c57f0e5d3fd601d8ff4a2d3018c8b452618ae649823ffc35b0ffd491e20992468e6300e4398523d86a24a1a08ec589023943562c0923ca17b142485e46438096190a449c07521a901860308892911b05dc44646f586b20632121c60704850aa615486f49f5b18247d648c986b6232296ac58f25a92b9603b8ae48dfb013437e53578ea205dc1b385bf0d0a19dc2b284a50bc94d5605b9343216e18ac3a25353870a4ba29a8c5390b654d3e0c792ff016546fe0f491bea38316648e052e587a21634972534d871e03340ce534b890215949a4c6310a160fca91ac36324690bb60a682eca68f425c3c1877f0a960b144215345890a15542d7509d8a3a42729a1c3930ee14d0609e838b05c94cfe35780b6a67b42941525339a672121299dc6890fed4ce68da807109014cde1c38c44a66b46c4708533387260672121c04504860762234c46308d21592998c077084614145724885806217b4468481d903a150a18bc317062a2212997c02f0bde234237ac0ed0de93d9e02b8f669f5b012c7d6532d8b0a1104890530b80ea1314985532b853e0732994c2910d294c9e031825ea64b080415a530b8a0e4c2a372c6e503c94c8e2578c7ea6430afc0f350e980da05426f3c5f921d1372e17483dc9b8b37146f383fb1b9514a60318528a1d300ec8745203807617e48af5189803a4622874d16321d2457a7a0cf412406203a294c6210a513d062fc8f40a6331d9498ac3a10f8537fe16584ef185d29a60c08a689ba7374c6ff5305828a05aa0d4c1a9034e06bc48941a9920a06a44d7519182ee05e48c841b5927223dc0da8948a323464449c81b111ed46460d281ab120938b60bb8179145538860bb81791c2b24440d289449c0728146f6c91b035225426e9cdd31bd934d60bd817d2631035606a8e0281ff17dc14f80fe9a430afc7c54d05a166457a06ac5631c5a120c69a8d0501aa34840239321084e05f40bd83ad00d6009c2e8927124e60fcc1068e210a5e105c70a4d359a0a4c8421393049a0b15642b1846f1c5a34d406a8d21232200f406c8d049c5b38b498a80652643038c68253158ac605f40bc80cf04c61202716c0d51a42368c0be817900e2375e13580ce9b47158c0bb855902fa02d4057804708dd035606a80df1a09035606a8d350ac6156404c8475263e098c12d8e2d1b46120498a8dd72642083471053218c361b24267c40d099d4c560358041262a109c2e883d4a63f05f40bc8065019d4c762f4863ca63715ec1a987609f1f13b47c753198b9e17440134dc5880210346e25317875e120298ac17b02fa0eb402080269ba70fdc6e952d180924b42989c6150c7d4c4602c807ca4e705ec0be9272a61f174c349530d8f3a3022985c17b065e0cd40bc815102ba0b9a984c4eb1f1d4c1e361863aa60b05e4152530388aa10548b15301875e1222515c1b7145519f633a867d0bc94bfe872804324914bf61e2843c829705240a58026a5f7127c29684dea5a30abc96852f9875a0ec423752f78cf619cc2f252f58e1e1c542f252f3871605342a152f18b26165463052ef8baa172439052ed871604f40ce52eb827e067a974c13f0a854b9e0528026a5cb18247c8927101520642971c55b0a294b8629792cc945706cc0d68a2aa5bf0e141c987c8a5bb06cc48052dba01a3a941fe902ea5b307ac17552d7a0fe120a96ac3670e254a162c79284a493163c92452d3821e0ada968c60b03b14ab62c792ac90ab044442a434f86be0d3a3bac56b23e21dd2152c2a525a23112962c6b125894b460d58af8a56b1cf495a52cf97ca0bcc60e52cd8222137a965c53323454b263cb85b4a58f050c0b752c587221dba95fc58321814ab60879248a54716043d785b4a4930d9c846520d8b02478a904c3870f6e4ae260bc7bf0b6d23262c092ac854b2be49048af9054a4a8c9064831813206223bbc21311910b1e25380f6854b2be49068af9054a4a9c90442a599220a9457c8b49058e20c43cc8c1706b206348bd809906a219ac63f85730ec2) (q (ReplayFast.packedGroup 6 0x2b6205ec7fb070239cc95c8359017a22f6570822d834a299a05ece7306b20af466a866b0f321fec1388ad906fa08b49cc88e9105622f405e4ad995b2069452947fb861e42dc1c292b926a633541d1833f06b21fec5b38bff157230dc665817328e62fde10991d28ff70e141d18359216e4ae49a98cd50f323fdc5e38bf7165a1fec5334ff799aa0e141d18359067e42dc9a9827116ca1e640c1825514a62eac3fdd3fb10a5060e3358bb70e9e29d45c0809b0af6084c0c1822c84ab1a743a7866b04264d1c40f88bb25120384368422d8f3209548718ff6830705cc3fd822d03054e361b1938c9ff30e142a1429382064922113c349044e0a6c1498ff8a95b43f458954ab86820a8aa54d0951949529e054818aa94b090413f54a396ee0bcc5c054a1868e0b42a4fc34105e630dc1688c24817b084c05e549d868e1d82a4dc5f722bd50468e49411004d526625380f7066e15928b5c63122d5525e10983490f9951f61a68762a51b084c5b246cfa50a4b541b3875102ee0e14a0490e524920c0c154827104ee3eda05ec69d27ca1dfc12782530da21b3c05e849925194e66335835121364e64a30c5450ec1438e871865528f94e6610983510e9a22043e68293045d2d8e5b18ca716ce19b466b4b6396c619a49cc4b63a8c22d8aa4ac17721a616344468441219a4f5a99dc3652675524e29d908aa923018c78a54458042006c067424d863a0a04a22824ca3770dd48dd548f8df6129c147547798ca51dc61a548d851a0b9a150c2830541522e9748742a91330dc9308c28a90f1a7484c548587ca10eaa41c34d2555520601e80b0a8ff19a48f7547d8b921afaa3dc28b05d151e633f85c0a8ef0bcc5fe5475807a05b29edc38d27b550a631385e49f67162c33f844128510a563d6933e845b0a6414a8fb304591fee1a487fa98731bc49778740976f30e45c08379176d46fe14591be8cb7128c250828e84cb099432d5473a1fa2ed28e9c3750d3a16648e947fb8ff21fec4218825063a0a4c1164ff99092238c3ae42558f321a747fc425184aa0c6c1285471826a0a3aa37c5fd0e3948b6249922ca8db011402182b085570d8415583a29b4730d466e872d19911c2e35e8da28e0f1c2c2de8706a64b4c9415c546b8bde0732a34c3430461195e32b8488a8cf005c00680b2a8cb008c00a80aea787074c9e1546386c21c5c2c385bea74b08fc13180b6a7131af49d24ca3a712328aa30c66f194543fe066844121fd3c5e10f80a51e2d08a6114875ca8bf18042fe82b6a8bb176c2e98744a8b719aca1b510187824402a2cc6330e89515e1a8866b116e477c3ae46bb8c0e1a3235bc6b70d761792a2ac5d30d19368e6d18488a6fb1d549be54538086011415b536fa6de3192a28c5852241513ea1e93390aaa5136224938085570aac96a465b8126196aa25d44b19b5502e2c78177250a502c32a80b6a6974db43a9934aa89733743ce8c64a8931bc486c871aa7af43249eb5447813e19b42b891eea88b076c17254438cd61a747175219890a121c2239218a88305dc864858d13ad50fe158860b056950f6357938ea8771124059543990d607cc22c854d096d505e22084850d56505aa1bc3510462477c3b15435813243b2910d22106564ae27dbcfb7067950ce2c5867f0b7d50c62bc809d23dd50be3cb933ea68f0df44149346a793044c9e4542d870e5052a15c2130459052e2a180c3029550a6397846f284f011c8e75413a8263192a12c5430d5e11049b684c509013fd62278ff4a8471614237541f870a507aa10c6310e8130e61ba837d1871507e05c90a4a83b18cc3a0541ba6e20cf2a0cc561012a111c88a5417890a1ab42f2867d0c1211ba221c6a9088550563da93c4a8274f5466e53f18c464fc2155c2ab249147be249837d0d3a47baa08c13b033d503e2c790e5048216faa06c239056149a60a09268a8171d449a180b70c564f2aa04c385074518be31786bea80f2ad434e8a52a80b47240cf540387ce121aa00c3fb1d294ffe14282e488bb124c22e53fd8a8601b4852411986ba04640538188a7f7235c9fcd09723814fde0bc81a103394fd68e4819ca7e7155424441d786ba075a9f8c6250f294fbe1f2848083af075c2fe82b2a7db18943a053eb895615929e8c54327a242929f4c62b246e1d029f3c387074545460369150a7cb166492b53e3871a1cf443853e19726144a9b7d36f19b54f7e4628708a7bb0e4c46053db8e7a1e52438c6af0f29209e413848f10e14f66195828727af472485253d58f42335233ac13f02d5110e33a8442a7a7045c15b53d1826a47229c5d38b0a254f3e1f28434a79b1d9c86492f4a79743248a153c983a60ada9e3c32d04894f16357876ea787044c15847f78cfe1fda9e0c6af26714efe032806d02d14ef60ae8542a7770f9424353b98d624e929dbc6b3019a49d29dac6b1016d4ece09f934ca76311547ea53af86560ac2438c3b710e2116a9a3d347049d001e09d8006845f19ac109822ea71b02b49c653ad808a02ca8fbc13523ed472606491c8a3cf14bc24f91e6a69749d422080c926954eae2bd8760a4a3426c3b040c781964942060c0c7018107560ea8113056d4ea68da800d23654e9e38d82b48213042408c8026a74b05dc220858d1b4612029b9c58526e54e8e1e08472a7430dbc1b88ad89183230403790a4a713) (ReplayFast.packedGroup 6 0xd3c847937b0166088c00a937d0bca18c48d349498032003409049138b3604ac0cc4821a512208492b4911a4ae435c95548d9a1ae1d82181c283292d0b5e0d58ae083e305040f882ea81e305dc07841d1831a1c82078c58f279502f607881d105ae4b549428367017a1d4c1c383a304e209dc1b381770606492487282a91f6d20ae1c392b885af02f487d82d711b209fc0e89095017a1dcc34b882a91b30b5c05e88bd870e1dc216bc2d721f602f241cc60b0e390b5e16b830f01e303c4411ccb718c91d8e2c492e085af03c40e880bd104609fc3b18363021e073c16b818925a60ac40c6811901461bc438d81c7050a0a1c2e480270e8a20d603f814302cd1d8e0e880bd104609fc3b18697212a20aa416c0311e8120ae9b78cd518ca336ca508ca48ec702f407881d110464dbc3b7838d28ee30a43b1482386b24f9a2f8d4450be217923bfc5e5002a07623b1cc6303562c422a5c2cd06790c2636790e885af25240d589ae84670e4c0bb875306ce434ca0540f185ae02f405b8697072607440bb87530a9608fc2a1922306c603c4869823323920b76053810d031108cea208a0f140626bca508a0f14061e9c4d740f186c605dc07880eb04660622166c2dd05990b5e05e81d106b25024184822da6860d64a0483930a860b5c11f80b702ee1d4c166833d04ca08cc0aa818883a31d8c3c2877f146202f41c98543026a4ba485b9343016e18ac11f8179045a1d4c84787452392173437c86f108fe11f40e880830cce08cc41193bd02aa082c21d804f10564dbc99d858707a120ae4158eaf01c23942415c0e301ba3bf2411c1d528ee207e40f80e101c6390a40fcedd01ba39f23c2c911036226aa3bfc913036226ba3b1c27704591b3e00f8019019d199e86493750ac917c68c48023019d094e23f8432845b02f411682528a974e9413f422d845a02f418787fe859b03c4121422d845a02f4129c25304fd0a8e55c81b118cd094e9d28a3084871be4147422d817a0e1c95c822d17f62cb45ff88bd14ce19ac1a880b7047e026c34b90b701722f1c1388b7704260dd4960422d99b62d9418f822d0cd609c43a680bd070e4d0c05b823f0e4e1a5c85b85430172048c1298173186a090c5d942538cd60d343a68a5314ea084c1ba82830486094c2a2882b105a220484d8839045e1d8c14d82cc84870dd4121422d84e20d343a680bd156a459c5d88173016e08fc1098697216e02e48a38c32817b337405e854b24460a8c0d5822d295a09fa2a5c2a303622ada127c34b049d0a8e1168c64849f15d48db422d817a093c1169223063d093e13880bd06b639cc5db85f10d9e439404c924901f24a1432f92d50dfe4ab466a866717fa2d945d9834905061d3c34e82132512090c40f88230a96425c41488350f0a093c16082a28ccf2cdc5c08bc715ce1a741098349258517c6116831f956e099e0d28b128487084c1418349063e034c899422d817a0d6c0e4c38503070c3c1d140bd99b6090c87e80bd19b2060c66a82f1039206c41b983470736213c84d92ab156e52a413f4183817a060c63381ab162a43f40c180bd045a33645da869d04fe319c0d58b15216e06c455c9095194e124c1b18a0b141e3fb4a4f88d917fd060e0c18243996e072605e8c64830743f411681c9068e06c485b8bb7048602f466c8267030617c41b1866705a24aac34e88d711c6425c3ee91c107362eaca5192e9021e073c9d7466782360d8c4e989d7173e325c3fd88d917d517c654d940705a1099e0e481b10486425455b41c9845a02f466c8b890d3a072462685770cd20b448f79431069a0264541834f17ad072605e8243212a2a0c1168b89216e303c5db8cd9039215ec1a9869d2756427c46b849901b6038c84b882918861dfc128808905823a0a0e4c22d017a2e2434e90b70486089466c86670be20a440e78a010932036c0718c4301123b2472b8e7108fe099c0e48ea11dae39e2500c2911fda0bec41e880b0392000a2f8c22d017a42dc66c85f10932038c621808928ee3a0a2f8ccd928ee3fb2121cad9196e02f466c822d15b2280459e866b0be228c4868824328ee30a2121c243196f06ac5894ca38b1a0434a53469b826e46fa121cb3d0cd6090c2f8c691189a124c832424395de0dfc59e859d135626bc51890d117ae43443358c290be2126406d80e101c60a940448e511d8e395c05480a50486032c0138e7102060a6473045f183d219ac15e90e10d36091c7e785f103c530a67f6849901c60a940448e82946330a40d881ab146130a654181a515dd214642891c096473bf406e8eae95b343f4500c0bd04fd08b605e8c63036206ac55a8b11045a30cc12a90fd023632dc1b18cd7140628046318cd917621fec5fd88d9821e0d3c08c93d928191fee1a382f324c2430c8b24255a1fa09fa116c0bd18c606ac85b8b10817b09dc05e41838f322e049168c24817b0c3c66d87fb19aa1e6405e8ac9034a0dfc2ce8a4506b21bd41d18b5707062c8c34e80bf24ae23a4476909b105e49841298b2d062643441688ca2817b1fec66a80bd030609541c192b907462b841ac822c84ab0d443cc82550dea332c5e38b8118524344a238c2484ab0d443cc8ad904aa29d40d28ae6830702f466a83510f321fec1388bb703061bd446c8ccb84aa2eca46ccae71702522405f88d883070d443cc818304aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a861ad86a0a37f1ef438950a38afa14ac85151b786b61eec3fb51a185e60e6a8cfc6b9090145fe3d883dea2cf1d3c10991a124ad451e930870524d943ce1b2940ea1d30c2c91050c38b124b32489c7a327a90406017810086ef0ddc489469b860e1a6a85fc30d279142f61ac9408820f041c8fb50b98afa4d426e9c0371ba5421e01780029fef163c9ab4f258b3a45fa3f1c581255d051e036814689af141c768416d9d1210347584105820a1f8a08fc11f0dc2135c0b68f249f6f134415a4e5581c6036c72a4f419d5a035c79c4f25a1821302783c56109093b5e7d6939c9da301d41f94ec9802e00340574e518c6a179237bc04707a90bb623686f682db047c7d08e5102d90abe2e483f282db1b9c08f8fa10dc2121422385610aaa4c04374830d02f2021c2cf87c50cf61c54387816d192e4f3490c94030a7d05b62cf8087023e3e843e286e1090a155433d8715088e121c93a93010dd20c3417690fd055e325c10890a102d919ee1b085be85db10f4a01867b07b10abe1ee82ed15c905b61b08555089216fc00382af02d93a0e00f80110165047e370811e9cf3163c2df4e7189d603ca730d4532325047e13e811f1ca3021c2cf8e509caf473c23a4e518f8a1b9ca3145f3851217ca721c415201533661d985e10bae1d0428c4ccb8ad615a46254bb7a8a646ca143c60923f9047e08f859f19b21eec9568a2b061a1ba464b931719960a1c0b3813f0a7d1f8e2538bb6825f1f8c0974cd98b3e021c13e87c499974c5c0a54c3385be0f443fa8609056d2e062c790e5011a4d3a4e7c5fd0c020aca0cdc5ff24e1047e13c864d033610ec21b91a704fa021c3cb859f0f8a0d841868535255a047c515804b2786428485b81670502076c09181b725e2273c15689d316230de416749d38e5a317a167d19f059d047e8e7811e850f052c0b8419b875e09cc13e864d010e167c3e291b106c20c34956828707ba428410881c11c5a28ac0a5819b02cd0a1e9568286939f06cc54547198ade15ac2b48a968e2315ac2b489ce823f0d8408f85bf0e5e1c541ec467b802600541b092f50b7d13060d68443836628d2143d0b71455066e06180070336434a08bc287022d047e33d867f07b1045e19b828927d503162c6846e810f03142218087018a1b9c13c811708821614a118475079a473a08bc2730dce021c35787531622047c032931f0406082408b8083056e1c6438889d3019e4774049809517024e5c26085f102d60fb418449d38726274c2a1411f818a09e405a86af04e6021c619830d022e059c85c806d023e274c8ee4c978382070c1084c3396221abc139808700e22e045cf830d022e059c85c852f06112c46043830d022e524a40ec6332536207208fc30d023e13449e449d387264db497490b71622274a08fc11f03a6013a614c213286d2ede1438f069763172498745f38e2217ca266c00f001a033a260c4cd09812eae55881b118bd29f60db81b314f92e7e9b68393098a150a588c5e30bb21d12541c56d0ade15a45554a6da7623f92460d02d209e102475147378c0a0f4237bc60526f10d161a283471581142e1c68737291912a6089804e810f021c06284438f6a08fc5154087818a1ed40438a2a878b1d4c1428f2487874dec87942ad836629b2043c6e90d5e4c5c3d6839326da03341e184810ab6021c13c82ad078a230418682110106110c0a985428887030c15b86f10e3617448e480071da10f16357936d07264c5c2cf93e3050a4da429f813d2682070c0fd814b02d90ab62ad80cd072605e498b81c103a647241439419055a04d407b414b822604148e440878d5e12042209087019a4db41c99317078a110c460808707b217440a5937a810f021c18690a0888744741c9873726d21cec22182b70c122c42221c0c90186033402583d90ba2051c2a143c5811210da1e1c6af26da0e4c37486e7018a1eb43a9850b284a09e43a986af07264db4285863108f61bdc21383c3078a43cc13c86af27de4db406480c3019a0e4c0bc931708862a0c460945d0bc64dc48e4937d09520c3410844a9855a04d4254444387261cdc9b48b9f273a0844221939e973f07040fa814727fd1bde9b6839308e6473c022808725fa4ef4a298211217a150a285c47b02f2167c2c8904b0a161bdc86684aa97031abc9f1838d07e61cec3ca4a0f941e317a2eac3f30baa12aa588c5e50e36070415b450b8a16412a56cc77716012ad62b6856b18a1031635780c5090a155486049af86be05dc8699395067909be2ea85c90e35031606289af04de0d7c85f855527820d3a08ecb0d0a3a2c22062d0d1018a0e444d78ad882130fcc24040c58d5e1e541af875302ee434c08e8ab52772032c06281090bc22c42084c6af023a0d7c3a9817721a61e5455a93b9019603145c0835f2702155498b8481021218c426281890e8a02cc01e850502d12e061af93810aaa2a0c98b8b1185121bc408482b9275a062255ac9af15692b669d4834e956b0d7c357944f069d2a0e9f79387090129d62b6856b0ad23272507c51d18ad04761af811d0f5a1abc1c68795050a0d7c08783011405282e2ad848894070ad43788a01a87e4e9a4ebc59309e526be85b823f01860d7c3a98393292a150c87e86af26da05dc86989af0232274e09f93d10bc2175c3a249af8726150c9b6835f0ea605dc8699381027e) (ReplayFast.packedGroup 6 0x4aba366c203005233e46cb80571aca08146dc8329066e484c40d90b12402229c36687df07ea107420a84091b6e36bc6d886430dfa3edc86247dfa65636fc96891191a8d1b3610280291b72365c6b292132162229c30c820319f208ec3668dbb08363c42366c205005236e46cb8d65242642c4453881521de18641018cf9047608e46dd8d1905761b342048db10fbe4c1c6de46cd8bd2365c6b292132162229c393861926ae18f43ef85bd8d8636f215dc02b0bd24c0a014c205057616f40148da100ae494c40d92010d9a3754018807d0e07103c70046cd840a368438186cc8eff134438d4703840a08e468f806181be3802014c2bb066e0cc4172802900c219c43818d631b4a0b0c3618c3a8e07018433886150b7a015c929881b21624804453930711960a44381885d1bb11c0e33886fd0472037469140618b7a1b0413c80610b72106c20a8d9d1b9e1b3638186fc80c3229c45588ad2162449490092531ac6015416182f710ba0a4437e8d9880530aec2de833706620b94014827904fa01846b18da705861b846208dac80c3018430a805724a6234c85883f5083a105420488a70c6e18ec2f386cd0e070a4446546cd8eae1d540e087030dfa1dfc3168dda8053018433886cd0bd235c40148da48d9b185431d88a721621b3420d9253113a369a366c6cd00ae16ea366cd63058630ea030c6150d8219c440c8da51ac6369c2f486cd00aa227431f88a7115a4584900806110ba221a44ec4150812221e3ef8d9a90331b04338861500ae463485888a7005235cc6b8922f0d9a105420487df1ad119c63ab87510ce100a602b918d2162229c40d92010c2a232c14888190b7601f406e922f0bce00a40ec823b0472348a40cc8cb0522015c8c6881b240221741fa841b083a102431b87030fbe376c862864309a235643318e368fbf18b49578dce8e071c9c2ae85191b8e431425684d309a21c0a31bcdeb1ba2386431692ae8b7b08141018d0319ee33cc30c86370b7a1aec684862d19fa22742789395080a34022ded2132162229c40c888700be0b0430c820311a618ec1fa85bd0bda17ac3998cfb1a1613bc86284d11a011aee3ab87510d821b0c683867184761aea31bc203255e33ec3f7840d19fd0aee102833706620b9410187550ea60aec31b94211a1918de1d787570ac21d5419d85570ea6070431b8da11ac636ac02a863122d64abc3a4860b1b3214146d4885d1b3e1f7c3f0463780ae18dc30886311c4e35dc790881b21624804453885d1bc219c41fa841d218a387426984d1118d217620a91068c6f015c1d787570eaa1d4c0e092af0bca179c305863710ba48543a485051c7948569908d769c7b1d543a9855d0e82145242ec6370eaa1d4c7138dd51c4a1d24018807d0a0a1f8470987dfa1de491a31bc7550ea618dc7138dd50e92104c2828e128c6f1d543a9841d082a37846e883e38a0a1d2215dc205066e0cc417282030eaa1d4c1f192af05764dd49b4928926a21d2494d84e90c6e102420a8dc68c6f080c9ca8cfc8577398c3aa875305761d0468642bb8fbe0aec31b47df8eaa1d4c3a08d7685770afc15d88911e4237ba15dc7550ea6206440d82bb2402485403e84e900621d246f046378eaa1d4c96643e38406398c102833706620b943a986110c6e368467b8d9b1b5610243158da710ba1f7c8b0927707c5217620480dd00fa345c01682391a8a4b446d485eb04bf097c6ce46378c22080c73182050c6e18ac7138d0d1aee37dc2048f21103642c490088a70ce3037403e920f1a5200b471e823925a2357231bc2031cc6081419b833105ca1d4c31b8671057e33cc6b787431ad210242e486110eaa1d442ae84e90a260f8c42e886121de22b49078d750e3613442568d670bda493a338c611040a080c2ae92951032206c15d920110c24b4c2748513273237bc6b48cfd0ce2353490a83f5082a4e1c6e3539984060f8c1fa9395081235bc9448671218a134c6aa539587ea080c6818cf307f619c467d8cf1270f134c86253078bd24c1a9bccde507fa3442620c7510ea6304461f879d18814dd66868df707fa37829b4ccf71b360ff46cc53579b2e35946d8889d1b814d4698f8d011bd60ff46e8531fa63e33ec2038dc6a63f0fe42098cfc9ab71d543a993ec9a8336dc2028db09863135438d48c79aba198c71e4703a5361c0c6b18d9b1a8a36a416184f1053a2f12381c2c10e0635d46a08d690bd60a7437688c7107d1c0e7908819110e1c0c2788df50cc63532381c2c10ea219c46188bc50e661c0c6ad530f831e28c2321c60d0c854c060d581a5150d28c65158a30a5fb4bf420884171b9d4bf66e8840d1bf94b869708401081a371a970cde907f6373a969c7530e854b363a08daaa58718c42878748a58316c48d852af8eae1d540e083ad0c1a179294dc6170c32366a944cdef1baa0ff468151bf86b646fa88dc6092145230e95c81208e130d640c445f5895e17d438446e58c321b9244fc57f0b6920f62a182a49077110488d45c3857e0bdc41d85c32162227a2e1c83d1076230c85885c2a45b0cd419782e4a2ab455441f5221a16622428c2c6212309170e38485c31e3d1c1e01d84af05361c1c7e948c5918a073264cc3210646131457282e496b32d643378c98a3ef414483084af201d31de24b849118ed474e001906b05363fb2383c8c50e0d)) (q (ReplayFast.packedGroup 6 0x19c68418f128c8700c4468405380a6340a31bc7510ea61f02306d17919fe10246f4460b9bde37541fb8e008c0f105c1ff8dee87c71d543a9863107c516f602a885c8b771d5c3aa83af1ca107d626e9322805307d401445a38a120802171c7550ea618cc171874884031d543a986330e7d00a6100802888ef1d543a9847689b71d543a99420899f33fc20b8d0088ef18c4282873e87eb17b420a924e87c31c0c6ea405380a637ba0f3c7550ea61cfc3a084e9057a079a029c4031c0100a6014820500a6038c70042bb84ee1f0a12fd2cf1889079e736918480a700a410182051a050136284873e80571d5c3aa83af285100a640c8029040600ac0268cf719f618642f6949119fa014c000805b19de079c31d86bb08fe34220f3c619115243bc10181e70c5a342435d8cff0406133c8ad8ced089608e602282392365079e1d787570eaa07042f286071a0e3e7467f40538406524467e86190eaa1d4c02988a72162463494a8d0d057a4b0a029c203292233f403a85ed0c324504680850700a634342dd863b07ea1aec78d8d0880a71d543a985bc809b00ac02680591e2a102430b805303ce16e2029c40900b21a92026c02b103200a40e080531b32015c02692532162229c12f841b1b9d097e30c88d303cf48bc36086711bb101366e387550ea63784026850f0c6213142f3874907ea0af40f340538052206402982bb082a17b412f9201115a45141f0425f8052206402982bb04be0f863aa87531b361b346d542bb882a17b430a863f1152229c87790b124a636a492387311b3e055c6a24053882a17b401887570eaa1d4430583e10c2a18fc45488a7115a43bc8589201249e458c92984ad08961c8c0e981cf0d26369415d807d1a2e014c8d98d2c87c3182c20a85ed0eae15843aa833b0aae070423b83af0bca45ac308863f115a48041f04477882a17b43aa87511b36451445490ef249e12b438d43e19b56097e02b885c809b1d5c2b0833b0aae37846e3802d875e45aa015c81908ee01342d184db005a102412f83e1005618342f485eb1c66190c988460d8056234226dc02d09b618321f0c3e1255e1d442f485eb1a4a38cc11c846d17610f8640c8477009a168c016825f081246e212fc059255e367c1f0802b1a2e08e49688da90bd622bc453916105c236ac315825f1b4d0f8631b88d1047617ac9688da8805b102402c83e11a8a00b488c86370c87480433888ad21f10f86204805907b64abc31c82030876462c204802d07c2354c6a887e524fe355c6ae85e90c564c9c6ac460d8c1a1d543a8871a8c6f36942f488d08b4711dc026840900b218343aa87510b4618dc3bf8da88c6f4abc30887cf241d168e02684770c1a00a43aa87510efe0ca419b8157264a1bf411c83e1081249f21f0c02b005a344a026c4770c1a080c40c87550ea233dc1f0877f00c64abc306804d04060ca419b8d0b0bd6168c86283d5095a134c6789325053a1bf413c8239271a33b431b92911a1918de3158d090d7629a22d1c06307ea16ec67f8d0d264e18ac68443e184064abc680840524fe34343158d090d760f8223bd2af0c2218341d6820310321d5c2b0833b0662155c3a98337038211dc67b8cfd037a45ac31682e71a1a342416086bb0b4618dc3388c3d1326341c2f48651260e22a492e872907da30b231bd2af0c22080c13c86e70dfa341c1489307226222aa2d1d2af0c5a342430681c1075a155c3ab8561067645ac68687532246344223bd2af0ea211dc2d18df104762ec42368de901be346a2d1c477103218dc957860d075a1d5c2b0833b0aae1d443a981c122d6190c41c823b0ce21bf45d8827d0dce0a4423685af113a232c70e8e411c1e168ca25489d9b3a037c68b48399b4a00d470b8057083a234a321c60d03820eb42ab87570ac20cec8b58329066e190c21190c509a24c9437e823b1b4a20e401a4477903218dc30683ad00521d5c2b0833b06520cc42ab83370382231c8b582e708ee190c21190c509a24c9437e827904ee300c63582f3187511de957862d0c1a07041d685570eae158419d916b00ea17a43088477113a233e0718d9c88ef17a495786111b5638e470e8057083a48bc37288ad0496480469d847701ba35744678d28918f17a440c8637255e18440148d9b00ae22746fb862b1be6231c45388ad2162480494a907b057a34bc03688e51bd611dc06e8d4d1a36233e11c808d119d23963a985090e85231e95786110bd222746fb862b260e37ca44ed21124a518de95783b50d8219c444e8d9b1be2015c2f486c31be618ac6fb85bb07ea1074862863709a613446a688a51be92276957860d075a1d5c2b0833b0aae07048b5862d113a38e43618034913b4abc31683b5113a38bc6d385e900ae16ec1fa841d218a18dc32184d11ab2229471b489d8d86221e3648e049073355c4528e329033080c67c87df81c636d2366c50f0b7b18c439f402984060cc419b82e5040a00a467c8d971b72359402b86190d9a37043ef88191b5e20e43aa87531e961b0433888e50b7a36ea41cc8ad2402217240cd2af0c5636f40e083ad0aae1d5c2b0833b0c1a45ac6d8820319f208146dc87550ea2221c6df8819039e20e2443c5eb264e36d240cc6fd03820eb42ab87570ac20cec306916b1b620ca43a8833725a2351c0168f8f1b6e134450147df882a10246d78db10c62) (ReplayFast.packedGroup 6 0x1d4c19b82e705ca189402643b380521d541948751066e0eca4b7c0291b2a1d543a88291053651bc71f43b38bfa0ecca37496985822f2a4b0c0291b2a1d44148829b053238fc8c78d5e929f18d426b493f9c5624e620b8e10923f22a48a249198b921cfa486cdc3121a0834715891903f636b248cc0291b2a17bc30c863f1152229c40590b122b23c846af81531af1079e31581e6921b38440fd820d1b5a370c0148d9506520cc419b8e2b0802105c2068df91c3e379421592171c820b9c71f82b305820a6c5e5490588163842077c0ef219a0c8484640cb88821af489e938924ea120439d873d01960fca26ec49f0a56137247bc6af269523661c3879488e31a44302847091871d443a987c28fe73f948308ea71eae22947e4478f8f1e1fcc778844f1dc91fce229845520151e3e8288f0108a2406a388c4f11ffd1c0e1db90128db721dc43646b38b2a12546ab92568bc3160c96445dd8aae16d22ebc38d0edd173e9de9408859f0a0c16743af87020eba2c8c2fd225110ce2ca925687631ec43f943af85fa3eea1d6c37d22cd06a61c3878e804747c4463401d8802106c7424015a62e007450480230b0616d437080148047005413e8d3b137500760db85910352164400a8c2d076200741d6811124923eda00ec591002a30b400e8cd91271007600e87110b2206dc4d2859108660ebc2ca8023135214742d5459184fa0052219c491003a27821d9cc310561008e00a8697112a425c01143ad875a0ecc0888e6c876326ec3d18a24803b0ec41d6801d018a45e21d7c015185a2892012c8d92565008e3c1837306fa1acc4bb401d8db6005600a87030ea610cc00e802302f230f47284023804a29a42be8753187a4a8c0118d1b1396178429e82a5075e0e1c904877122d60d5c2c88919143225a44ed89ed014226122c8c48d13c10ebe1d7848d121a24fc0d389a0875f24644da81a7129d00962eb85cf075e0eb429e864f1b8a0a92011c5dd0b9e1a2c2bf8d58803b1c0c50480150ea645048419118802b1c0c219915b002a00740118591004a175c2e783af075a230c29e864f054a16d42bf89612062403c1fd90589187160489f832721e116463818e510047007400a915b0e0610cc01185ad141235dc0db81a983662412011c75321ce43240bb80d525f225843d781a8803b0054381915b0bba173c346801d21ce008c012c9391411008e9518702803b17742e791230d1d00562c8918b0046456c38185dd0b9e005400e88c923221a3a00ec7030046164450485e126aa23da00ad46522f2282400e8387002a009446185dd0b9e1a34873857f12c23bd47ab8181123d16468ad87030f621d4c011918b0f6e44c42ee85cf0d1a16444c9896192c228644b7866d13c946461d694652219462e011843322f214e450451798366247a011c7030ea6420c8ad8015004602cc3818359070e10cc00e854302ae06228adc2770e06456c00e5171a5aa1354924515b8e06456c4e58d771ca1456e38184332282456c3db83870ee20d5c2f0916b8a6639cc91f515b8ea6464461e8e510039450648f81b3141144fe2c08a688e07175c2ee86bf075e0ec43814d779aee1f2a49cc1b7127144c62ee85cf07620eb4a32847108e6448e2c5868ca233126c24889da91ef06cc0d688f6927306b449c401d875e00741d8802322e2120263bc49b18ed441e2048e86a1f321bc44d4e51a68642dc72850e782f229a2867c67f2509420e0bb858d219130b61d783b118593ede2e785e10e3a4d9c38d4cd9875e04fc9798cd89f534cfc05e4f8fa5aa1b9c2df4f158b1e0d9c94287f70d024d3a789c7bb1e231a048844ed386ce0642736c58909c935c61aa8d709ca3175c2f087450e8238f61c992e888b74aac33488df10de116a70cc7c9017937ce24990609b570d1c9264da9869a433c9304d778ea205dc2c790c89ae30a1417e82b49ac70a1417e838105c935662ee85cf07620eb4237847104821a326abd13f0b5534ee0d8891e886710cc2eb85cf0c9e0ebc1d68435041a10ca697c0d301ae392a694ce5301ba3b4a692c7b70b6d272e0bb858314d1264e06a90c892c325844ed866f12d12586334866b12c110ce4c983af075a10cc4e549939a4a0ebc4c98d2907f21044205902e932708344c94d29875e0eb46949003082e3ffa694c40507fe4032692c993075a34a41068d249a5b17a41799377260d34a61d783ad2002264c106903b081a40b2692cd2520160fec8274d2588020fdc80c499393260ebc1d68d251d123a5c1fb8ea29a4b0ebc1d68d250806103c8004d25875e0eb480583fd2059346e2bf92f89a270a6c2fa499393260ebc1d68d129a2f1054a004d139a263a141ff8e869a27102c1fc8e949327104c4c94c418af6467498d4c3d8b5a4322616c6af090129a63a990c893270ebc1d68419080e3ffa462c03d2709174e2e485d30d1d17d62fb803b118a17d2472c05511a1234e2f7863c91a300bc03e48c786a219ac2b68760915f42dca4541b5961a147c58441a9835206d21dec03b077922762c091be8d971b2c7d4485d88d6359241cc55d0a2233dc6868cfd1a020b042758c189033124465547cf8aae4b02398d21f21ce455a394c6690cd62d4a381c26309051bf6198815310791b3602c929285ab1d543a9863305aa1d0235dc33110791a96395925c8d271d5c3a9825d0c5d))) (q (q (ReplayFast.packedGroup 6 0x92c02d86e488ef0cc40ac883c85c3082c700806d074211dc3e740058416001470082e108ef05940718d0285c3380470984190412340a002c1f9000a3674170841b02ca33da002c06d0742182c01483310ea21d4c30c80050006381c2f793350f86185436086e70c76381445488a7101642c40e58d1d02ca183467f907b1ece34c41238071277a46d2002c06d04160e848d88615000a11dc0b28052800b01b41d091b10c2a106c00281651a1918562ab85b0800b103420d8005052e082467d42978eaa1d44304877e800b01b43a983a10ea21f0c373860b05e217ac0b28d0b0dda18640de80290e961d443a98d0919ea33a46838651260e22a4453880b24ba42c40028009144626e450f888f039a07943be834707360a5ca4b884e8c170e8437088c28bd700a42f785eb1b21133e267841b083a37f22fad2e10c15014e3068052877736846cd84011b390bbe2ab855d0c810b866ce84171b3d0b5636c90e284bb12b434a423d877a07d60e684ad265107be198933c83cf16c43e040df8c4a1cfa036c06d01be082c71540df81be37e40148d950bde07bc70f840503ce39c472041e780da0b546d680df1bf2079c71d80291b2a17bc9938e1083cf037c6fc81ef1c3e1d543a9855d03ce36b446d80df1bf207bc70f84050aba390428888a283cf10140148d950bde018c0f38e412626489411e41e7880a079a0f7c0df1bf20bbc12e8d1081bf00543ab875503ea387c06f81ef1c56189c2ff91890bca217c009852f24e107be0fa8e1f00da07bc708841b02ca34420f7c1f51c3e01b4198815d1079037e70883bb1a22037c69583bb1a220b840148d951bca17e401d81ef1c8201b40fc820b1b5a38ac30f85f5089603647b18d3f0d9211fc71d45f583de390403681f91b5a187c1058e2b05c237940fa8e1f0ea217d42278e3504822ec426b87ef1af117d60148d950bf200ec3a88de718f63d8c11286c10cd61a4471a40df81be38421ddc1f51c3e0bbe0b2806c85c337941708e2b081a3842170cde505c234442078e1085c3083c03641f583de390419883370aba146c1708de503ea35e428a84ef15ca36b417782cb183210442098e2b085a34420fac2e11bca241400a81ef1c820b841dd8e2b0c4e1d5c3aa81f5138e17920facde50a36155c2ae85fd03ea38fa1ddcde500da185409681551abd0b8617086271c5624e40f782e10c6a189c1dd8dad0c3a17d468843bb9c8236b428d8331066e15746bc851505de37fa170c51b03de39040148d950aba0b8471585ef07764c4c45390b10c4235e428a921315ca36b2310c1ef05c20eec03685f51a2218740fc8dac8c3b00a46ca8e411c5617bc989802f115a480498845f582b201b21ddc93f05c3005403687570eaa17fc2f289c7041e0b820f7c331098a20f423b8e1f03de0b8668884191c2107be03681ef041e38aa0f7c4771c3e24e40a7c4c50d7501b64868d1100da053c71581ef07760976014932f1b2907be720814f1c5601b44868d11005236540f7932f1bf20fd40e182e10b760f7470f860304ba09cc20e8e351c761b0c64443f580520842170c1c303de053c715806d121a34446e186350b76135c3048d791bca0b0c20a8c1c83df053c715806d1b8600a46ca890d1a220ca419b8e3f05660a6c5f28bcb0812107416182111bf2387c4a78d78829f370c0148d95121a34441948337029e387c0f78e4105c238fc159829b0dda2f944c388cb0bea101c6d68de51bf217fc2dd42e1802a07bc720890d1a22053c70f80291b2a00bc3ab87550bfa0b842f2802b0c5237e49848dac85c307bc720890d1a22370c0a78e1f00da00a46ca81c31b5a0b04465898f0532104c6af8f911bc907be0368d5a829f01b40a78d5b1c81053e00a8dc312de01b448680290eae1d54194833707660acc5f28bcb130e0b041618dad1af218a426b85e51bf217fc9bc406d921a34440368e2b029e070c0f78df90b7600a46ca8dc3005e0af47c58e3f0c12379420a8ae50662051441e406d829e070c0f78df90b7618d40368dc3005236544868d11005e0cc419b85fd0bfe38fc6f28fd3101e215c9238e1f226e135c17441ef829e07bc0fe8e2a83df00a46ca890d265e34420a7c2bd1b8600a46ca890d1a2200bc1988753066e36b417382e5098a37e441f88151036202c9008fd3020238fc70f89610a1207347cd85ef1c5501b66e180291b2a2434688802f06621d4c19b806d057a07bc1708dad05ca053c03a8df9107e205440d880b24023f4c0808e3f1c3e3e6c4b0946b1c550b860f5806c83df0cc419b82e700e60ba2036cdc3121a34443ab87550aba01b403b80731bf235e41708e410a320b0c2788c1903de4de420491890bfe38aa170c7550ea65072036c2e11c8201b41ddc4db1bf101b66d68dc30ac20f6c31083bb10363c7c6bc806d09050eee6d6862105c239046e180291b2a2434688802f0eaa1d4c90088570202387c1dd8e3f1fa6202485891691e3e35e403685091a7e1d24125862b1c750eee3a8875328920eec6ad84ad1bca0fd471542e19b5a01446e180291b2a2434688802f0582463440a881b101621847e98e3f12ee01d46fc82e10c3925de6e180291b2a2434688802f1b5a01448c6881510163f4c71f881b10c248046bc88e505c225dc6fc42e19a220b849bc83bb1c3d25de0388d3f01b23842026c7550662) (ReplayFast.packedGroup 6 0x45f410a9203101e202c90088a922ae4c4c3098d091c7216f42628d72842b1b042f38751044a085430186911c6e112c3098670842b15842ab875108de08544438e2e842b19ac95841f98c7216e445488ad21de202c9008c8903f6070c2dd85e700ee2b9431a80290dce183c139910503f233ec47281451acd07e63a8803b047907be2f38daf007607bc0fc86e70dc236ec6da8dbd089e184c7b141f9807607bc2f3875119161a4c6de86130e623d2c7b18dbf1152180c4058dbb0cde480a0f7c6c10d2636f430986c30e6236ec3018dbe80fb00cc02681fb099d017688b9158809b00cc31c800500520844019800500da00a403e8279009a017437e81f903de3454070800283df155c2b0806d00fa1b9c139827900ba0014019804d0dfa07e423a855d221e1b840f7861904fa1b043a883370bde234c454880b0b62020c17784df0ffa0a9453e81cd2682321c6218b9518361fec63e41f98652155c01e908d239d07be0148d971af636946d388b11152202c8ac86fd1a8901760368005006601f40f7804d802a09f413c82730dce0ca4198855725fa01042d8805d214a28c40c7908d02a63e44026818d020649c43fa85d125cd01762ab85b100820cec194833100ca01740a9854303424c3a02ec5610652155c8468e5705dd0136014855d00d60194289804d00b907d670b8f9d1bf901f603e806c83cf38346da8d6b0cc63542026c55d0a260cc419b82e500520ca41598d41009a079c6cf8deb1ada0afc8aa41e7880a37d46cd8d690b860afc28f8bc4809b078c20281dc806700cc106804c83c736dc14d8e1a83bb37d414d8db081b303640ee8b290cd22cba0eec66f0cd62fb206ccbf1166619b4602404d806601b400280d9009a340467c86e900521d5419483310ea20cdc0fe81dd1a1651bc81382b10c4a189c7c882e7263e20e20eec01519ee00a467a8cf90eae1d541948331066e1bfc14d82b303c6343431281dd17ca261c2f285ff26a1078e39382c105ce2f2a026c02919ea33e41948337076607f41598d0b19ee013414d8d5b12d2343206cc03300da1ba400280d911860ecc1ca81e301c638320f1c1e30fbe00bc14d8fd3101a449417d41e38052038c00141dd86620cdc26282e51ab50366019806d0dd201f62ab87510ea6079a030c02900c235f46c8829d1a8501868bb829b053e351a029c0291b260a646ae4033800a00cc1fa833100c220f4681806100a60f8419883371c02106406c8e131a664cc412d8dca80c3070c681807300fa2b942dd85071c26018420c8e0080c336e470980291b160ca419b80611baa18241598e25029b0a6c5f24061802a00a46c583310962018203ec0291b16340c0178db90ea237bc02c805300fa1f84877880b1fa638940a68dd50bf207d4927414d80521d541948751066e3e4430482b10e3901866aa80eb00c2347c0218147804e023499e4033800a38040148d8b1b720ca41988557066e00cc0a9815b0562355470985b1053216945f18607098a389c0fd8da105ce0b045e3403380da0cc42a180330dc23c1c700806504e646d40708d1e80670cc441e80051c0200a46c58db90652155c19b80331baa051c70985b102d616947c882b31c4a0a6c24c8bfa828f00141988543107a00cc6ea8d6f1c0200a46c58db90652155c19b8161242e0ac46aa908d1c4a00dc14c81471bde00a46c581fb1b4248847e941478a3635bc03c8db906621d443a9833707b610ac2108e2705d2219443382c3212e426c56f8bcf17922f3452e92b30d8a4c6a019cd6f1c0200a46c58db906520cc419b83b5081617d4709842b02c2389c17482b11aaa0b0c14c8499179100262888c82800b01b4014875305c200142f785e90bd64c646c64005801201b40fc800505c2051c4678057057a00a40a68033114e22b48b0920103ba23446c941dd80ae00a43a984db0e8613a48c288d11b0500ce30c87510ea600cc31e414d85c207e40028009119e247c0f1814d05c207e400488cf0c3206f440581dd24b9078e00289c8829b00140a6814683bb01b40fc860b000a0b840048147119e0b1416482f10e961d443a981dd19260e84624834707362134427909b03c62d2c13582791736323410c869919d6210a0f1c2150cca518442141dd8c3200a43a5863f114e42c47b3869f0432381c6c78ceb005e073444780d90692452a0a6c7530e5632420a3c00905c2001403681f90c1600a43a88753028e363c6d383a10c32015c94a90b10f86229c36088d2828f0024170800500da00a43a887530c26053402b9295028e42c400188a707421b2498e87c30dce36320a6c1f91b3a038c00441478c264a5485888a70ea21d4c46980338d824c52004c01508ee0b84002806d03f2182c17880290e9633fc67b8d0919ea33a41d081bd0c321b242f788d3264e22a44538cfd21de202c85888b30c2a33bc03880330132023423880090002017c0e6888f19e60d2411284c51a1a07740f182490c3a091c8da827f029a1b9c1f98d070bb23fd40a3804719f518763a587531842302c3be869f0736497442686ef108507761a48009037a077416482830c3a1a94351461d8ca619448994471805233d430c88d3114e42c494a82bd09b634349098cf30742155c8d8815d0b6100ce0148cf50eae15842ab875119da00cc0e5888f1a0e089437384710d1911de00284768c2b)) (q (ReplayFast.packedGroup 6 0x479c29385ec8c17163c76946078f32495a2fac4bf0e8d17be334895e8b7b06cc2de45ed943a261c38289ee8bd71efc44f45e9870a0d6c869431b91be238c41287dd28d20c6c1cd45e586c602ca2a6c54d126a06c447945c38cd624a22dec9210cd623e22ddcd2f1a5116e6009802123e61fdc05945a391f2027c484454d83560694480452782ee1d441b390d28a2b004c01080af218e02ca065c0cb0a0f14f48d544db8ce61dbc190832d21e2155432e44cf8d621e52258c017001a02c223bc3e50e4911d622c854d097111c61c790a488d70e4c11f814f08824332230c2c50ee110861ac85831ed20f8c8464149894e052428a43f58e721cd402a43e39ff20b847d043e1870a52521eec3e50a250ef63db88bc87770edc22b43b38b0616ca19dc6b90d6a0152017c02f00ae341494a42ef8c4a1be402a42e39fa61bb4404925b0e6502060428081004d0b86046804300290b3e8528321031d0b262c08367211a3da497f90a50a86023400a42c58c5643c432a8058856319543168054853f39547a04297893a164c27a425d8e8a0f1439f4249808e0bb41ec86090b7d005600a90a6829700540a5423d802a26ba110c0152821001e00a800684330054a024215802a1ada0fcc015282d07d600a921883df00549af41e7802a4fd20f1c01527a1077600a93d8818f0054063414f802a4722060c0150181053600a8220828f005491a412f802a3fda096c0152205042e00a92f68203005433e40f3802a4bd203ec015021501de00a867880e700548c0406d802a1c3202ec01508c1016600a914280ab00542f24027802a009a019c241236500c602a80e9025e2392004c7c101790016036800500660024018805d0c7200a402c807706620cdc17283e300fa0a5c0398e0f081a3782039c29701e61d44080840d1b6a01cc6b54101852e1d446d78d6700e7017c90e8073052214e434a40f39b3a10346cc407d8c7200a41988543042200a419b83290566155c0b0908d00c229ac0d28ae280ef00a419b83290c1a18e42fa921705660eec198815b05ca01dc0b081e700c210045e58db11bee0b0c6b440778eaa1d4c3a087430b9214bc8b740738ea21d4c3e0827d236101760188009006618e40028029066220f402cc15b042100c60fd800500ee01cc0368033001200c402c86bb0b4600a403e8db11b0637d46fb8d4d00ba4caa03ec5eb0052476c45488a7101645843668cf519f24564678405980520cdc19482b100621d543a8871d052e179c01485610aae157403e80f31b6a33fc6f48dcf1aa2016441640f381e6038c67e40f381c633e46788cfb0532216203bc00900e601da03ecd7f1b02190c67a40778662055c41e407380da00140198009006207ec30640538ae6451a026c04107a500c619b8ae50a0a0cc431a84d705d20f743a8875304e209cc3e14009802a00c403e804d03860014014832906620cdc2ae80090b762b9403b86090566014c28a8be500c2012c0758027054a030c99e4053801201f40a74009809a04b4029855d0ac200a42ab8d8100e601f40798727001103ce00a804d025a014c2ae85610052155c6c08073006601f40e187570eaa364c31985e50bce03ca039c02909d213ac2768d9305c63582029c015000a00cc026803100fa070c01487570eaa0ca43a983370aba17bc03986091f22179415886110c6618fc28888a91016014c5f38be1039a07b401b8bc30e5a3572029c015006617bc002804d00fa1d543ab81c3006201cc30485e51f2218cc09680531ce236c414c8d4c80a7014c6e04073802a00cc2f78005009a04b4018807d0386076c01487570eaa0ca43a983370aba0acc03986050bca1844319863f0a22229c6418c9117ca45842cc81ed03ba11ac60e84eb06f20b3a039c029066e0ca400282b300fa01cc6dd814d1c6501ce00a8005006617bc026812d006201f40e1833103c60774030861723b6012c45488a7115a202c8b09201039611ac0808d191aca01cc075814682030a6c0808d7502a6342a0f1c029066e0ca400282b300fa2f92096c03100fa01340198005005236246db85ef025a37ac8ed88a9101645646a98f911c363f4c01781f8825b00a46c48005006201f402681c306520cdc2dd86090566078c5f2403180fa01340e18033000a00a40188d891ba207bc2dd812d0fc222a40fa84c51ada23940fcc1fb1a0107d60148d890bde4c4c70e412d8052362401d85ef21de202c0e6812d03c507be0148d89007617bc3aa87511bd621648ed829103c622a487783bd095a1c8c096c60303e900c603e804d0066001401881ef0bde04b46d78dc70c2e476c45488a7115a202c8b0920122b211ac0808d4b1ace054c67d412d83f236c430b85ef110a476c0968cf9114e351c0a9916110b907e62f787550ea615748be81fb042a22146fa81f9007617bc3aa875121de202c1de81cd095a0a4439186031be23e746f442158bde1d4467e8d0b10b2476c14888a921de09741de41f991524c4c46d8df683df00a42b085570aba35fc6c085ed0052190c0fd8cf4806301f40268033005207bc6bf802915ca13a40e185bb0bce07ec67a803103f216e445488ab21de44448b185270922000a0fcc0290d821a4c6c786130d861cc46c686031b2107be02681c30b7601f4019800500da07ec0f781f90d821a4c10a8ddb0d92373a10ac5e70076) (q (ReplayFast.packedGroup 6 0x4c19d43f580260fd2210c01308d50b1600982c487c7004c1f143978026108200ac013002900ae009802a84c7004c333414b8026052a078c01301e100b6009802c8443004c11040078026001a10cc01304310856009821483f3004c0fc41f5802607d20f7c01303dd079e00981e683c7004c0f1423d80261ce2063c013018d053e009814e8183004c060412f802604ba096c0130259042e009810a8203004c08040f3802603ca03ec01300f901de0098076828f004c0a3406d802601b202ec01300b90166009805880ab004c02a40278026009a02fc05f2489089e9b9855b220107460c481c78642150a0e2c58b28f103a62c1928e806f00dc07441c386fa42b20e0c087267d0616197876e815f1abc93a4013815e09f400940218ada47c49304013802628140db89b6802726dc009863c803715f49034013815e176400d85830b6214f429983f30b6a1ba4370802100d2004a0a6cfd91fe210347f4402182c6058464b40138b06004c010908d0bca218a057ca15015e16e450e40af830a053405785b903a206c448d83630c8618543e14185815e1b140c286a30c7a24041a9854d21fa070c34b81c0838702dc33981c185a2227c4ce41858b7202bc0a686c50bbe17440bb8363212a1a2c0c280bd036e02f44ce86691c6a1a7c86941858ba2177c34592bf030a19a44ee41858ba2178c38e9085031a17b20a6c0af0b72070c0a68185136e1e9c2f885d10bbe1a342f184c70e3a421485c85ec830b02bc0c2827e829b02bc2dc814d0f95061687e8662829b25ac0e88797038602bc13f85b90ba2177c346874d0026071400d85e30382008433587c321561d4c11e871d029a218c0e381851f7238c406e8ec304123fcc1cb8227130d071e2e885e30e3a3c140c2c1110bd905362e880af038607442f185b9038a008413f90ab0036004c3e18753047a1c740e385d902ee053433587970bbe1a3404c8185084a17442f181c50042006c0098753047a1c740d58951214a42dc131860d26d910961a381c11f721d747b081ab063619d414c90b7125d074605789b6838702bc13f90fd0a9902be2dc81c3073e074421280af0bc64d52057c357002600841ac80af0d7617442ef868d0ac2145405e4561913e168c2f88f088a2b177c2ec86bf0ba21a342de908103661972212d0fd03a3070c1ac87ce838716e42ef85d90ba21f7c2e181d104e21adc36690d30d7e001413b868d038624b44ab94431251070e2b08557002642942a181c323664dfc2d18d230cd617ba0e1c1c300260704010872f015e145424080c5084e10940aa82108d6f07440bc895083a309c40e845f18cd625aa0e8c1930b861f7c2dc85df0bb217442f185f103a202fc0d686b70fc21edc69e86cc8fc3177c2ec86bf017e06943f090d302ee197469b47e18aae1ac400246b7817e178c2e885df032617642f88e210d9a434c35f8a110d3a34e20e8c1d1035a25e20e8c1d10bbe17643db86bf034a23f40bb8f0721a507461d181a5035a23f405e817723860c2c08881d121a617b471f45c38fbe0e741c3838507061adc05e81ad0936255c496867d04ee170a35bc5e30ba2177c1c285d9070617c41c386b7073a1f7c2dc82770d1a1f844ab892d12521a7433590808fc3004c01087e112b619ac7a180d3113e02cc78447e1817e3d147a1869d0cd625c23efc79914421b3430a81770f9f25440d2891a898f0d7c0878515069d0f3e26383cf1a691e162c585be8eff176c34740ff8b920f52074c0e901fd1df6250883a89ab492430b84d521a91d2e1b38e788e930c143a144d389a60bb2293c17911ed0a5e28e829689b7103468b44338f3e10ca267c7ad09b50bbe0e382ee8593149c16443918722133a2c8c3810b2113762be84dc86331e9446342278456089a078c75101e1093618c824c8e8f1d3c9a3473982f24f5a398c35b0fc51cae1a48bf6822f0cd408b472386a24d82117c351045d1c3618693c283bb071c0ee46fd86b60e1c23046ef893e14b41ee44618f6211841d846e58f5a1fda366c1c5038e1d4c1c3833c8d930e4419e46c58f4e26da35dc79914411ade2ef85d9070e4662358c53d0b6117a629e85b68b7317a42dc89b68d3f198c4d8849b071e0e4c34f45b98b7206dc50246a585e60a0ca5546a38f0a06dc96e45e98b7200842f486a31c061eec8db835b0b1e3c449c046a38b7217a435185270d4a0e0c1c3836b0b1e0d6c2e885e3035a255c496894b0b2a1a743cf849b031a4ab4870865f0e4216fa352c39d01791a8e2f485b91c2a17a46f6469f937e25d44d8867d8b2a4d62332c3670b1e3e3a2dcc0210b0219941b385b923e61ee43fb934e8cf314c42d845b98b720e5433283670a4e074433c838f21e609fa33cc5b90c8706ac4a845b98b721ef44db45b9936e19941b385270b02177c2ec802122f617a41c18387244616e4a2286bf24ea4d3a0e8c5d10bc64afc0e845a38c86168a33ac99505e6261a339c9b112ea1a744df46718a6619d2332c91b036206944db89510bd305e43a885e88b731ee42dc46638cc624d40db89448cc706b40d589aa8cbb23f448a869d1249194e27f84aa8c87026c04e895e8c831234152463f8a7246aa31ec1b1123518ee3d9933e8c670d7412246218a6216da30ac1790c29187609184f48c2f1ebc96a46158ea60e4c869460d8bb2178c3a287410f12) (ReplayFast.packedGroup 6 0x9ec47d47e38f1a0e941d489e3124645ec1cb809912aa11640ba857b10d11ade41c85e5075e160435b878d113a1bfc464865f0b32069c1d283ab074e0ea425b887310f221ec2bd886f09ea05d422b81231ff224f23e7c5e5034e15c444f89de8bcb17444fd85e5123a1f3c2cc874f0f1a1efc3de8797034e05cc2ba857b0942235c4748a1f142e181c429897b04da25b23e7c7e30f1917963c687b702fe160c1cb8f1d01f2288c41c878d0bca069c3e785730e9a0f241d283ab075227244a9851f02ea17623e7c7ef0f190ebe3c681a7075e15cc3e787ef8f7a287a3e7c3af0ace16d21d7c3af0f1a1efc1e489c90932285a1d7c3c913920ebc2da45518f1a069c1d283ab074e3c741ac80f91ce612e4439887b0af613cc0ba872d12650ebe2db851b075e154230bc74d0e4e1a8a2a8c57f0f1a123c4f3942d0f9d0ebe2c1857f0fde17441d78599091e27421d7c82d024624740d383ab074a0ea43a7855110ee12e407d88390d461c9c3c681a7095a174430b83af131120e62e889fa905b17443f089fa8fdf05cc247890a8af70eac1d4874f0b32220a0d3c1a7137215ec4f887ef14451ff644f89e68fdf15f495046a387560e9c35147e38f6e288a2bdc78d0af617c637a89f08af715ec48e45e58ba216642ce890f072e250a2bdc7e30f1a1de44f885e50afa14e42d781730e9e0eac1d487970f7a1efc50f857b06a6211c47091ab0be11f8e3c685d11ff242dc09189f113f6265c85c85990bde1e5c3eb88eb23811f863a785990c791f7e2b886db88b21b6c25c4579874a0ea404e857908b11f3e247849913b1174629985d08ebb0e941d583a90aee1d722e8d1a30ba117962f289528e730e941d48577233a4a0a2e8c1a713721f3c8d583c90b6624740d28c170e7217449a989548ba31e649a985d08f9f069c3e78d25124e06949a989588f9f240c4e081a51c7a24da3c6c1a7137116ce2c087bd0b651d7633490628e7306949a9894c8c7b0eac1d3863c8e3b146c8d546fda7e2193a346c23f08fe2e7a2f6c797113d069e0d389df0d1a15fc2f691e3143d17b62bf85b50bda1a343d98a230a72146c4f881b10f3a15cc321891d21a22622370cca30d9b0e4c0f1468d8d1a43f40d383950362277c48e86c5a12a09fa346c1ab12a519d61ea84dc8c870e941d592610e0a45d20d3c1a70bdb06c42f644d58a3e27ea0d3c64314461a3448e867509aa4cfc0d389528d47128489344d589aa1ecc50b468d81d219d626a8a168c8714cc3a7851b08960e941d583a913f6166429c89f10ae2185c85b895302ea069c441891d10e64afc25b84b9131203e43828641a492287a30bc9f113f616643bc874f07920e941d583a707521d0c4cb872d09e621f40f98845097205cc6ef80f9123a447c431461587a60f4400682ae8bb33c6425c44d58c8613542b885810b6214e44f844d58cea05d426a859d0c861d3c1d283ab0752220c434864108b20264872861489ab19042ec8a1f0c821a34351861709aa288a30bc61714451aee37f874a8c2f0d9c1e483a50c2e1ebc97290168d47288c3468797250a197c96a86ff0c821a8c2c183a507560ea42b8845710da21dc25b86b78a3616ca351c4d513e11a7e1d283ab075215c428f84570db612da2ecc3a507521762320c67503260f24320468d8c2a19d60d8891d0c86254c164838f0d820e5413f864312a619ce87280a325fe4924333c1030441190e3218a1e8ba30e941d4893b127a23d424685d08cc714c433c85b70cbb16043e145d9868e15dc33487a70bb1195e2c183630f1a0b848464643868e15dc3d38642879314f41e44643874a0ea424986690bb3467495543c98bda06c42ec425387ca144c9c593e1094a129c36e825303de0f240a7463d894221f427a445fa50619bc46f886f08bd183637f87610cbe4e422ecc5d913721edc2f445d98c1a26e450f865d02e60d4c2ec86630a7a16dc8d585b10f2e1efc2a985550c7a190c2cc8a170cae274497991eb27de43f49f446638a6e27c22ecc5d912a519762ec8953072e247232bc3a50752124c2e8460da54a26e22ecc5d90b021ac22f7c3ab074e1cb427e45c587ca17149f745e58b3a288a2ecc53d0bde17642db87bf1371176650f85ef0a7a46ac2f2853d0b6214dc2db85530aaa159c2c186570b3a166c2ec860d0c87190c4f3460d8f6e18344d3464386a60e9450d84930c85195e3a68175074a0eac1d4888310d2195c0d28917092648ea32bc9cd12160d4c31e4643813a116a31ec74d07560ea42b9888311ae17c230ac1a7123918369f7878723d517c650b92ab13bd17be0d3853d0bdb16c42c1891c8bcb14f492f45e3888a04b22efc6692635176648187b7124d17463348c408b87475c2a845bd8dfe2272165c355230500be165802e89cb512c27287a90f46339a272d44b18e21e6c639407d8b1201f427244a187520eac42243c1878214ec2c281112186089c7c984a30942040405280810c8a10f22dcc6d3117e4aca2d1c07110bd15862c085be81df2ff465c870519b50056220858d029e03bc19883290a86005484640ef82ee03bc2b243e186b20f822a6cc45266e505228ac3671701004e1c3835b0b16004a0c7c363031d131e14190de84d30cac134446b8caa195a230d3df0399004e0098460884b004c37e42e180260b82040c01301010ac600982b08677)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc840c681b70ada0e941d489a30aea25f41a790d1013213541ec899e89ab12444cf43c98b12127c1e444a180963e4492a874a88db2474320846d137206744fd82970e9e069c2ca80f9123a04449a989f112a605d42bd446d836e069a176c2ed0e950a5e0ce8296884b026494c441f9f420e14872924905c2150a1e4c52d09c10e9e2c78424852f27ec51181a7035a0a5c4dc935312a50ba63b887950d5e1f2a14bc079036e06ac4fb8e3d128d067648e81a7033a0a5c17492490b260e941d583a701f2043408881030af2273425c887310f613d40918219035a24f2174c19d052e124492480f90222439404c841f13e10a5e2ec82e9052e069c2c985bd074a0ea40db899f09220f240ba846d0b561dd444b895d10d60d8c418845888db24dc3cb879b0f4a270499f89b28793164c3a684a10d46225c39385ab035a185a14bc1a705d21c2437a85d90b7a1d341e485bd13be164c38480990e9a0e941d583a70752124422c886910da21ac43d888310ee225c14b8175096e16ac09186ff0e0a1e5c7fc90e912610f262c98099074a0eac1d383a9139a124422c886910f6220c27a817502461352174c5d90bca043c0888079079227a44c189ad0aea1e5c3ce8a1305d2251c0ba859b08d90f26088810f0b5203e42de85930792187431ec1b7134518762c983a507560e9c25c887303e621ec44b89d70e4e185c24885aa8c2f1e5c3d4879b126e4d0c4e045a980f227544cf89cd0b5225fa2f2c10f022203e42ec874d00f217944ea89cd12fe164c2ba857b0f2e1e6c0ba89e7045a24f22f2c10f022203e42de8079074a0eac2f289e9130612e42ba870510ee1e5c46e80bd247a09ec4b345e58bca17be0d689528bcb04342e145d980f20e941d583a713c628342c9856b0bb203e408889f30972179443945d980f228342f787090bb117be03c8a0d0ad6164c24883a507560e9c1d4809908b221a42f2c87b09ea048c0db81ad137a3fe44aa45bd80f215b42bb89d48af301e42bc89e90ae227522d4c7a90ae9117e1d283a9126e24ac49e87a908bd15e62b4856b139911b603c89e908da260a1e4c175035e15e20cec3c9034e06b42d486f5034e06740db8936833b1bd403c83a7031a328c42a8323064202940838007004e49040ce807100ca1f142728ea101c640e22d4c1a70b7a16a44a08ca3036e170c4d145a9834e16f42f290d1194606dc2f785930aea11b438285a90d2a38222f7c97d0b8624c22f2c9550ba217660db89bc8ba3328c2e1c38503c516f60d681a68af3268c236897c8aeb15cc321446d8e9a0e941d583a90ae61c142e143c980f20f243cb90cf017a1e5c867859308da26e43d58a1688db1e5c94283a50dea492487280f908da15d42de85a91b9915d62d48dc88793112c1d283ab0aea0e5437a924901f2069c2c985790e9e17444f88569097207cc44b85ab09e60f222e8d24901f205d42dec9f10af70e941d583a90ad217622bcc013144515d603c8551140d13ce92490e525fe13ca2a8c1b7137113e6003924089e7029433343af875e20ea26acff912810f662d590f908b10f2649e8937236e126c4a643af8946053a174c0791f5109261b3858f0492182c0258fad07b218143a542af80d60abc8b641a780f2281a07dd24121ca4924170823e80f31e342e8807901f6069c4ff92a7121d069e17480fb00f217941d7878d034e0f24493858322f63c7404c80f90ffa107e1d283ab07521f7a1e4c78d254e1e341d7805d01f617940d383c9120e248c44f942d1216245c334869f0e0a482447f42e981f617940d383c90a360ba428f83b3120d0ba607d85e50ba20ecc48740fb834e17441e482e9138a135417485d10f1a01e44ff805d13fa069c2ba85e5075e0e941d583a9113e50b44e889f90cd2115c436882b10ee260407d84b885d31e3403c841f09f213cc2cd8551025626641c08123034e15d40b985e5060a39cc60f8323144e185c1744551834e15d40b9878d074a0eac1d384f50c7a21f43a681f3144e16f425b44f38b36069c2ba81730f1a0e941d583a700ba0ef439384f30d4621f43a681f30972482407d898a89f3069c1e4851f1391107e2f283c909f224ec20f851b0b6d13e60d380790bca0ebc3c6851f083e256402e8955113e50b449e894d0cd21a7c38292091261107e03c85e5075e1e340d38385083e227c95c89e7131a02742bc91ad049d107e3c681a7074e3fe4091857507920e941d583bd0d1a1c9c27c887d03e612e42f283af034e12b41e483a5074e16d47ff857f0302447c77440798f1a069c1d283ab0e9e20e42cc855102e615d42bd887300f2107c28f87e10d4612e425b81230e5a03e407d86ff1ff224cc6b88930883f16643a784a110fa1e341e4893b1ff2048c2f790b7132101e61e48193054a154441c81a70aea05cc2bd887310ca0ebc3c683a507560e9c28f841f0fc212e403c812301f203ec0b3830b131115462f2889f0f9e20e42cc85e5075e1e340d383c90d6e1f8c30e89c31216147c2c183970aa118763e788390b321e340d383c9074a0eac3ae81750fde21a4436887b10ee18742c183971e3a24ec07c882d8a3e12e230ec78d034e0f241d583a7120e23d428f861d1ff11fbe1d7878d074a0ea422b84590cd21fba3aec7cf107216643a783af0f1a0e941d4857b0eba21a422b84590fdf19bc04c917b122e) (ReplayFast.packedGroup 6 0x5fc1c28ff904f642e495c80b50c1a18f434a8ef90b6e038c0ad8e4c8dc31544370875d834a2c32370cccd074a01e47d080b90aa205fc370857519a632841888bac8dc33fe41c287b7077a48249aa90b90de218f42db93bd02b650241ab80b50c1a3be40718e4c8aa301e413883a500f215443ae83131562470c081917b257e1bd42bf91f508821ac42ba9339000a48dc8fc4551874a01e4370875d15620e9403c85e122f602648fa855119a633342ce8ca10cd2124c9ac8bac8ebb0e5c55846e1a54e2ac203ccc5f00f243f43ae44e18eba317a03ccc5f0362317c03c83a50dc22ac4270875d83562c32270c4e1216e4afc94f801523461e5c29c863d0eea36ac3c6875d05e630ba3c6c58305ba0d8c0a3908d002e199a3bac5730aee3252370c3a501d22ac2366c8c52325173e99c85a889ab1bfc25e40799756173c26a807918ba1e6463044d58b9e0e943e186cd113e1352366c5cf074a160c16e909506c6051c0c78c5f211a005c04c81ab0cce15422e7c6cd0b9e317a366c6cd18be06ac58686e109a91d765ba8be90eee2caa366c2dd18be06ac3668b0c874b33240d68b0d0e720e5487e83a48e731ce466444e186e6138239cc1b718bd1c8e1c981e305bb0d8c16e40878ea61df404343a598be0e9466446b790a61ad68ef88b68d3f1e5c34e81c2874b06cc1d28ab08943021421e43a5835a2c340d6869f09420e9400a84d4894312843e086a5861e42f2250c38524824ff409a84a10d4702a487644a1894213565d684d519411a7e3048b0c8c87435c93044218b1a1d4c21046418146154c110800701ed18f65fc87051969133e9548564874b50b426740159946163400a819f074a0b3a30ec5850c5605e43a984410d6a098c1e592808c2f06b4586460d8c1a027c04e8a428c1b2d3c04d8a988c130e142f281e28be31e5c3d280bc8bdf043c0b545e5821a029c38445d98eaa44b22e7c7a7199901e63ce87a7199d002e03c800a8b8f01e42e345c580f222822e0c0790fa516f625f883a8b534a1c92a910c88bb19a422e45978ae61c14a3e43138f6e227a188c69d0cd2124c46686d106260c44854457b84261c8a2bcc35126d515d6666879919a515465878b0b15f62b5c3cc857728fd138e88f87f510c513861b78bae8183030478b425da6fa097226ac77716c1133e3cd8cd2896718343af44a18f4a33321d8c3930ea205e41ad83b10f624d541329279268511c67d1833c88bf11c42a1813501810b8692482e121c9115e08c834f011a001a20fc11921820d3c08785530146001c2a1832b01ee08821f0c58f1e250eae1c2835b0f7a173c2d943a9870a1d441f0851521490e96052800686d74db423f9332867f0e3439e82e8834f18241e8407980f206cc0d3433b8b0e01b42e043298d52133a043c3cb079a0cec1d7927480f301e40438a06862f432c3524315893e11dc220910105c2453a043c91d010e287c0d68953083e1542176c36709424b94176860a858b050c87280a9814a02a401342978f0e0b1210ec5fd0bf61d2a0e3c3ef0a2506760c6832125d1021e0db856d07520eac3a6819d0b42071c10e88d7110605d4043836b0b121bd40c68297133e24dc1948ca30841087604385a70ada087437a818d02220cfc3af86ff23ce06dc4cf89a709c614844cd4297836e270210ec087036e0daa043c5a50b4e16842b6874d074a0eac1d4829708ae19a422f8087110621a422c809909c1021e04385a10b4e169422f856d08ae197c14b844b02ea0c5c26a8a2302ea0c5c2d3821d008e028c18a84f912810c562b685a7062a1d7c2d29261096626240878d4e89ab258c4b9892b0a3a38f44b2431782361bd40db895c810f16842d385a508be15b422b86690e9a146c1d283ab075215d404c845910d221bc44183170ebe1bfc87b8a23074a378c26a810f1a9212cc04389ea89ab13544f845758b42169c2d2845f0ada115c334829709c30d3c26a885512c627ac13d863c88bf15b422b865f052e112c3a683a507560ea446b88df110621bc0ba8459013221541a784e1043a15d422f89408aeb0e943ac89890e0a1a546ee421d90aa447410e44e193ea26342708972843b0d3c42a81750ada087422f892b126213861b1929709c1117e1c992e908bd087642a896312820d8c122924103120874086800689c30e941d5870524c245cc25e436b88be288c71e836b0b2e254a1b5c9b91c7a27c42b6874d074a0eac1d4895313be05d42c690d111063c744c4887309c1071e0ce836b038d117e4fd851d13e1071e4fd81c70a3a1e6c2d285f1036e268c4cf811b052e25720e3c9fb0a3a06dc0d68575038e24dc37a845e8aeb43b47cb81111345071e4fd851d014a02a400389f1038e0632270c0f90e0a12f222bc3a507560ea422b886f11be0c5c3b043e787ce040222fc9430a3a25021b5c79b0b2a15b43a6817707560ea41b586f5031a046c42a91e706420cfc19480990dfe4ba43af88d7110605d4996845e86d7067428d89f10a4617bc9a9813f25d20dac270857507ca06dc4cd45758f36165428b87270f0223a484d9261036e25f227ac08d02d24efc01e802689c34bac09f810f069e04140b4808d0102272226ad261131111b63c087830e4e1a5c2e243d98426070a14bc66f0e7100560618014833b067448e8297034e11b44fd879b0b2a06b44a9935325d2)) (q (ReplayFast.packedGroup 6 0x6162ac82970309123621c92e286771eb41949343016e18ac19d43b1876208fa1ddc48d07750a5e14b877083b30d9c2c7928b03b124160bc823f07264d0c05b937111e521461b9885092031f2448049038b1e43049378901a50a44ec96a4339888e0ce22dcc69d0b711f6e3ed824e91ff1ef494f48fda46e12aa410c49311f9009634e80248aef15dc334831101a647ba3f0ce190fc202f2192c5a30909087e192821f2701150604f866d0a82208247ed3590a8315048f745318a624f3a343c3650d0e17f42df48fba01a413c2098ea4915315dc454408f811e02ca47cc59f09c923364668ac28a9f153c27b48f795821e6c56148f596b23302479c62b04b923963a8858f25fe08f492448c593a630421bec37d1189236e565866f163123660f4821091a7301c9418b3091a328cc3348a36919f1e5c87d88538b3e214c48987ab19c523363cf8aba86c31d4431286f30aca0d840f783ed1415232e33691d8918f19bc67248c599c61e94673437d8f3e1e6c670430386fa1d3c18148c3813e027452448bfa85a2c7245ec6690cda2b3a45bd1bd0f1522cea2684849163027404f8a3a915b1e64488452d82f6526218ac52d06290c463cc83108ccf043433348a98f4e22a2158d2370561021e0bc80868bdf0c2c2f742a786ba0a9a162c13905890b2e1c082ca8efb1d543be467d8f3e19f242cc85926dd17c62c186b0884f1b042f842af884e0aba309c6131a590c6e1a1831a81e30d9c078468186ca1a042df48ab86de0dc456d471386de0dcc1b88adc86c30d840798712915319a4a4e48a798264a0c59a488f8cda1b42167cb6b0cd22dc204bd0a5065a025c167460b968a1ddc62941d983b20124022860a8c4b223c8f242b1a37a0ac22aec55d0c4914463138510914b0874327486d962e1e7c58e451790da145a451c43910b922860968170911f1d442c391208c4b1d4c2b243eb87d6189428b4887a23a3b5a442c5cd21b121b6252874089bf010401f84de90d31ec435f486787da188c24048658b923eaa2afc55f0abb1574a47833c90c3126c2488ba090bb14d41ee485b883a1044743485990b21eac3d48ce090b331ac3d28c7090a731cc3cf8c6a907b154c9b1483990261abc28280688cfb126c33e483586da0dbc5c148318936124454e481b89222a7a39ec73d05d5117622e8b1a9033313c04e8a868ffb124465847d38a6a1f4a3f7d06b1fda3f3c8368f5d114a3aba3f1c041009605a2364c75304361b220c8c363004e029c08681908fc303ec3e545f986c64232017c61f0bf200ba3e9c3e50fa5117622e8b088fbf126c40c47cf97b631c43828c568e6b1cd43b143c9a5f6472c1e44735a466479a153c333054d185e96d84db220e3ffa2f2c14f094e412c28940d19d5e3cec0688efc812f155404b45a1894a47aa21cc1430871122624d8bec814f028c053446d995e323c1db8cc284db3144625926117a104660d681b30c2e28d408c826d0f9d11763828ae2887304e401341198c2e1f3c08c827b0f2e06b491183ef96361e9458b4249963a1e6c58d418f8272040c0b541198f9e063c08c810f061604141a780a3106a009a0c7c1ad0f9e425430b86f50bca063c872824907c2489c0518b010dea06b458481ad162e49240818027035a0fbc56d44258a6a1f7a1f7d249020615ac24881ad163a165434e843311da23bc3ec888907de1b4c2d5914d0c72146c15280810871063e0d68617163606b484a861716021f3c37a81ad0c2e2c240d6861715c61f3c13d90950dea29d40d68617069a498446f886f162e0b449b286970c72063c2a485470b4211742128052831f185c3e781ad212a1bd453a846d04f6124458b926111c2222446f886f069a00848a6851b054a0f940c780990146116c22e83b5087e10e424486cf0101063e46c873527b60e1c3a9836302ee1c240c791530aa64fcc19e91510a2511b60d68617163606b484a8617160206b430b87e108da2b6a3f0c1ad163911b63e786f5035a185c58481ad0c2e2b8c30b849106fa11b23efc02701024b1a3e9d1dd02864e2a3e7c1ad036e185c579477f836e2bca236c59524c2008446b851b0a46425c23682a48eeb126c01046178c2e0b743aed2e906564bac09f80c30442199c1634739a5d20cac09f81070431185e9a991968c1b138403c87bd09e6154466444f389c209f403c860d25aa13842c791090dea430427986170e72227c89d473980f2183491146178c2e02f206fc28d01bd1be69c0808f067a0aa48a9874b0ce717343bf460d80f213843de84f30c2e332200fc01f01da4452279c0790b1e13843a883851e3a4bfc11ecec50479138627084f31755178e3dc8f1489e701e439c85e3059203ec872836702f216043a8920d09e614549c08e8328ce02442b2926f0d6212ac2ea92371415178e5d5867300f11356a139280871f13543a542c9871e0b222e0c01907e515d62e0881a83f3110437981f8844f4e8c9b982271d92178a053c0a7004d08c604f866d046115460d98ab085b70b6c37c945888bf0e3c16e845e874b432ca55407980f23342189c5cd10b501e603c875d0aa101e687e83a500f218342bf91ed0aa21d741d2860d0afe01e40bc83851ff24ff418981350aea141c00284412356159429c84ab0baa1d1e91b80688dc31a74109874711ad18362a886e10eba0e9403c87bf0aa2) (ReplayFast.packedGroup 6 0x7040098a9714a20ab43bb83b115550c0e0d990fd023e070471e8013122a24841d880790b260c0c248854e86072a84010942d1061070600980b50382248c0d98719152e2ab4156809f26a61dfc5528aa721fa29443bb8aab216e1eec49387431e1907060d981c1095224820e0c72b00261c640e08775216e0e142c98543024612441814775870a2a8c85b854310fe29c20e0c51d125229fc24890b703811cae1ca89208adf0bcc42844a9a6a62ac2181c51d0b56225443d909d0473249c56140138632004c2a2856f0ad22a0c5328a41055a4d4c1d891b7154a2ab425490fd04721cac85b8a72802706cc1818e3d00262a94156859307622aac4878a41004650b455340238936008a009c3031c7a2454009942d1241004e71e801300f224742a7c593063229ac0108ac08027004c49043038eea2ab41569353154a243c5209353154a0e142ca831914ca43f485b854314a229cc09191c10e5a23a447583030fae153a3bfd353154a243c9a98aa50f3643f4528477592424d4c48a8775216e4d4c8db8079070a2b0c87e811f0a86048c493909d10fa1f5c84d88eb24c21dfc53c477592424d4c55890b70b2624849a9892b21fa047c3ba892524c2235c84b890b2382292a492cabd0f3629623bac9250eea2b12495c92126a60e140bc83190ea2162c1ad90fd0b8611048668565001e12ac37d85db222924860db8a868eff2acc8e08ac4855b06cc0db8a808227044c04281708383164c0e082ac86330a444908318855b06dc1564319863206b43bf4929836606dc54549278e5a29da18cc29112420c62492c1b3157d248e0d98a408633130408787090132434449181ad052209c424a827d159a1ddc18c8afe92470a444908923035a4ab458d492385221304490d0fd023d247e18587fe923b126c55d42cf859e2d5248dd0fd15e5245e044816e922b243c558491396c214745ad4131808e48ca062c131018924161a790d11d06519c0a848d382b649023d2cabb0f4a2b02408c44126e51fde33b86468fe7100c81d47a99ef613c481646478c8e192c02a479f8b1e239c3a545178a2e144a3cdc5930936355c9f247238ea648a2377cb170f562bca35ad2ad08850c6610986b506311a9657987a916350d0e04c8342804b19ac1a88024835f1a9458b81af18d51a963d585d1835a2bca254c56f0ad22a9a24ac11f035a2b6a20fc56d063212548f842398ade15a452841c19aae470208fc1b703822de42e88b8b023e107c254411f836608e408f8a5684730e14185835502f21d4c85b823f04ca1ffc9ee833d14ae4d9c087834f109e08e48ff91fd28be0842304d1c116fd174686884a98366295a213cbbd0e5a2e0a144c69d07b108d64698bee83830a2408c81c1036e05e421387970ba21d4c1c980b7268618ac48284a906ae42dc9208811059a1e6c19e82350d42301a2e8c71b04f62f6a213c2890382109c3918912884f07044898289036e070408c860917be2f5497884270366297a244c72d1795109e84a811b1996425408d8bd117a6124428e85ab216e22549fc8bc085130704244828912261e5c0db859f0d4a2f643cf842717be03ec5ee42898382244c244879703821bbca168359217a0a243fb92490a2a055464044898382244c482891507261d4c0e081b702f203ec85b924127ba04d448b86f506b2099434a833d051e090c18985c30ba2043406c8709006a00f418784890fe5245e5ee8b270eee00545e849158dde241448a81c112251bee37d828e922b167c35283a90f81244e0d98a6a92231724882490584fa1bba244c49109111ed604e809b16511e6e2cf8427180510861ac888d08411c6e604879f18051bbe0e084a9836e2f6a144cc090f36301a143c2b7095213441434265847e0e4c9b88265211e4db20e0c1c104ee07040db828888670c344884289883e46520e0c433072607041aa830b216e4ae41d8823f27ba1ed42e1814b03a6020c38690bf042205c414493f128be409c29d871a838310cc0db81c10366167c71e8a8707264ab41af90b7120907060e084328993132441d4433836e06cc377811f08662b0a488c71728c608ec9e9490f8a3a2aa2219c11f070a4ae49a9860d0b261e5c1858355121e1eec21988ef1112170c089870d217e020c38b876702e2045c28d84410e321f7c2d5490f870a4ae42cf88a784fa1f0208fc3852572167c95690d1069e107c3e08fa123fe047a377c59f0dde13949568a868ddf2a1c639841f0b2a42dc95690d1156a167c3e2835f031a0d3c45384e1141e1d0c37788c50b56243607180db1d9e47fc7a448a786be4ba43ae832b0e191bbe44a8897212e426c8e088a718190aae1c282aa8cfb19ac33e443388662aea18ad32d000a0c5437743cb8f4630220f7c6ad08821df40f781010796508a1a1c3432855242e2198c3b23822aba484c03d239d241617487cb28ba2412450c1b3158121fe091872d238221fc84e41dd83ba486a427d0d1176e0d3a419c69723a9152e0bc8753072602dc9a1823f0a9649022cec59d02561cb458842a18a5e2282114c2830692213c1148833054108a63a6884d109e210c84d8228826f04dca3d4907869a1c142b98907093a147c93649078e0a4e6a0b6c7ad02d9216e008800d02a1152e132854a8f5b1eb442d88fa8f5b102c20b84191d150a5e75288c1080a3a520b6c16d1d45))) (q (q (ReplayFast.packedGroup 6 0xd241d38569163a165414a85ab0a360474187808904e205bc56d82c50a822c0214ac895212e495c1388ada851f06b457142638026110a0e3c7b10305008600982a5035a0c640e384970a4608dc009826316362b8c0108595117d098e18c81c7046e09b400985230ad22c6c58b8ae324c2107c33588df0a92151c4378053077603e47cf8b00838f06b411b826d249203e48728099038e004c13191b71601098e11b826d0a4615a41d38237002609c4131426d80261302131cb1d162e2b6c3598af884ab315c1db8c44846f06dc00985d0840f0cfc3e241ef828a42ea0f3c0131635071e2b5848b076e148c0e088970b5615242a386da838321ac0f98474833b0c5c08ac36d234104063358cb2810f021c3a981770a5e479c3b19451079a472c222848c819b0c1c46c40af88821892043c3670dc902161bf837b171d01f682c900d08aa3bca022cfaf05622e4a016c143038d004e0098045010e00b437a942d0b8602d403e808518ee02ba042c115078e02140278101087902be0438045005a43f400986f526a6070418c823f00fa02bc34680cd073e079a066c0b521263ba477d84eb1de101f601690fd008a50b413280130b86004404386f5016a08fc85b831911a614ec63b807d03ce0e7c591407d8d1a31dc11f83930ea605e418c934326da0e7c23e833d0cb60a3c2b285cd09961e2c30b81b3152500b602283930ea6004c0bc831904aa0a5443880cd033a162485b823f27fa21540f1908f26f6030c02391cd00fa156c131802d233d0336022839304aa21c414a831906d208fc06681e787264ba41c9875302f2490485b813504d904061038170815f02d48498efc810f021c022817900261df487f935507261d4c18c90b70b0a1c8c32d8265073e0cf2043c013002a05e418a80130b0a01141c9875302f20c642cf90ff010e1c8c3be84a303de0da418182e9015e1f2c05b86b90c3a442c3a28237027a471c0f340af8ea602bc13692810e760402181c58521fe14ec293827e83df011487f801303de09fa136d45d0486506a113c13d28e107be33f833a808b004c02281ef0dea4d4c2a841ef80260114270852f093e04fc0e392eb018604b40b480830e71011611381ef008a004c42a86f524de13a42cf87c5216e1d0c13681b7118a2432136c4e90e86167c3e281b7118a41b2113c04500261bd40db8c7283df0054022c1b303de206c0d981ef04da24845618227076223a484d80451141089e27487bb06b639cc493874320d907be0d98a4903660c0c1369197236e004c1d4849706ea0d2411390b70ada0e142c2859302f2249c2d2844103de12042e1854307b60f34091928109f6197c928887c844f05e40f7822687530c0c8cb801304da0c645358349075215b42488a930a7612cc1f388d68923164c29085ab112a0f9e84b83b1a38242dc53b43a9a36e2b02113c179152a11043be848107ce089a1bad3b7023d0c0e0d98ac283cf079c08a83cd28ea3e52113c53b044d09b6009859f04da0c0c93786f50d221f1c1ba83a9036e2cfa1d4c69106ea32ac2489065036e19bc6364375893641940db8375167619a45a1437589364194336849b20ca06dc3358c50860706cc87e811f216e09b405a84e915861d3c1818a9d148e295461d911306920dd448582130e5a0a0c47487cd0e86349a181cac304da43f408f90b7060629241a4854114ad0c0e08f8593147e293c538869d042600c40e1941f14fd09b600a81b304da164c490838521fa42dc8528a7b147a30ec52580b9051109b60d982bd002616140bc831921fa1df449083850b86003c00883cd051e09b43a8835b067a088c32c908884db2b0c55d8a49158219f452b41d19f0641542769036808b2a7c9418a4880630d042b74013802600c407d8e3d002a011453a84f30b2643f46618c9b03a223844448491174a16ac3bb891283a34a0c5ad4045802600c400a9241024608fc05c90b7072638f407d875302f20c6487e811f04ca13cc2c9851d008a07441ac942d067a0b349b6869704da1f7c010426d8a3a164c2b48caf092216ac44a889b10521f645b691d5111e0dd461d41d18a3a164c2b4859f05d21c9c84e887d0fae426c44c85ab036e124413640458a3a164c08f8123008a50b45dd88610041011608f83930b3e0ba4393909d10fa426c93081b7171900c60188303075201146618c9b0eee2d6a022c03121fa0c0c1d48013008a07441d8935309e50ec65908b9d174e4a0c46b90b7212e18220e8c1b7170d01166638b5f193e1ddc5d440318026064c18c859f0762165418190fd023e0ea425484f326a64bac09f86950f8a1d74008810d03a2011c022803d09ea146c01881b718e100c638280211eca3e348158fbd1d9a103c018454f8022043427a81d08953047c85b84a9092232bc93088d7212e470461344a98a3a16542b485ab0042225484b91c1187d0ea600983030a2a4bac87283670b1e4e04048924902064bfc3a881790632167c1d4821911ce1e7c0c3890125aa1b647d740c199464d3409a80c1000d0ec60098303036e0ec49a992eb2766314c5a28b8f0a2a1ddc63a43b18606004c27985930a3a43f408f83b119ce1ff401043b180260c0c87e81790ea249242c792ff21ca0d9c081938101220ea410c88e70cca09fa181c01500250ab60d88aa8838313841d88078802706cc87e83031246) (ReplayFast.packedGroup 6 0x3274336882083831e5c6578ce1288e2db20dfc79722f602640a38051024e33820dbc2910f7a06120d6c013023e01dc2cc81ad194e335c58a8bb5017a1a74249837f0f2e438413b8b62835b004c37a8bb300262c4c0098ca5002605d405e8797249203e487280990b321d3c094849d0ae2335495b882111d2197c0f981b7108904a60098cb8823f01dc2cc84e9023e328c84a8129023206b45a1889f0f2e18fc5c6821315ea02fc0e18697088217c42e741ad8f72433a094d095194616343bc8177025217c48d5889f0a721e5c2d487c3000a0a4c0d9412980262bbc5c48b3d02f6318c05f82130d3d047e0098291025206b46338583240e004c6338c5118b217c462384e3091e047a0d6d20d023104a603b81ad18e2439409494a5250904a604c85990f2e2bcc1bf8c6b171602fc95b88ef100a06640948c6b1716049e2f8807b817e1a7484c80bf06fe166495b869d11da23bc0e182a50fda20bc3ec8805037e085c24c80e504a21b4c0cc807b23f6049c2ba41ad802616643a78aef18ce31345c4817b18c605d41bf926f249206b43cb849318aa03e447488ef240a12742b881f3108e197c0dbc44d071d06b6009817b18c61e5c95b407780ee06b40c88ce721da163478e81030dea13a40bb8751236e06ca0c8c35903220e1c0e341ad802601dc0d68c6718ea4a7436241ad802601dc2c684e902ee1d441b381ad18d249bc7b49249014a040c2f181b38882159447e9338835b004c9518c648323004c9538cda830b1bd4911873082f7004c05e407780ee09f4009817b002606149068c68830b03a408c417b98ce03a463a4077852201dc0bd86f5032206140d68cc6830b004c37a81850e6232f20c8c0130dea0a440c88691035a337c58f8b71177e32cc672917b0cda02fc2f893a9223e0a941db8f2c835b004c34886f5254e2d8c6538b15176a2d9c34a80ef017e027c78293a91e7d064637a8291030a1cc40c141858f62240a0bdc27f00ef004c08d807702f6061466392a719750616009811b244e061465e417b8026046c62a8c592546316a03bc07702f6489c0c181858f7a488a0c1c01319b905ee09b92a719cd04de0098cda80ef01dc6388013026e2bbc9518af6826f492407c90e50132166c08c85f1054a147c9518c15171e02146298c6f025602fc2b88493076e06640e0880280ef004c08d8363052201dc6338c6d18a23da42f88493188e447c08fc7cf0d2a1c0a03bc11b21ca49242c78099014603e40818191023205042c78751093a13a40bb85f100ee0a94629848f076e147c2b884b910f221bc22c830703d610fc26782ea82333194009c1b70366046454381ad00262bca067d28110220f3400281e6818f05f406740b7818e1dec35e817a802702dc04b8012814f0c1c09b80a702824b6208cc277002602de08c81ad030a02dc37788cf023d046608c81c5255a07e208cc183030a04620fcc18303f107160e28183836e06140c185d083f3061405b83cb17b507160c288f882f705ec1344185835a08e40fc8233030a1e5c43682ab038908e60fc891f046507e60c2837d030a06b41f780b70f2e07e2119c185016e1c6c3cb81ad016e2b8c0fcd3a5023d06160c281ad03f202dc13a811f0d6907e60d680b715c609d408f4185a85a02dc0d68275023e09220c1c0b70f2e4ed408f40b78b3e02dc0c281830561072608181790432199c3ae809111cd06be31482ea830706bc3cb835b030a02dc0c18385035a21b20e2c1b3119906be0c280b706f9025e0d781030cce025c00b80a6835f0b740f1832b06c60624320908c812f04340818667029e025a0c2c27d030a05dc05b82910f2e167c272858f25aa4a1478a926f21ca180c39080910de5061605b8119030a09ec0d98a48830b06140d7835b0f2e39cc0d981ad044a02d42d380b7153e027c0e28443070a4d4ca048ab10e864ef44938f02838b0d6c0e48a38830b1e5c0d781c5236e4cec7168184835f02dc0d988f6823306cc08c41a9a5d61d7409f854e830b162c7d981f882332a1c3d18ac281e308e455840b781e21e5c2cf80b710b2061411981b30231061607880b7035d046655d87ab150d02de078875305221e5c1c3818502f208b49a180b70c56490411f82cd03520d6c3ff854b067a095c08c912f0d4106a60d987a4830b1e5c18b8185244613020c2c3870f2e0c5c0c2835b0ea60a4419384c10b1e4b54942908d21ca180c154833d0cb23e8c12c81a90de21bd4390432786b61e5c739431781e206b41f740f1a85a1e5c99f831706520a443cb881314564b54078926f25dd0c5e3cb81ad062d08061008c728633001c0cf4317a67e1a9218ac4a7114500963cc802486071e642bb42db8ae6131a100c4e9118905ee100817a822b0d0408a42b190a6504a042c371010906161938184851f12545bb426d81ea1bea131c589079108de0bc85e482f70ccc16d401f82f6007a0f3c179075d04762fb8460802706b400940818a361eb2009c23700261bd41314023810242bc01340218a5e05c2009c1ad00262b340098021035a2c22010c02104fa08da010c1ad00262c5c009823704da079c2b48021051e008c29a830f04e2063c56d82b115b1008e03c811d0b26008a0f3c28f03cd0ac665190ed014a1092147c23704fa004c14781ad162d0a5635d84ba851f06b424d8319002608dc010826d051e)) (q (ReplayFast.packedGroup 6 0x36a40288b3881fb008c04280fd0b060e5c9038c5681fb008c04290b7072e13a403b80fb04021d0c051849d00260a443ac84ad0d2a1c140bf81930372201c87780150be2138c81487050b060e5c13f91a30b6a146c3cb86e70dd241a4029803520fa03f47ce411f8f3a331207dc39701d318ec04b827e810b004c0428bb2814f004c6128777166d021600980770eb2008c14884e9014e0e5404284e50f8a42dc3a1807b28ee3ff41048ecf01c641b2042c0a7010a01dc011942f002649040918395052242dca3b8393069a1d648b2884d106e0ba4393888b1869029e08f8085802601dc3ac8009002601dc1a687590e9a008c14890b7017a03a43cb84210dea1a540778085012e2d8c348915d1c62235c94691ba810b004c05e8797184a1ddc04b8b3680ef01dc5dd8023010a0e5c85b807701f6049c5c58341177a2e0c5dc82f30f422142042c013176601de011808500ee04f485b80a7187e178401840a7810a029c673813d8046005401192490206049c872926f06ce1d442c184e902ee1e3428a9381033e02442b2879f0ce612aa03bc08500460e5c03b8c71024f1ee494f407780ee021208dc78d04fd029e0118085014e490411f86570172048c07d90b70bc230fc1b78115109a20a441b888b0e4e4db44198b6c814f03ec1cb8c708147025c01140858026008c051808519b6008c3a8858f249249bc87292ff014e1e5c08d40a78026008c1ca80e906820a4427480a7024e01eca3b9165109a425c0c1859924c5049e92480f921ca49bc1b3875106820a440bb838b027a4bb49fb806f0a2a19fca1988b90dfe4bbc7d1924b067a0bac14082f1024d029e009924901f249bc2c7839501d20d0414884e90d021bfc977819d249630d4872838b014d049e1d2916481d3004c3f040a3804603a4051411b83924b52074c01319b6025c00a924906ce163c9bf8119070a1eec64081550745028e0098023017a4b7c04280a2815b43941b3858f02ee1be2051c8e50011021600980fb19b501de011878d00460e5c13f405181f20a641a1818a8047008c03b80a3010a014458e8adb0f3a03a45848539023602b2074c05101462c742cc807700461e7404285830e261274382857324c2235c46e909710ee1e0c34b85f10b622be428d84b709760edc07c8b01271e218a051c08501d201440428077014614e408d83b30f2e2b6c056cacd0eee46ac58040a380a2008c042807709d22c5c4558adb16121e9c24e8da9014617c457c40a39612498446f882511ba21dc2b98705036a014c25b80f905320edc431822f160202b4566408580262c4c028c1ab0047014409391f50045014657981270b06481c62b80770046049c3ac82910f9e1a540748b8b017e13a4028874304023d1c0518f0b01c241a2028c023024e01dc0a0875905221f3c0748085093a166c2c180bf060e070c94f857302ea1d343cb86e724c2235c46e8801110621dc0cc843f024611bc1da80508387160c94f80bf0f2e1b9c93088d71002425c0e1832306423c9430541c3a4c2237443b8573093a0a443ac86950f9e42349bf80f91e7e3cdc25e844f189d050613c8022824f008c08fc27d0231028e8da80651d96038c834407b8026368a028c4bd05f212da011c023023e071403b8bb90dea2e9495391c301f22ef43cc849d00a6147c2f88b968047047c0118051162e01ec8bd8099254e1bd403b8b1d0b320504584407b962e425403b834d00f616644568b0080f74a9c58e405195e6008e08f81c50dea01dc0118cbf238603e424e807b0bda1c74029402380ee008c8e1810322f6026495386f50b36028c0548051028233143cc812682831c142b981c302822dba0e1c21328b5028e8e180f9254e1bd405f859b02ea0d340e381e70d3a22b43cc81c3169a0c741d640238dea42540118cbf00f7470c07c917b01320d6405f849d0e0a15cc65585f11912147c1db848f00a650e43cb88031ce60ddc61d4023828e01448bd80a3212a470c081810d01f2026495386f5017e166c1a681c703ce1a744568799213201ec611853d060a008a0f3d2a70dea33120e3c59b028232c433489070be20a920e2c1c5023609fa0e2c11f00ee09fc62b8c6b0383160c1b1908d01f242546278669120e17c462241418c0e1e64321411f80262c4c0098bb3002602f403b8759023e1bd43e5411f80ee004c1bd80bf0b3605d405e8797069a1d643a68c6519720024930838711ae238c400882906ee066461a8123060a0934424821304ee2d9203bc077023e48340a041bf802632da0dbc1ab163505060a08077963606ac03b414180ee05040d58ada835b004c5d941418b1e01dc08f81ad0b6a06ac9378341072a1e5c0188b09162e2ba424e93e511d223c40f987dd22ca0bc413f926f1612492407c83671ed2026484a81471602050403f88210ae205bc32f851b052906b603b811f03564a8c58e411f802632dc03bc11f04fa047c03b81ad03662eec0d681b7113e01dc08f81ad03662c6c08f879700ee06b40d990950b3202fc670828916d906ce2c68f1d020643b437a877909d205dc3a881b2836f06b403b801302f62ecc00990950f2e2c4c0098599017e33541448b64835b047c0d681b71776047c0d681b7163601dc08f81ad036e0d6405f81bf1ce63384a438c3e837f01dc08f81ad036e45ec04c86f50f2e06fc0e08cc116ba) (q (ReplayFast.packedGroup 6 0x33600980cd002a13cc06287c51c7a1e5c074869501de081ca3b80fd1d023fc420d8fe8819b004c00a84f3018a1f1471e87cb23621e5c0bb853502de063c0b88143028a0434088802728ee1a540778e8101ba03347708789059a4962062c01509e603a406292d5250a180c93790f521ca163c0bb817b027b433c78a851501220d82062d26f027a0bb4924810301d243941b3801509e6021471e92f325d604fc3e485150cfe50cc0548c3900e2031202cc0590b421c8209ec01509e614d4924813d002a13cc04490e525fe49240818425012214d42c7875102ee05bc286843a827b057ca424139827204f475d84171d5504f620e841920b504e675a90710836414a07ec01318862d1c5f18c8718364e0c07e412b8a5a02a2040c16d010204ac47d840f203104ae20d8e42823f004c08f412789be021c39a40cd80260e446328cdb19724e84066411f8d2a03bc7fd41158026321207dc103027205a2004c013001103a613b809681bf2e445b98b7d05b62e62066c5731b55025e04b80cb8b06005490584f2816f315c63882db1821025e00980971045005608f801521fa004c05b92bf104502de00a8271002a02dc5ed90fd01f502de05b8797253e03a2060c0c101961e9c3ce8ce2819731ac3cc8c728183338467387a118e102de08f801504e6005405b80c1019643f406640cb8182032c3ac87c3016e03a46358c1118e64704474909b2906227c62740cb818202dc07480cb01be30fc0188ce681bf005416480cd83562c740188ae88197030405b80e9002a091c1008c71182231cc164926f050616648e08af318ae1674475812b093a1f5c27e84f70a3e14a2060c0e90b06481c07492a3016e005406580cd0356037c6158b0905e6117c0608b5b0146326a06fd26111c61f7487e811515d1033607480b72546032c3a68583002a05dc62b849d0ae6498446b891b100230440ba859b06ee220c05c843f0e15032e00a8c71035643f458d40b781d2160c00a90b7071202dc06680cb0eb21f0c06f81ab163a2c242cc837324c236a446b82f1212e1e0c3c081e904d61a5c39382e704d2227c191937e81bf03a405b80cd01961d6434a87c30f9e31ac62b81c1168219ac842889f0d2103362c180de819702dc07490b7002a033458d90e504d6032a066c1ab016e03a42c180cd01bf49bc29c87c30b5d033605b801501d231c4639875106ce492487280f902060334065c1d90195033685b8af318ae12742cd81750712160c2748177043642542ec8c4f095615c406688730be209544168c44819b1d3c441843f0ac9032e00a84e90d360c1c06580a900fe49a40f880df0199032e00a869b06ce1d441c4858309d205dc10f93810bb202449f540b781d2049c0a390b7016e06ac58b40b781d204f40a392a30d2a02dc85b818503562c2438290b70cd6005406586911be62c020c2c1ab1599051e074812701d242dc579859b02ea04f43a687530b060054274817718ae12742b9926111ae220c21f85650d3607a4183850b095504f607492a3216e06dc09e414181c63fa209ec0e9254631c2093c539234502de00a84e902ee0d8c0a382dd0d92006405b40ad8c6e1f04056924881d303a408fc271002903f61a6839b01fa36aa08dc013186903f62a2822881d3004c08c8015035652b2051c66f013e0c6c941407780262d92012c7cb02f5008e0098b12802b008c03b92bf16f201dc95f8023002a0e5c95380a315c6302401291f51805009637a8bf50ae602fc188802517de425459840a380ee005495392bf0046302460380a3241a01dc44e88c90dea0e5c95f81b32275028e03b92bf002a1ef484a83e10309005603b92bf004603f485b80e902361d64051930d1812166424492630f1a23a484d80150469046e03b80fd00464afc6038127023503f603b92bf0046028c07dc1ab15c5028e03b8023257e2f6a047d3fb0ebd01de0098bb3004601dc0478759014603ec1c28053114e4ae207dc013004601dc85b80a3011e1d6427280fb21a2025c5b28777194903ee009875909ca2f1c600947717ae0d1c42840a3811e1d640118077216e490411f93dd01fa0d6437a84210146043c1a7830b08ae47fc8d9884f01f651b2051d42d0dea025c1168797014503f603b8393047e4904047875909d205dc07e835f21a20d3c9b3845723660994174825d04de42fa07ec01300462ff2047c0130046023a07dd0a128be47f203bc0130046021407d875900ee09f400440fb8026023e02992ad19b50216009882280ef004c0118077010a1bd465c40858026014c1af808503560634582408580264e4a03bc02309d212b403b808500a6043c0df8905023217bc185853f0112059a042c0770046023c04240a380261d6459680ef17f6084c3bb9457286a2faa047c759095a05dc029835f021e0a141e283011402176c7d1834e810b008c0c88177010a01441af810f078a0c047d890d1069e074c04740858026319c9568bd680ef06fc13b811880a7004c5fe405180260b5a011c02300a202148d185391749008e04285e10046021403b80a301f6014485b805281f70e5c31d827e80a7498446b8bbd27f22e0a028c02300ee021407d80fd00a2047c2c18052823f1e5c85c811e80a742dc2d88539198a00c4615405180ee03f40518023010a42dc2f0849d0b0616c428d805324c2237c412836f0ff6) (ReplayFast.packedGroup 6 0x164367823926fe1a8c038806880b315f493a823922f601649c0423995b608ce0d28a56845f212c014c39d045219ac3ac827704fa09c40148691045e08cc8bd82350926471211acad3034a293a119c02904ee1d6405a8583002a482c03c422f8f6e19ac3ac80f5a6a642dc4578079084e00d2030c5c928a900a63db839d0f2e1d64114827704e208bc014856305aa01a493a8071018d00a63ac857f088246ac1cf87b707420e7413b827d04e203d419b87550eae00a4323823300d2108c237910d10ea4ce415983e300c22de2119c02921c646f4349928122de084207ac57f0cf211042b2823321c648dc39784ab1f4e03d419e4233888246ac2bf806924ea01c4211846f221a0c4c28181a0845f11048d5857f06a219ac0028b97174a12642b9909f0d2e01a493a8071018e159483f85d5219a1b3a063c179018d08b62bf9280845309f41388bb8843f026c52b421b962e2c6c3348b0082030b3c10d866d0201086e4638cac842f28fc3358aa0840f22f4563866b160507e646d8afe83ef291c4658a9c83e70e840bd41f1855243d423841e9a6a6073a0f3ce4b01c23a9a0e7c01509e507161c993c502f506e61788119038a06e40d58095000e0d3c0118015021e434427992eb027e47fc0b341c58232071401081c9836203f20e2c2f1038a071e1428015021e0d7c9b392ad09e63ec4501814505d607dc0b341c5a16e28c20e1c3472485000616086ed05c61ccc00084e681df1d2c1b3909121c9004e00980ee8383004c70c41bf80262d8a0dcc01328ed06de0098ab8836b004c65241b3802630da0cec01315f906660098ae08323004c626418f80262cb20c5c01317e506260098bd6830b004c5ff417580262b220b6c01316a105ae0098b3c82c7004c522415580262a6a0a6c01314cd051e0098cd48283004c58a413d802632a209cc01316d104c628b86ad271502360469480825f160c86080508257005c22483ce822f3e9c3ca40cd8fb6165a062c013171206c452940bd80d60fca04ac013156e06c46324007802609dc0628279002609dc0748a31248204d485b823f0ea605e4066835d061a02f43e58433022e1c543b387650e1e239c13584ab012a11f49ee8339000e4db404190a105de1c3208bc433047e0d740e7830d05b242fc159939d232613e412280950ed2045a093c0130545047e009831e8223004c13340fd80262ada066c01301d228c471e80c584f2386205bc47b20fd028e46b93f91495021e00980868123004c6008cdf24c232f2043cb2d16ce49845ab4073816e2f6a02ac25f188a2d2463c80a3191d014600a84f325960086010820d00420054279805100aa01cc04380130d2a03bc04884e51d9a004c07786950255024600983df28ee082c00980ef0d2a0332039c05100421ba43e5405580aa0084326817a80ab0144010864d0f95014601080e9002a13cc0bb858f21ca0874937805100aa4b5497790f5027a229202ac0510042087487280e9002a13cc3c580550e961b8c3e488a521ba38f42e9913d271d0166048848480ab0084028926f25de1ba44524051a4de008410e83670b1e0054279853500a24b5497790f500b1014600a84f30a6a008410e80510f921b8c32288b90e96015425286f123d5014600a84f30a6a49249378021043a439407480510e9601cc0aa83eb018a1d2c233812e818b1d2c1b3858f0a2a1b5c4594073802a13cc29a924902064bfc872816f084a0b1417080910dae1212028c53521ea1c841fa85a0804300841048051002a13cc03980878222479c42a852f0ec6047c0984073802601cc062869501de051c0098087018a014434a80ef02723212043c0e9004201cc00a84f31c7a05ec0b18839258a204c35793c50a0a0c84846818927524fca039c051018a005427987cb0f8a01cc8f388550ec6021c09840738026005427980c50f8a38f43cb805100420bc4074869501de0c1c07e80730271047e65181691f2e029421c407381d2031401082f1002a13cc3e28e3d0f96058c0398f9704e650f2039c0130f2e04640d58ac9162a028c57e4051818a0054279853500a2044424f826323d5014604480c500a201cc272801301de1a540a04073802a13cc0288e3d02f64b1408f4051818a03a400a84f302ee46c43e5808900a2479c42a876307820f1ca1d913480a3031401082f1002a13cc3e2853500e61f2c02881270722143c21d4127802a13cc3e28e3d0f96047e35787d280a3004c00a84f31c7a1e5c29a816901f2047c02881ab162a2c1416d8ae6823f004c5eb8c5518ce0b6c6074073860e008600980c5002a13cc0108073024e053408f8084829b1624088849f10aa14bc26f8735031e05ac0a180a8824f0224039c021018a005427980730a5e049a08fce3d25e61394a3b811e824f004c0778695024e051e27281419d9a04ae071906a824f004c077869507be51dc066c1411d0101ce009801509e605bc09f88228043031400a84f30f961f14010808900e6162424f852f024d01ce00980c5002a13cc3e28e3d004202243cb80e90d2a03bc039833f28ee03f47f88fef082e3fa2039c0c5002a13cc3e28e3d00420224074816102b601cc02083d30b1a3e5c232807f025501ce009815b01de1a543e287cb0f2e080c0399477029a03f2039d2b527b61cf414686d90d52183c0394021802a13cc06681110041))))) (q (q (q (ReplayFast.packedGroup 6 0x5e43a88007070a1ec403d8743024604e42a181e3217e1d9c38b887511ce00d4220866d0279048e00386c102f61e5c34e859900ee507c1ec4115a55a047a02ad2ad00aa047a067c3b700b9033687580508157069407e405980b21cbc0679274814311043a882d90d120d943979281015644d411a405d80ba099c622405d822a017464480a123ea2a4a050c05d1912028413d8b48814301746448115014217ac63c40a1819a323c08a805d19121efc0d28af9070a47b42be8c7f01424ae45f240cd80ba3224906811480bb045402e8c8f07560a9202ec05d192204543cc82a503d23fe45498123216e4d4c60e8c830b321cb48e088e911d6426c3eb85df18f246ac28d853909ee127463f405d822a099c62292a71526017464787b704d22d2404d8273191219ac85c920918fe03345f2427384ce1532134c26704ee3112133c115072a06c40978a9284c7230c531426191862a5c04d8b4c84bf0f5488d83d282c709dc0b141dda1fa0a3a0dbc1d503b902e605c845d0026301c12f863d002a06da12fd20b0b0606de0d28a6a817343f40098c0716f206dc9a9863d01722fbc2838be50bd6300c24c84410afe3fe409a935316f242dc0bc889f0f2e1edc0028c090e86159434e8489095648dc83340b9836e004c6038fa101722fd412f8be5050209dc598425f8a7a305c6928c0306223022129c7bf0bd106de0db805114d506de0d887ce8323300c6708705197d05ae0b581b1149100fe0c88137028e09f401f8a308323051c13e802109c2005404a4155832206c40aa4141836e06940a0416d80b642c4083413f918604fc0b641c78602071a127ce3d146108de131827304d209d474b41c199c6478461d41a98e3e2b020c5c5cd123105a60b4818e830b01dc335814682d306143358c0282bf15fc91441498d2206fc7f2413f813e026c0aa406d80da03e2098c75104cd042e07c8674820f186c91841058d3a3bda07cc4dd0096428a079c57d2241000630f800081bf469c2da40c9957606c463540c3891e126465540738cd61e643708760807f4ab40284021a6a600fc299802126a600fc2998e3d038201cc974832106564bac082814b0572074c0a74055a6a60152039d2e906420cac975803f0a5e01cc34a81050e1a053a039c17925d20cc419692eb26a600fc299807307da13fc23f904b0eda4e5c079802080e701cc9748321027e14642a9855b094a120435586ad021609848784073a5e638f401f852f0a664d4c61c944900ab4ab404a403f827e052485b8e3d00360154906803f28922a4202ac1491c7a4d4c0c5403f80e6030c0a4801b007e4ecc09f90b725d64ba41968321035238f40839353152204c41f687410dd60152039d2e906564bac09f807280ab16dc3cb920d235642dc07c814b00aa05bc17880c901be06c45378a9514c21fec54740c98416020202ac08d02be080c2db87970d8e032402a848f03622a7a064c00321263bc47718ef91a263b72061c1491c7a04fc9a9866304a6188201fc13f25d64ba4195803f00e705a4163824e807f052497580c9018606a48d5810726a604b401f853100e6053c0218293188901ce0a490b726a64bac0a5813f007e05bc17880c3019204b407c92e90662004411b85b70b021e5c039403f82924bac06180c9025a052c9748331035238f48d590b7020e04fc9a9808d02be00fc11b814f2576160418a8c390f9e0a2412f8293989e206412a848f1dc50a267f480e11dc105269a981490041093e041814e8043008404a4149829204fc975814b02d10526975810526a6053c01e834f0129041e71e813f0fc604fc97580c3029e129c18a851307da4bcc0a4927b0292041c442927082e70d2c0b982130136210c3fc824e8503027c33788270af509d613984011d6109ce1318269082e0ffc74c4269883610643f942678ea603040024263852e230420e8407205d0976425867924e1096627584ed1f11095e19093c684731604343401d8472185c26d801c849b3f5c7f284511dbd092683f85d48473185c11c840f07ee3a6211cce8b0806400a11ad25507a642d43c242338aaa16d2117c5550b6108060238066833323141008c60831716dc32e85b082eb300c0c28579031505360a681a50331058e0ba81a502c508a601181e901f9087e87e811e833b06740d2815481eb1b5498d402984e206b413880f500520eac56d4029805209c45dd40f5805209c45dd87bd113e232444e860304ee09f4138868f046616cc22385db0b0223243de835b0ea205dc8bd937f22e21594741865308d501662bf84d5250d00a61388277164a08a413880590f3200a49538bbc805309c413e8277045200a402c8799045e19ac10f90b901ea20ac56e81a514b503d611980f4845f19ac3ac8fa103d20e149fe889f0d2202d45de91490ee211fc40e821f1db23bbc77a84990a5103d656a8a29019a2b4202cc029045219ac3ac827704fa09c402c81e9113e1a4405a8f091162026c527405980524a7c014822904ee09f4138889f00b1033e7648f1b0e49016633587590d2202d478488b1046900a6138827d04521e5c3db802906a219ac3ac827700b21a5c87182d101aa2e8c29b91ab088244aca1180050be90166138827d04521e5c1ce87b7073e00a4335875904ee08bc02c8ff91f42033c34880f4819f15f429b80691da2018406740598afa) (ReplayFast.packedGroup 6 0x4fc1068ef11c8e017477142b384160d342ff864b0557083417e4285834a00d20d1c45504562d4a0c8c7c304ee036208ec20b069a18042ff85fb0bfa192432582ab0322300c09e87c306aa0acc1428885028e000c1168fe91faa3fac65580cf050e04720c8c649028e192c3cb800504160d342ff85fb0bfa06442d6822d1b663f5465580cf041a0d9c05b842903463ca418e853916110646324820b069a17f414881470b6247a47f4858103210bf67ea8fe100ba39f2155c649069a18042ff85fd0c96083417e814705561e5c00285ad00060a6c70582371d5602dc06b8f3685fb19240fe820d028e192c3cb800504160d3430085ff0bf617f42f38c03027a1f0c13b835504e20bf415981a1110a0cd41b885ad000609341b681cd016e10a4404829f06de42c402f92531cd10dc66018147235632ac2d891e905a6160c47a8e611186033c77142ab828e46ac6558291000616c48f4829b0532160c80982ab1eb22524067885f00422c1a15cc2b91d510d967ea8fdb041a0d921b7cfbf1f963dac7e682c31f1500067948f271e6e000479c436d8c020d3410585ff0bfa192c1b68815101608341b4436d84160d342ff864b041a0ce41b6836686730ce473a436d86c6018c74a903300ae494c30d929506163c7c15e836d1eed018e1b18063112220fc8c682bd06164dec2848e6904523dc21b6c50926f50c46188901686d3000c12682371fa60d9e7ea8fdb06cb08a473e4185830a04da0d1cfa1047e068c2b087c286c70d8c8058e8704e63ffa1b1c36300ba08a481643639d2a07e4751435f86be403a19ccfc104523f0a15cc339202100de25a803685530aa415c43619d560174829435fa06208a4753434f8f5e3c8a08ec6ed02390d36324864b069e0d2c2ff8649069e0d340a3434f8c960a4a1a6c5fb04590d2e14a8caa86870d0c0e982651d190d0e802828f1d350d060d9831b0f2241ba19fcf551eb23d5c3658f5c8677397412c8e58867308a41479032866f3acc132903c866308a47bb42d98afe0b6494385a900c200341f98068846f08dc81a8eab0452404a196c53303dd0ca682c828f1d710c9e14482a31d4d0c8e147905c863f033c580431d832a3db218dc28f0502406a17fc1710fea0202126c003210e00ec7434237846e401c1328e8e846f0a3c17f42178dd20452062c24d046e03120fbc1f7149219b410b42c7858e1dc218bd0512062135c7bf4315862a407c82b828f1d6d0c5618a901705023a4a18ac16b00ba3aba17ec2fd06aa0a144e7827d21ba0c060fe8590838f0c542998145060242dc0e382a486030c046b181fb02dd0c560e380fd034a4bcc0114313800e04da188ceaf045240e205bc071016d026e04d82130d6d0146004805083a307443d484ef09d63dda176cee904d23bca0d5cee31de60a5c778415582aa06ac176430d9d22074c74f430ba02a40dc1148eac85ff3a740e98eaa85f303a402882f3a1a20022177c2ef1e363c3a177c7251daa120a173c42b05cd06660cc81b101e10bb60d88a3285d349d41648f9885cf2b9417542e38a0a1e5216ec395036204bc52442db9d76416c132904485b3438c39742d7834a2a7a16ac29516010b3e1e282ff27390b363168ed0859317fc3c542c791e61dba162c7b30bd10aa60d282a8829f06c40a742c1829e06ac51642b9950206ac51742a5a6020a92158c7cf03561172155c2ab0562404c0fc90528563092c0e9901c855740fc803816b20690aa60d88aec854b28d40d88af280bb104c02e42a3882a017214bc41100b90a56247805c8527126402e428f881e0172144c40d00b90a1e1dc805c8503106402e427b8a3e017213ac40900b909ce203805c84d3101402e42658806017212cc40100b9092e1ff805c84530ff402e420787f601720fcc3f900b9074e1fb805c838b107402e41b388360172093c41700b900fe093803e83431b7445b40a7885e029a066d35d0199058e0b18a30820f0e54028405b80b6041a09ec13d0cf5067602d8107102e22d4125861b0ca21a9a063c0c7034105fe3d9877282d7102c02e4155950a0694578414f95d6069453f414b836206ac4688a2c824f09647c384f120e5029e29c8790807f3de481d84ef208d00d610381f8802b029c0d9400980ee06d4093803500120054003834f029600a401f86c10d22124c3368247017e4ea479a414b821e4d6c2b3834f013219bc139879721d200a437f8c28824f00d4004811382fe08a201ac009010a00560038015004201e2004c00902d600245188035000e002409381550eee1e5c0038a31038a1392004c00700ee00240ce802902821ddc3cb817b06161b0413a803e80130c2c03b827b0052091c185838506aa50240bc8269016a001c31b80090112490411f8265026a053c19e814b03a60a1c089426980ee001c061830d04d209ee360803f036a09d608f835528121e5c139c777005109a602e813f016a05540dc848f1db9030e02e813f016a1a440df80c31de909768d2825c84cf46cc0749192816f189c05b83f284c71ed41314081810210f402e4215a09602dc2ea4045808a08547d7423788a629b209ec581000d04e6302916e82471e5c0bd4115887608dc02e40c5849a3b6c2278edc803b10dc00e805c800f045485b80070052001c08a92ad006b43f40624007a55a025402a8759007e1b040bd860d022a)) (q (ReplayFast.packedGroup 6 0x2c60ca831f1611025617c809480c7088c9b88d8480bf00043c540578f6e4f9a028c53d0a7230ca021c34306bd00ee0bd865501d201442e9869104e221a201cc01d09a6045201bc293069500d614281f6805f04bc09e40018c020d340018001041617fc2fd85fd0c92192c2e48035005e05ea01acfe5201e418401d820d03fa0d7c7538fc907b601746908316805f17ec2ff822d000217f47918601069a000c105864b0bce00bc6da8db31fd23f541b2803b041a07f417e8e7d1f7e10a402b8f6d006e3d3401a88092162017c7f591370a0a01c40c5937b26663ca415e85d7071a326417281e108f20ccc26182c7017e117201acdb31b6a072c8af8edd044a010c05a9467236602cc2c1885f08924b5a017c5fb0bfe08b400085fd0c020d3400185e7041a07f4126802f03963f4c8af8ef9044a4a7c05a402f8c020d342ff85fb045a000410585fd0c96202440690b1224a00bc8e98eaf062a0c447e7842924a63e148369139226e0e5400b800d00e204bc05880d0805f203489285ff0bfa18041a68003005e404c14d839905f500be40490b1101a17fc300834d0006000410585fd0c961734017829105360a6411b8eab06c23f2c7ac925320d244dc282937b0032003464c853922d604bc090402fa24a17ec2ff822d000217f4791834d0c9600bc3ad823706c23f2c2148f81057e0bda017d0b908d90006300834d0c96082c2ff85fd00020f6c017820d06d22024858806303fa0ce2017c00107b6192c2ff834d04160d92000c64b0bfa17ec2ff834d04161e5c0028001005e16b43008003023a08b408087b7069e192401c8db31fd23f6c21480b70d1a3db47948195006a14cc29c812f085a058a01cc64b0bfa17ec2ff834d04161e5c0028001005e16b43008003023a08b408087b7069e19240a081691ffe40d401d8fd3101a1fc429c812f260200e40ab9241056200d47308148807340d415b8f4f0f9e06c401c4169816e168c23f832f05c5050632585fd0bf617fc1a6820b0f2e0014000802f0b5a1804001811d045a04043db834f0c9208fc0a08f371e5e14cc29c812f10be0ac498084b1273a18cc01a4141800200bc080823f0c9617f42fd85ff069a082c3cb80050b5a1804001811d045a1edc1a78649041a050406b84290bf617f47558e69032a00d42998539025e058e0b3885f056212c40a4c2a703ad050606b8e94823b03547f29061023a40c405b8f3501ae14cc2168ea6823b403c01d8fd3101242c41ed835f03fe3f24448815b1efd025e3348c70805f040400085fd0bf6082c1a686010bfe192432585e7045a0d3c0178097201647a408e8cab019e32fa08ec003044a480c407885710123f84829829b007641446fd81bb023a0efc65780b90cc21c041ae82cf0b8a07f41358c271f8a077c5d1411d8cd211b204bc02f0f6e47a404b811d0c1a04f601082a4823b09ec1568c56805f08b43db834f23d200bc655811d025e02d44618ef51df23b8c25788f4823b32ac828900b019e23d2017c12f000602d40178b53041a0bf409e811d1de104f611591f704c1047677a866b066900be3c788c3018a3bd4334833480030404325820b069a18042ff85fd0b9200bc001811d070e08340fe802906c61a3401180bf02de1314768879509d211fc000411d83720aaa082c0bf004500be08087790c96082c1a686010bfe17ec3248003020a1f2c10e81b91fca3f541b2820d03fa10a473e8fbf1eda00bc7f3819d1e52093c2d1402f8f0e1af47f5827f044a00ba082c20d02021ec41a6820b0bfe17ec324864b020a0d9c13b868d0292008c94081a50b1a03f2082c601069a17fc126810502020e1c3d88395000619243258797000a17ec2fe85cb0bce0474705823708523e0409e829105323d6413b8271073e06fc00f883d08e6110441d8186827b0734406912522720bd47e582c315ca1414834411d820a04041c387b10c020d340018649028e1e5c10585ff0bf617f414d8277005206fc0b484732502514c2c681e301fa058c04d8140820b0e54300834d0006082c2ff85fb0bfa192c2e48fe5023a403a080c5fb069a04042e4864b020a0e541058fe50bfe403c30080030bfa0476830829b00763f4c4069125041a07f47538fc90452017489c8316820b0404105834d0c0217fc2fd85fd0c921f243e1813d043a08e40018fe520c208b414d80b504c63bd2080c20b069a18042ff85fb0bfa1924325811d0322000c1aa822d02021f0c09e821d047202d408281a105360c720d0cfd503463b72082d01303463be2080c39f0bf617fc32586490bfa06441a68355045a16b408e8797000a18e42b087c304ee04040d0836d020a470c021823c86db19242fd85fd0c960d340c883550ac217fc116811d0202068405a8104834317ec2fe864b0c920d340c883550ac217fc11681010f860474106802904e21a740d080dd1d5104163e182710052068408243558bfa17ec3e087c9043a0d6c07e85bf0b0e14fc0108110863b2cc43368bee856709fc87e82a4847b1e5c13b8029073a040411e836e832319242fe85fb0bfe0d34159831d06aa1f0c116811d0f2e18e41b68191217e09dc01485c306e304041b7c5b900690db6300834d000617fc2fe864b0536404c106836086ab499c18e43359df21c1c771431d869a17fc2fd85fd0c92192c3e087c9043a0d6c3c28277016a) (ReplayFast.packedGroup 6 0x12c3c941b9a0de40840b59058836b06d4805900104b240620dac1b5205a081c82741b583a60a2481d4007845a001a02bc057000d01460288006835f4a7c00341ad858a001a0d1c2dd000d06861298006833b0ba400341978b66001a053c0a7000d016602c80068323361c003417f82fe001a0c7d1a9000d01b6036800681f303e4003418d84be001a0c4d2cb000d042e085800681e703cc003415f82be001a06fc0df000d061695e800683070974003417b8466001a0baca8d000d05ce11780068037006c00341699a4a001a0b3c5e9000d04be097800682c74a94003414f8d62001a0a6c5f1000d05262838006828f305c0034145a41a001a0a0c671000d04fe1de8006826f227c003412989ba001a091d0a3000d047e9a2800682373e640034119a416001a08bd2a3000d044e904800682234a3c003410fa35e001a086c2d3000d04263f38006820f212c0034105a34a001a081d10d000d03f6295800681f714e400340ef8a66001a072c57d000d033629e800681971ee400340c78f66001a061c7af000d02be3df8006815b1ef400340ab8f6e001a052c5b7000d026e2d78006813316b400340958b06001a048c581000d021e2bf800680f70a048374077a356001a037c06f00ee3ab41448ebc80ef0a8c191406fa0463a440d9901480c3096413a8eac80a7339c3968c3e808b001c220857f05b2016476490e300c2042201dd287000d00e600380050f2e1772019c5b1000d009e2da8006804b3dcc81184f12005008e7b88f77040e3df200fc0010c9d004e42f800d00cd003e0e98e66800f025413e8007001203f400790b70221003e003817b00261ec413b800f016a04fc07e81a500464d4c2e1874300f6020c00ad1871c9d004e0038277001e02d409f8691037e030c0448e4b01c63bd2007c015001e004c07e800704ee01dc00f81290306046c3a7828306f205cc10f81ac802b03f4003827702f6048c0a387b1002a047a00fd0b7023d003e0bd812301fa001c13b80130522051c0d2800f0f62008c00ac137002a01da007c58504ee18dc3e0802306b605e41c290fd0b86150c3be800f079a089c19e82230cee422200ad0fd013606b2003c0070231004e0098759004a005413b82f301fa00a40918013028e026c03b40158026001c0918147031209dc0c7801501fa053404d81dc802b001c004818880270c4c029400782f60e543e58007020e0722004c0cb04fa07a4019817b028e0e7413b8105039e02a400482930025002617981cf0012007c1ac81770a6a022405580fb211605240868691037e10e46838e530126157c19e824323d5004e13b81e9020a00a4123827d0012007c1ac801302921a440df8f351d4e4ea40a98708802709dc019827d0012007c1ac8013002a43b46518f9f014a040c013807f021d005634881bf1efd004e014827d039e007c05481e904ee04140898123006600240cb801301ca026487680150d2206fc0f38fe503f60afc7e4401384ee0bcc014827d003e1bd40a3812302f61fa43f590971102426c92b8087012205d41a482130462045c0da40098196002437a801f0d2a032c00980390052044c05f80e31e6d00e601c80e301ba032c00f835903d21bd413880130d2a133401d814904fa05ec08b87c08077099c77c4039819600268688277001100ce13e81f2803f007c13e88ff02f5007e00f87bb0f7a163c3a8835902ee00a41d0839d2492439497f82e1048e031c0388065007616fc87980ef029e00cc01c828d0d0a1fdc0a0403b803e1ef41ce90e505c200a412380c700de01943d892ff24920e8400387bb0b1e1d440bb80e903b246cc01d821105d600040578f9a80770d640bb80ad099207c200fc7bd0f7600ec01482470e96001c3d8858f0ea20d640bb86f504ee033445c92ef24921afc00f839d03e1007e3de81cf2776007a01dc7bd000e1ec43dd858f02ee073c13b804500760512022c7510d0a48a42528044828b0d642e99381015a36141c191d08077073c0a2801f10ba11dc1f2803b1415053e3a8827d02f60e748728029048e05dc3b280ef0f62163c00380ad04da119c2b24105820a00a20a4d0ed1f3e223405280eb004e050c0e7411784ee00a4123839f073a490401181a501fa05dc8768f9f0b1a22340e780a5020602a4013922b0ea61104914855d0a02045a087c18d02ce043c34a80131cd503b61e8801c815714d448b40a9805e14d404481ee805f007c425801f0a6600bc0a28381065a020c18393052596071c09080ed03f60b92017c02f003d02160678055829e0b0200fc185004202143a8801f060e00840a2838104ee008c041807f03f60bac91682e50516009c22481a501fa4924872858f015214540b0926b27c1007e0b1818522fe0d6c02a875104ee0c141c081690a5e00840a2802904fa008c123814902ce02ac96890f50422007c31781eb034a03f4872810d032102ae0a28163060a059c13e81490052091c0108277004606148bf80ab00aa00848728103021a07643a5821103da07ac8e88191a36a3614013418582c6061413e817a830b058c13b8305004205143cb802904fa008c05f81470f820a4c9ed873d0d2e076c1288829117606143684169a4ca0c140b1c021010905261838001028303440d7864e823b0a04125816b1d09040614e80b881a3000486e40b7808208d2059c0010df9))) (q (q (ReplayFast.packedGroup 6 0x9d4818402b80b600ac193832880b700ac02d8ea702d63acc06d8e5301de168a02dc02b00ba0a3c82880ef0b46035c79a402b81aa04ac07e802b00b6021c220803b000e011c036811b00f6066c890805f064901b60038441010e16f483f813c80b704ac02d802b9c4637642ff802a80b7016c07e900f063603bc07e900f025640842d18f2d10be003400c831b08523dd410c819505a9016e07e812b01aa016c03680f30f224164140812d068101b606a86150026039482c8565050212fc837405b85be03f4095847b08f201b4572861500264164140906f09a241d47da8f3d20ee3f4483c8f5f00b642cc6e9406d888e11e423d855501fa04ac1f6812d00da01ee03d905880db026c2ff80670f2207d403680f90de217cc37490da81fb04ac7468eb90bfe052c1e883d501ca003442f80fd0065052e2ff8d0701aa110401d815f008e49c425f94510b460672095c12b1d1a052c75981271d4d052e096814b09fe341c06a815e8297341c06a814b15ca39dc68380d505be41d430a8e6f1cbe039426884bf20963b0c2b28e531ba611e4404816d1d8104ae09581b3038a41440d980d5025a38140a984ff02bd054e06a812d1c0a052e2de813d8076057c02392710b9a17242e084aa825b03ec0778614825706cc807412988620132092c33b1cb5048e7a982591eb501860308e9f036640da08bc30b061a0a3c1329008821f09d412c8e5a81ef41240d98ea0813f027c77840e781ca021c88f40d38c4e007a067c623003d02a605982ba80071b9c00180a9019e02b4432801f09ae056c00e860507ae1a2a067c6e7000602a407780fb02b61cdc01b80d3003a17ec86e801f0616033c43240d381f61cdc0ad80ef09ae10a4262886500de033e08b80c480071b9c00140c5839e01940cc40b1833240a483e828920d1020e3a1819900dd019685b82a4802f09647b940038152000c07d87368007000c34880ad002e1454159401780061a443b580ad0152005c04c8483033e112406740038152005c001819f090e017c07d803700ca020c79580d304823b8a041c2071eee02c479740659e66034c1208ef2800708ec11280030152026403281610bf200dc00b826b041a039c2a180c5071602fc91c808281cf02a404c81610bf209dc15240c59ff249042a1838b01de0662041c161090247742ad84490a860cac07b80830441000e01b80030376005c1eb801d0bf6437402f801f0c521a2c1858481057218447318339022e1d942ad82370a321bb406285f710121f542e390b103ca4a5434c82bd03810316126949b000502fe81b905d040e405200bc0a901321e5c002801710ca18c431a83f10c4e0fb408b80ad006e02fc0bc8193033e150c825847b071603ec39b824901ce04bc0cc905d1f063f3403788d502ca3faa05fc01710ca02b403f4017815202fc34880ad002d02fe0548277002f03bc09783f3002e003403880c481531b9c054810f003d02a637380bf0151047634682a48153020401780a900d60fcc087c865012200ca083cac3036231ca067d3810549031618c82a4817f027439b40bb9dca0a2477f409f9dd6096477f402f805e06d2049c363023a0d8c0498e8903a63a5a04ec0e50065025e311818e81270d8c132828f200100b614c80b88017002c044808301de01dc0c683d31f5a054c08787970059022e0be8524810b03bc03b407f825e0a92014c0850551002e01480ef01120084019809102e602a40c881070312061413e8037201e086c00582d6805303bc044802102e602a40c8818900fe00a401b827d041a06e42278054805301fc0778089004200cc0b980a90322041c0c4800b00520154077817504fa04f2014c173032202943cb80910372015413e8169195609dc1b8802880ff03bc0448021006602440b980a90322041c0c48289052e002c828805504fa0b5c10d407d84fa0a92017c02f024e048a017c02f049605ac801402f813a4032005c20d01120a54225804d01520624077800b004200bc3c781ab052e022c461402f811200bc077844b009a0a540058021031202a403f80b500fa022e0548089052a403c13b82790896062408c809102aa052c04b407d889602d41128089052a033c14b8b091e6202ec05f81fb1f8a18640f288151016480c1018002801703bc0c480a90112112c0268295005e01fc03e900d1e66520405a8287019e022c0108b09001607ec7e3400b817e02ec077904f011240340fc902f044a06f4101800324062024858800b03c20794092861f1efa143c82e407f889611fc046812300f900be044844b009a00bc054818901de024c03f409d83f240ba03fc089052a01fc225818901de52040d588c30042375c0864093852a112c2248485012602343c781ab00fa0a5c461809d013e404480782030d86000c1228357041209e454280c50c2630ea091c1b504d20a5c7ff410b8bfe060a016c1230252127c077802d07ba04b4002812b0215050609e801f0ab6219a09ec01f01a21442054c0ef014a0464048808701520504083813d037e071a054c119020e04f40df80ef010202a40c2c021039102a60778175027a054c28981850c620464043809104fa05a4054888523361d0209ec1190122021c09e827d039709dc34841418dc62194044801e827b04f40a081c983120a9209ec189061e04f20e3c6e30bf621949e7864e837f) (ReplayFast.packedGroup 6 0x29c02785c28047001c00a8385061e09dc0b1800101f603347fc815b0d2200ac00481f72572036405a80370d2a055c19f881f03020a7477c401b870a02ac09f80b30d1a4dec09b80ec802b058c18780090002033407d8007003602ac08980570d2a00541ab8027010e00dc348803520c1006e13b8163001209c400080cd01f6004c0038045006e006a00fc091004d000603b8013039e000413b80b48037424c00f4001803601dc0098001039e0224026820d04ee009200fc691016a00d477a400d83821ca402940018026073c0008077001a00cc0b385570ab20394040811507420fa40b8816f01d6012c2e1812102a2221c165400d801a00cc00980770002039430a8080801b0454000c175001a008c85b801f000209c40198109086a1334082400d80ee008c00981cf005a18e40038277016a029405686910019007e0038097003d00b6009800702d203440c58749086a05c4025803a8047004c0038627004602940a68169005a1d0c39f83810bb609dc0198559073e09c42ec84d900c500b60cb800700ee072c009802d02de01d403b817101d602940cb8639000e00bc0a883e304ee0036306813f0f2e00340e080530e5203c407a80e303cd00be052839f005a05bc0198557003601dc0b880eb032e05cc00390b70602061c090804903fa04cc1228271099a00d42dd402d87420292011c627000e007a009c013000e008c077814080470c3c04480ef01c1004e0058013074203bc052401588ba02e40d281a8802703bc042801501de05bc0a1801301ca127c04582a0802b0bfc077800b2909004e2ab8118800f00b40038089000e06b407990b70e86033403b816703421ba409780cd018a0a7c366800d81ba0052003c007001a051c07980a5018e004c10b84e1060e05641078743007d004e006800701e6008c1048012804702942d1805f0219004e079800d010201dc04e8614800f03cc011800715ca00bc16f80130422010407f80bc805f003403b4007801a001c01c802e807f00fc0e88259024e03148204039810e1cbc03486d9023500be01780f3039e09e4849402f801a001c017820d013e0bb412581271dd900be01780391dd209cc72340398502092c722402f9de23bac1328e48804703cc00681cf000e008c017820d0125008e081802304f2009684981ab0176049c0b58ee68047168c37486df023d003607981cf001a09f4032400d81e6073c01180fb004a02bc06387430072003409c80f3000e008c0e780250072031c3a18099015e03ec006872f025100e60638743015e1ba40cc8060805b03cc0e7807c804b03cc0168743004603ec013827d0122021c270800d009a1f4405381a70056016c030805d002d003607980c501e6008c006815b01be0092016c0db004703cc01181cf00e201d40cf807c804703cc42f8f1b04fa0fcc318817f004603ec0e7802d00de05940ad816105ce051413782a50162150c1958321056a1f3c05c81b1035100b60798f1b04fa0fcc318817f0189008e07980fb0c2a073c02c8136802f0b6c00b827504b23aaa00bce9d036640d2006c1cf054a031485b8743022d001e00380df002d001e00b802301f603cc42f81cf001a12c4764819b000d005e01c802301f603cc00b802d025a1f9409e813702ee0162016c02d002e03cc13e803d839e0a9485b868d010500b600b8039004603ec079803d017a01ac13e9273025e0bbc046808700d9005e01180fb01e600b400b80e7008e49c4088818b017e018413e80c4817f03cc0e7815b04fa0a940cf8279284d005e07981cf003a056c13e801709c20a9427890b724821d0c012402d804603cc0e7802d003a056c13e82a5216e49043a18199004b009405f402d81e6008c07d80e7008e42d493890c50222062c01380f301f6032c05780c500c2411c8268fa502c2059409182b7005a3f7a011c077004600f407981cf09620234177402381e603dc07c81150046029207cc0930402045207bc0f3039e01dc25883f310be172437b8081011a00f417740f381de051c0c240e182e20f9408a84350096042a06ec0e101ba3ab2003c683000d016604382790dce016206fc6e90dbe037a011c05f0045009627080c5004901b60358f1b055e01b488592750d062422012c0f304b2074c01240f3a0120a2482340db8d5e037a033c13700be01a2008c087027a11a492a806700220034124407b859a01ea06ac00501b6035430a813d1a1e06cc71440db851e0a2475f40d59d2606cc812402388820c9403440178046035400b8f6e81af1c941e9400f801e3dc41988e68801f003c132828f1edd035614481d31ef1005e00b80228087010c06a8fdb03663f7206ac27504ca3f8a04dc12501363d441328f548137049408781b31e9d01ee44988410c2a4c2c93a8503010e00e4825406180c2417475e8265208d019e231873680bb1d6c029400f801e399202dc05d01ee016c1328ebe80bb417c81c82751d5d016e12c80f6808739f473d82591cfd00ee08280328057016c015804300ba1e440cd80470075017602e807b04ca09cc8288e050056010c25f80d500ce016a03dc05d00b600ac02180d5206237c41408337097e019e0af80a680bb00ac021805b00ba019c76382c900d1019e3cb813700bb00ac021805b00ce011c0f3405b8056016c74d8ea704b23ae202dc05b03660994821405ba0b2)) (q (ReplayFast.packedGroup 5 0x260068095054a0034043800f0362159c04a90fd004242dc2708013068e00440048a71001600c404788510346298c37f82f1036d004e006809501222b02008c1b111520c0c051400f801a0244043807f21fa313c01090b7002213840078c70802302540488a8906062932007c3030bbe4fec5bd40098012293c0d88b84801b000c019400b86a201ca004d0fd00a900163cb80a5000700340048003019a03ec0778001000a002c06180c5001e42dc3a1806100f601ba007c001001a00240ab92490549002e00f800c800b001c06680d301f600140338790800b001c066800d000a034c005400581860012006c009019a03ec0778001000e00343e1800f0022004c06780d103364db442d40138012003407780cd01f6001c001815d00021f0c007801100f643141088013047e216c06b401384b64f741844011800e033400680010f8604bc00880cf01a24db41524011800204bc00380cd001a000c3e1811d0039003e000812f00c90036004817b001e05740ab8003019a03ec00381370902033c00e809b00a20032007c00902ba055c00180cd01f603bc000800708522b9426b82cd098a04dc137877310ca030406a87ee801b010c34a8101002d002606680fb0012001c06780d300d21e44068800301de000409784e1006e00349208117001e00a4388400d819a03ec0048007019e034c0348791001703440018117000203bc06240098012000c06680ef000204bc15290b7248203143a180608013000c06680ef00020024096803c8013033400380010262000c07d80ef001a00440af800b001201ba006c00102f205dc1524009818a0dac004400382b6000a005d34900324aa2004c00100fd000e000812f054a067c2a18321248200240008007000602140a481cf0016242400680fb0f8602dc081400d80ee000a005c003248205e40048149010e000400380a10f85000e0cf85430642000c04a80e926fd000e9a6819f0a86002400580130006023400080070019004e048814e801b09fc101825680170004003800924821f0a004c0010016001c04480270122021c01b8009216e49043a180c5018241b2004c001035e0a92002c0d1019e1dca000c30f04e2000406680fb0026001c00a8179216e3fe47d0813b026a056c00d80090f2e02640028023042a003405390c507a22444108400d800200547fc815b019a002400380fb04e20e1409d8135002642dc00d80990f2e00140118003005622bc0b18079003a045c054800c804705e422085650a0609243a34009800e004c00080fb019a09c400a90b71ff2056c00d8163001209dc0228001002a09dc7fc815b02ae002405a8023040a) (q (ReplayFast.packedGroup 2 0x322001c00d010e000c0d8800901ca159c04a8091054a0d1454f810715522b0487e8393004242dc168866914ae20d40f18a770d2e1ddc0e187fb26da068c1788a6b07860752001c009001a039404a8091010e002c24982a510322a1c6388c7300060e4c1a981e326ca116c31c83b509420952005c087189d) (ReplayFast.packedGroup 0 0x50002001c001800d012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32146 : (runProg 6 (evenMask 217) (s32146,get4 s32146 0) p32146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h76 h80 h84 h88 h103 h104 h111 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7734,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4694,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1824,Z5646,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R Z6608 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3722,Z7845,(R u76 Z176 76)⟩,⟨Z1254,Z5141,Z1254,Z1254⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5774,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2775,Z6836,Z2775,Z2775⟩⟩,⟨⟨(R Z485 u12 12),Z4146,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1442 76),(R (R Z5282 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2218,Z6004,Z2218,Z2218⟩,⟨Z2952,Z7017,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z682 16),Z4447,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1580 93),Z5527,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6366,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3234,(R Z7374 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,Z7754,(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1842,Z5671,Z1842,Z1842⟩,⟨(R u49 Z2591 49),Z6654,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z3765,Z267,Z267⟩,⟨Z1329,Z5163,Z1329,Z1329⟩,⟨(R u109 Z2115 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2808 u39 39),Z6855,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z510,Z4182,Z510,Z510⟩,⟨(R u93 Z1484 93),Z5424,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,Z6082,Z2247,Z2247⟩,⟨(R Z2996 u124 124),Z7091,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4520,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u88 Z1650 88),Z5555,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u16 Z2442 16),Z6428,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3273,(R Z7531 u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3586,Z7780,(R u65 Z65 65)⟩,⟨(R u88 Z1137 88),Z5095,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5706 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6712,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z340,Z3830,Z340,Z340⟩,⟨Z1369,(R (R Z5190 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2165,Z5848,Z2165,Z2165⟩,⟨Z2840,Z6874,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z546 76),Z4227,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),Z6172,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u124 124),Z7165,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4551,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5587,Z1749,Z1749⟩,⟨(R u49 Z2494 49),Z6528,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3311 u124 124),(R Z7589 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z7809 u104 104),(R u1 Z103 1)⟩,⟨(R u88 Z1183 88),Z5117,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1950,Z5742,Z1950,Z1950⟩,⟨Z2736,Z6763,Z2736,Z2736⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3878,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1404,Z5242,Z1404,Z1404⟩,⟨Z2185,(R (R Z5869 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u88 Z2875 88),Z6989,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u76 Z606 76),Z4336,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1533 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6240,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3182,Z7284,Z3182,Z3182⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4612 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1788 u39 39),Z5611,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6564,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R Z7705 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7739,(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4700 u60 60) u124 124),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1828,(R (R Z5651 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R Z6617 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3733,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1287 93),Z5146,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5783 u60 60) u124 124),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2780,Z6841,Z2780,Z2780⟩⟩,⟨⟨Z491,Z4154,Z491,Z491⟩,⟨(R u84 Z1450 84),(R (R Z5295 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2225,Z6016,Z2225,Z2225⟩,⟨(R Z2970 u60 60),Z7030,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4459 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z5537,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),Z6376,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3244,Z7386,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7766,Z35⟩,⟨Z1102,Z5059,Z1102,Z1102⟩,⟨Z1852,Z5688,Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6670,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3794,Z291,Z291⟩,⟨Z1343,(R (R Z5175 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z5810,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,(R Z6859 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z530,Z4194,Z530,Z530⟩,⟨(R u93 Z1488 93),Z5434,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6096,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3011,(R Z7120 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u16 Z781 16),Z4532,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5571,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2455 16),Z6440,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3280,(R Z7540 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z7786,(R u65 Z69 65)⟩,⟨Z1161,(R (R Z5099 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5716,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u84 Z2667 84),Z6724,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u103 Z344 103),Z3850,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨Z2172,(R (R Z5854 u60 60) u124 124),Z2172,Z2172⟩,⟨Z2846,Z6880,Z2846,Z2846⟩⟩,⟨⟨Z551,Z4236,Z551,Z551⟩,⟨(R u29 Z1505 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z6193,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,Z7172,Z3051,Z3051⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4579 u60 60) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1754,Z5594,Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z6537 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3315 u124 124),(R Z7607 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R Z7815 u104 104),(R u65 Z117 65)⟩,⟨Z1200,Z5123,Z1200,Z1200⟩,⟨Z1967,Z5746,Z1967,Z1967⟩,⟨Z2748,(R Z6771 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R (R Z5255 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2189,Z5874,Z2189,Z2189⟩,⟨(R u88 Z2884 88),(R Z7001 u104 104),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4356,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1552,Z5502,Z1552,Z1552⟩,⟨(R u45 Z2330 45),Z6260,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3198,Z7323,Z3198,Z3198⟩⟩,⟨⟨(R u84 Z967 84),Z4655,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1798 103),Z5619,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2523 49),(R Z6572 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3392,(R Z7709 u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z7744 u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z1039 84),Z4706,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1832,(R (R Z5660 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2575,(R Z6628 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5151,Z1307,Z1307⟩,⟨(R u8 Z2045 8),(R (R Z5787 u60 60) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2784,Z6846,Z2784,Z2784⟩⟩,⟨⟨(R u76 Z498 76),Z4170,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1468 29),Z5303,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u111 111),Z6028,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2982,Z7054,Z2982,Z2982⟩⟩,⟨⟨Z722,Z4475,Z722,Z722⟩,⟨(R u93 Z1594 93),Z5544,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2381,Z6392,Z2381,Z2381⟩,⟨(R Z3260 u111 111),Z7492,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R Z7771 u104 104),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z5068,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1859,Z5696,Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z6677,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3811,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1354,(R (R Z5180 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2151,(R (R Z5815 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2822,Z6863,Z2822,Z2822⟩⟩,⟨⟨(R Z536 u12 12),Z4203,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,(R Z6140 u104 104),Z2273,Z2273⟩,⟨(R Z3021 u60 60),(R Z7145 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4538,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5577,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6500,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3294,(R Z7544 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7798 u104 104),Z88⟩,⟨(R Z1171 u24 24),Z5108,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1937,Z5723,Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6730,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3861,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1390,Z5222,Z1390,Z1390⟩,⟨Z2176,(R (R Z5860 u60 60) u124 124),Z2176,Z2176⟩,⟨(R Z2864 u24 24),Z6887,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z564,(R (R Z4242 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1509 29),Z5476,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),(R Z6204 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7259,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z921 84),Z4599,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1759,Z5599,Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z6544,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,Z7820,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5129,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R Z1972 u104 104),(R (R Z5750 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2755,Z6805,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨Z2209,Z5964,Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z7009 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4366,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1556 29),Z5508,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),Z6276,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3206,(R Z7354 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z979,(R (R Z4663 u60 60) u124 124),Z979,Z979⟩,⟨(R u103 Z1810 103),Z5623,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,Z7720,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7748,(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),Z4716,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1836,Z5666,Z1836,Z1836⟩,⟨(R u49 Z2579 49),Z6640,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨Z1321,Z5159,Z1321,Z1321⟩,⟨(R u8 Z2049 8),Z5798,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2791,Z6850,Z2791,Z2791⟩⟩,⟨⟨Z502,Z4176,Z502,Z502⟩,⟨(R u29 Z1473 29),Z5308,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2241 u111 111),Z6060,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2992,Z7086,Z2992,Z2992⟩⟩,⟨⟨Z750,Z4511,Z750,Z750⟩,⟨(R u16 Z1625 16),Z5549,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2394 45),Z6412,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3266,Z7522,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7775 u104 104),(R u1 Z44 1)⟩,⟨(R u88 Z1133 88),Z5072,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1868,Z5701,Z1868,Z1868⟩,⟨Z2628,Z6696,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,⟨Z1358,Z5185,Z1358,Z1358⟩,⟨Z2158,(R (R Z5844 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u103 Z2830 103),Z6869,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z542 76),Z4212,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u76 Z2281 76),Z6156,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3042,(R Z7150 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),(R (R Z4543 u60 60) u124 124),(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨Z1725,(R (R Z5581 u60 60) u124 124),Z1725,Z1725⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3304,Z7558,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7803 u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1178 88),Z5113,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1946,Z5736,Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6755,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3874,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1400,Z5230,Z1400,Z1400⟩,⟨Z2180,Z5865,Z2180,Z2180⟩,⟨Z2868,Z6966,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z599 76),Z4251,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1529 93),Z5490,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),Z6220,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z7269 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z934,Z4607,Z934,Z934⟩,⟨Z1763,Z5604,Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,Z7694,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z7834,Z141⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5136,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u103 Z2015 103),(R (R Z5758 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2769,Z6817,Z2769,Z2769⟩⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5274 u60 60) u124 124),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2213,Z5988,Z2213,Z2213⟩,⟨(R u113 Z2934 113),(R Z7013 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4402,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2338 45),Z6292,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,Z7364,Z3211,Z3211⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4679,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1820,(R (R Z5640 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z6600,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,Z7729,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z7735,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4696,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1825,(R (R Z5647 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R Z6610 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3725,Z7846,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u29 Z1255 29),Z5143,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z5776 u60 60) u124 124),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2776,Z6838,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z486 76),Z4147,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u84 Z1444 84),Z5283,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨Z2953,Z7020,Z2953,Z2953⟩⟩,⟨⟨Z696,Z4451,Z696,Z696⟩,⟨(R u93 Z1581 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6368,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3235,(R Z7375 u104 104),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z7757,(R u65 Z30 65)⟩,⟨Z1091,(R (R Z4727 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1846,Z5673,Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z3767,Z281,Z281⟩,⟨Z1330,Z5164,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z5807,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2809,(R Z6856 u104 104),Z2809,Z2809⟩⟩,⟨⟨Z512,Z4183,Z512,Z512⟩,⟨(R u93 Z1485 93),Z5426,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z6084,Z2253,Z2253⟩,⟨Z2997,Z7092,Z2997,Z2997⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4527,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1655 u80 80),(R (R Z5556 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2452,Z6430,Z2452,Z2452⟩,⟨Z3274,Z7533,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7782,(R u65 Z66 65)⟩,⟨Z1140,Z5096,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5712,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6720,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3843,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1370,(R (R Z5191 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2166,(R (R Z5850 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2841,Z6875,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z547 76),Z4231,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5462,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),Z6180,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3048 u124 124),Z7166,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4555,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5588,Z1750,Z1750⟩,⟨(R u49 Z2496 49),Z6532,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3312 u124 124),(R Z7597 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7810 u104 104),(R u1 Z104 1)⟩,⟨(R u88 Z1184 88),Z5118,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,Z5743,Z1956,Z1956⟩,⟨Z2737,Z6766,Z2737,Z2737⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3879,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1406,(R (R Z5244 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2186,(R (R Z5870 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2877,(R Z6993 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z607 76),Z4343,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1534 93),Z5499,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),Z6244,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7285,Z3183,Z3183⟩⟩,⟨⟨(R Z958 u20 20),Z4615,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6565,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3355,(R Z7706 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7741 u104 104),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4702,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1829,Z5653,Z1829,Z1829⟩,⟨(R u113 Z2557 113),(R Z6618 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨(R u93 Z1292 93),Z5147,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5784,Z2041,Z2041⟩,⟨Z2781,Z6842,Z2781,Z2781⟩⟩,⟨⟨Z492,Z4155,Z492,Z492⟩,⟨(R u76 Z1451 76),Z5299,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2229,Z6020,Z2229,Z2229⟩,⟨(R Z2972 u60 60),Z7034,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4463,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),Z6380,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3246,Z7390,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,Z7767,(R u1 Z36 1)⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨Z1853,(R (R Z5690 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6672,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3797,Z292,Z292⟩,⟨Z1349,Z5176,Z1349,Z1349⟩,⟨Z2133,(R (R Z5811 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u103 Z2816 103),(R Z6860 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z531,Z4195,Z531,Z531⟩,⟨(R u93 Z1489 93),Z5437,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,Z6100,Z2269,Z2269⟩,⟨Z3012,(R Z7129 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4534,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2456,Z6444,Z2456,Z2456⟩,⟨Z3284,(R Z7541 u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7789,(R u65 Z70 65)⟩,⟨Z1167,Z5103,Z1167,Z1167⟩,⟨Z1924,Z5718,Z1924,Z1924⟩,⟨(R u84 Z2670 84),Z6726,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u103 Z345 103),Z3854,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,Z5218,Z1380,Z1380⟩,⟨Z2173,Z5855,Z2173,Z2173⟩,⟨Z2851,Z6881,Z2851,Z2851⟩⟩,⟨⟨Z556,Z4238,Z556,Z556⟩,⟨(R u29 Z1506 29),Z5472,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2305 45),Z6196,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3105,(R Z7207 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4580 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,(R (R Z5595 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z6538 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3316 u124 124),(R Z7609 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R Z7816 u104 104),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5124 u60 60) u124 124),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1968,(R (R Z5747 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2749,Z6776,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z5259,Z1410,Z1410⟩,⟨Z2197,Z5938,Z2197,Z2197⟩,⟨Z2893,Z7002,Z2893,Z2893⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4358 u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1553,Z5505,Z1553,Z1553⟩,⟨(R u45 Z2331 45),(R Z6264 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,(R Z7324 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u84 Z970 84),Z4659,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1799,Z5620,Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z6576,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R Z7710 u104 104),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7745 u104 104),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z4707,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z5661,Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6632,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,(R (R Z5154 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u8 Z2046 8),Z5788,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2785,Z6847,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z499 76),Z4172,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1470 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2237 u111 111),Z6036,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2989,Z7082,Z2989,Z2989⟩⟩,⟨⟨Z724,Z4499,Z724,Z724⟩,⟨(R u93 Z1595 93),Z5545,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),Z6396,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3261 u111 111),(R Z7493 u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R Z7772 u104 104),(R u1 Z41 1)⟩,⟨(R u88 Z1124 88),Z5069,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1865 u104 104),Z5698,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2616 113),Z6680,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3818,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,Z5181,Z1355,Z1355⟩,⟨Z2152,Z5816,Z2152,Z2152⟩,⟨(R u103 Z2823 103),Z6864,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z537 u12 12),Z4207,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),Z5441,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u76 Z2275 76),Z6148,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3023 u60 60),(R Z7146 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4539,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5578 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6502 u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3298,(R Z7545 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R Z7800 u104 104),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),Z5110,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,Z5724,Z1940,Z1940⟩,⟨(R u49 Z2694 49),Z6743,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3866,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1393,Z5226,Z1393,Z1393⟩,⟨Z2177,(R (R Z5861 u60 60) u124 124),Z2177,Z2177⟩,⟨(R Z2865 u24 24),Z6896,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4243 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1510 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),Z6208,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7263,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z923 84),Z4602,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1760,Z5601,Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z6546,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,Z7625,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,Z7821,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5131,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R Z1973 u104 104),(R (R Z5751 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2762,Z6809,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R (R Z5265 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2210,Z5968,Z2210,Z2210⟩,⟨(R u113 Z2927 113),(R Z7010 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4367,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z5511,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),Z6280,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3207,Z7356,Z3207,Z3207⟩⟩,⟨⟨Z988,Z4667,Z988,Z988⟩,⟨Z1815,Z5633,Z1815,Z1815⟩,⟨(R u49 Z2529 49),Z6588,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3422,Z7724,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z7749,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4719,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6644,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3761,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1322,Z5160,Z1322,Z1322⟩,⟨(R u8 Z2050 8),(R (R Z5799 u60 60) u124 124),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2792,Z6851,Z2792,Z2792⟩⟩,⟨⟨Z503,(R (R Z4178 u60 60) u124 124),Z503,Z503⟩,⟨(R u29 Z1474 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R Z7087 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z767,Z4515,Z767,Z767⟩,⟨(R Z1628 u24 24),Z5550,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2395 45),Z6416,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3267,(R Z7523 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,Z7776,(R u1 Z45 1)⟩,⟨(R u88 Z1134 88),Z5088,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1869 u104 104),(R (R Z5702 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6700,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z305 8),Z3826,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1359,(R (R Z5187 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2159,Z5845,Z2159,Z2159⟩,⟨(R u103 Z2832 103),Z6871,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z543 76),Z4215,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),Z5455,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u76 Z2283 76),Z6164,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3043,(R Z7151 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4544 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R (R Z5584 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2491 49),Z6516,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3305,Z7559,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R Z7805 u104 104),(R u1 Z100 1)⟩,⟨(R u88 Z1180 88),Z5114,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1947,Z5737,Z1947,Z1947⟩,⟨(R u113 Z2720 113),(R Z6756 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3875,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1401,(R (R Z5232 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2182,(R (R Z5866 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u88 Z2870 88),Z6982,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u76 Z600 76),Z4314,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1530 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3169,(R Z7270 u104 104),Z3169,Z3169⟩⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨Z1765,(R (R Z5605 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z7697 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3716,Z7835,(R u8 Z154 8)⟩,⟨(R u88 Z1242 88),Z5137,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2016 103),Z5759,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2771,Z6830,Z2771,Z2771⟩⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5279,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2214,Z5992,Z2214,Z2214⟩,⟨(R u113 Z2939 113),(R Z7014 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4411 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5521,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2339 45),Z6352,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3216,(R Z7370 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4683 u60 60) u124 124),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1821,Z5643,Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R Z6602 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,Z7731,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,Z7736,(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4698 u60 60) u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1826,Z5648,Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R Z6612 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3729,Z7847,(R u76 Z182 76)⟩,⟨(R u93 Z1281 93),Z5144,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R Z5780 u60 60) u124 124),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2777,Z6839,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z488 76),Z4148,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1445 76),Z5293,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2223,Z6010,Z2223,Z2223⟩,⟨Z2965,Z7028,Z2965,Z2965⟩⟩,⟨⟨Z714,Z4456,Z714,Z714⟩,⟨(R u93 Z1582 93),Z5533,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),(R Z6370 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,(R Z7376 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7758,(R u65 Z32 65)⟩,⟨Z1095,(R (R Z4728 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1847,Z5675,Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z3774,Z282,Z282⟩,⟨Z1336,Z5172,Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2810 u39 39),(R Z6857 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z524,Z4186,Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6092,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2998 u124 124),Z7093,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4528,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5569 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2453 16),Z6432,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3278,Z7537,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7784,(R u65 Z67 65)⟩,⟨Z1146,Z5097,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R (R Z5714 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,Z6722,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z342 103),Z3847,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1375,Z5192,Z1375,Z1375⟩,⟨Z2170,(R (R Z5851 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2843,Z6876,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z548 76),Z4234,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1503 29),Z5463,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2301 45),Z6184,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3049 u124 124),Z7169,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4567,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z5592,Z1751,Z1751⟩,⟨(R u49 Z2497 49),Z6534,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3313 u124 124),(R Z7605 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R Z7811 u104 104),(R u65 Z115 65)⟩,⟨Z1190,Z5120,Z1190,Z1190⟩,⟨Z1957,(R (R Z5744 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2743,Z6769,Z2743,Z2743⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3880,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1407,Z5248,Z1407,Z1407⟩,⟨Z2187,Z5871,Z2187,Z2187⟩,⟨(R u88 Z2879 88),Z6994,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u76 Z611 76),Z4347,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1535 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6252,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3195,Z7291,Z3195,Z3195⟩⟩,⟨⟨(R Z959 u20 20),Z4616,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z5614 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2521 113),Z6568,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,(R Z7707 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7742 u104 104),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4703,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1830,Z5654,Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R Z6620 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),Z5148,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,Z5785,Z2042,Z2042⟩,⟨Z2782,Z6843,Z2782,Z2782⟩⟩,⟨⟨(R u76 Z496 76),Z4156,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5300 u60 60) u124 124),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2230,Z6024,Z2230,Z2230⟩,⟨Z2978,Z7036,Z2978,Z2978⟩⟩,⟨⟨(R Z720 u80 80),Z4467,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z5540,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z6384,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3258 u111 111),Z7396,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,(R Z7769 u104 104),(R u1 Z37 1)⟩,⟨(R Z1116 u24 24),Z5064,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1854,Z5694,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z6674,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3799,Z293,Z293⟩,⟨Z1350,Z5177,Z1350,Z1350⟩,⟨Z2136,Z5813,Z2136,Z2136⟩,⟨(R u103 Z2819 103),(R Z6861 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z533 u12 12),Z4198,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1490 93),Z5438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2270,Z6120,Z2270,Z2270⟩,⟨Z3018,Z7132,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4535,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5574 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,Z6448,Z2473,Z2473⟩,⟨Z3292,(R Z7542 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7794,(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),Z5104,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1930,Z5720,Z1930,Z1930⟩,⟨(R u84 Z2673 84),Z6728,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u103 Z346 103),Z3855,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1383,(R (R Z5219 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2174,(R (R Z5857 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2852,Z6882,Z2852,Z2852⟩⟩,⟨⟨Z557,Z4239,Z557,Z557⟩,⟨(R u29 Z1507 29),Z5474,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),Z6200,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7240 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z907 u20 20),Z4595,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z5596,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z6539 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,(R Z7610 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R Z7817 u104 104),(R u65 Z125 65)⟩,⟨(R u88 Z1229 88),Z5127,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1969,Z5748,Z1969,Z1969⟩,⟨Z2750,(R Z6798 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z5261,Z1411,Z1411⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z7003,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4359 u60 60) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1554 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z6268,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3201,(R Z7345 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u84 Z971 84),Z4660,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1808 103),Z5621,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2525 49),Z6578,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3395,(R Z7711 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7746 u104 104),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),(R (R Z4710 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,Z5662,Z1834,Z1834⟩,⟨(R u49 Z2577 49),Z6634,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,Z5155,Z1310,Z1310⟩,⟨Z2047,Z5796,Z2047,Z2047⟩,⟨Z2786,(R Z6848 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u76 Z500 76),Z4174,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1471 29),Z5305,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2238 u111 111),Z6048,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2990,Z7084,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4502 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1606,Z5546,Z1606,Z1606⟩,⟨(R u45 Z2385 45),Z6400,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3263 u111 111),Z7495,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R Z7773 u104 104),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),(R (R Z5070 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1866 u104 104),(R (R Z5699 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2617 113),Z6688,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3821,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1356,Z5183,Z1356,Z1356⟩,⟨Z2156,(R (R Z5840 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u103 Z2827 103),Z6866,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z539 76),Z4210,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z5443,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u76 Z2277 76),Z6150,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3037,(R Z7147 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z793 16),Z4540,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z6504 u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3299,Z7552,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R Z7801 u104 104),(R u1 Z90 1)⟩,⟨(R Z1173 u24 24),Z5111,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6746,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3868,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1395,Z5228,Z1395,Z1395⟩,⟨Z2178,(R (R Z5863 u60 60) u124 124),Z2178,Z2178⟩,⟨(R Z2866 u24 24),Z6907,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u76 Z594 76),Z4247,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1527 93),Z5480,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7266 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z926,Z4603,Z926,Z926⟩,⟨Z1761,Z5602,Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z6548,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z7689 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,Z7825,(R u65 Z129 65)⟩,⟨(R u88 Z1236 88),Z5133,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z1974 u104 104),Z5752,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2763,(R Z6810 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z452 65),Z4123,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5266,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2211,Z5976,Z2211,Z2211⟩,⟨(R u113 Z2928 113),(R Z7011 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4378,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z5515,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),Z6284,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3208,Z7357,Z3208,Z3208⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4671,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1818,(R (R Z5635 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z6592,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3427,Z7725,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7751,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R (R Z5669 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6648,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3762,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1323,Z5161,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z5800,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2796,Z6853,Z2796,Z2796⟩⟩,⟨⟨Z504,(R (R Z4179 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1477 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,(R Z6072 u104 104),Z2243,Z2243⟩,⟨(R Z2994 u124 124),Z7088,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4518,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u88 Z1641 88),Z5552,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2398 45),(R Z6420 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3268,Z7525,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,Z7777,(R u65 Z62 65)⟩,⟨(R u88 Z1135 88),Z5090,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1870 u104 104),Z5704,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2651 u20 20),Z6704,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z306 8),Z3827,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1360,Z5188,Z1360,Z1360⟩,⟨Z2161,Z5846,Z2161,Z2161⟩,⟨(R u103 Z2833 103),Z6872,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z544 76),Z4219,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u76 Z2286 76),Z6166,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3044,Z7158,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4547,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R (R Z5585 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6520,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3306,Z7565,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R Z7806 u104 104),(R u1 Z101 1)⟩,⟨(R u88 Z1181 88),Z5115,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1948,Z5739,Z1948,Z1948⟩,⟨Z2731,Z6758,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3876,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1402,Z5234,Z1402,Z1402⟩,⟨Z2183,(R (R Z5867 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2871,(R Z6984 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z601 76),Z4327,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1531 93),Z5492,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3180,(R Z7271 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z953,(R (R Z4610 u60 60) u124 124),Z953,Z953⟩,⟨(R Z1786 u39 39),Z5606,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),Z6557,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3718,Z7840,(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5138,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u103 Z2019 103),Z5769,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2772,(R Z6831 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z479,Z4134,Z479,Z479⟩,⟨Z1440,Z5280,Z1440,Z1440⟩,⟨Z2215,Z5996,Z2215,Z2215⟩,⟨Z2942,(R Z7015 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4427,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5522,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),Z6360,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3229,(R Z7371 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4687,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1822,(R (R Z5644 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R Z6604 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,Z7732,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,Z7738,(R u1 Z9 1)⟩,⟨(R u84 Z1030 84),(R (R Z4699 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1827,(R (R Z5650 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R Z6616 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3732,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1286 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5781,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2778,(R Z6840 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z489 76),Z4151,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5294,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2224,Z6012,Z2224,Z2224⟩,⟨(R Z2969 u60 60),Z7029,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z715,(R (R Z4458 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1583 93),Z5535,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),(R Z6372 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3242,Z7377,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,Z7761,(R u65 Z34 65)⟩,⟨Z1101,Z4731,Z1101,Z1101⟩,⟨Z1848,(R (R Z5677 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3793,Z290,Z290⟩,⟨Z1341,Z5174,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5809,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2813 u39 39),(R Z6858 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z525,Z4187,Z525,Z525⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6093,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2999,(R Z7099 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z780 16),Z4531,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5570,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2454 16),Z6436,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3279,(R Z7539 u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,Z7785,(R u65 Z68 65)⟩,⟨Z1148,Z5098,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5715,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2664 84),(R Z6723 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z343,Z3849,Z343,Z343⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨Z2171,Z5852,Z2171,Z2171⟩,⟨Z2845,Z6877,Z2845,Z2845⟩⟩,⟨⟨Z550,Z4235,Z550,Z550⟩,⟨(R u29 Z1504 29),Z5468,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2302 45),Z6192,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),Z7170,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4578 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,Z5593,Z1753,Z1753⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3314,(R Z7606 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,(R Z7813 u104 104),(R u65 Z116 65)⟩,⟨Z1193,Z5122,Z1193,Z1193⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨Z2745,Z6770,Z2745,Z2745⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨Z2188,(R (R Z5872 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u88 Z2881 88),Z6995,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4351,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1536 93),Z5501,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨Z3196,(R Z7312 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z960 u20 20),Z4619,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1797 103),Z5616,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2522,(R Z6570 u104 104),Z2522,Z2522⟩,⟨Z3359,(R Z7708 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7743 u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),Z4704,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,Z5658,Z1831,Z1831⟩,⟨Z2574,(R Z6624 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3738,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z5150,Z1304,Z1304⟩,⟨(R u8 Z2043 8),(R (R Z5786 u60 60) u124 124),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2783,Z6845,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z497 76),Z4167,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5302,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨Z2235,Z6026,Z2235,Z2235⟩,⟨Z2979,Z7039,Z2979,Z2979⟩⟩,⟨⟨(R Z721 u80 80),Z4474,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z5541,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),Z6388,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3259,Z7491,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R Z7770 u104 104),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),Z5066,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1858,(R (R Z5695 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3800,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1353,Z5179,Z1353,Z1353⟩,⟨Z2150,(R (R Z5814 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2821 103),(R Z6862 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z534 u12 12),Z4202,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1491 93),Z5439,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u76 Z2272 76),Z6136,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3020 u60 60),(R Z7137 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4536,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5576,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6496,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3293,(R Z7543 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R Z7797 u104 104),Z87⟩,⟨(R Z1170 u24 24),Z5106,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,(R (R Z5722 u60 60) u124 124),Z1936,Z1936⟩,⟨(R Z2675 u124 124),Z6729,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3857,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1386,Z5220,Z1386,Z1386⟩,⟨Z2175,Z5859,Z2175,Z2175⟩,⟨(R Z2862 u24 24),Z6883,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z558,Z4240,Z558,Z558⟩,⟨(R u29 Z1508 29),Z5475,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2308 45),(R Z6201 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7257 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z920 84),Z4596,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1758,Z5597,Z1758,Z1758⟩,⟨(R u113 Z2509 113),(R Z6540 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,(R Z7611 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7818,(R u65 Z126 65)⟩,⟨(R u88 Z1231 88),Z5128,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1971 u104 104),Z5749,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,Z6801,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5263,Z1412,Z1412⟩,⟨Z2199,Z5960,Z2199,Z2199⟩,⟨(R u49 Z2908 49),Z7004,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4364,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),Z6272,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3205,Z7353,Z3205,Z3205⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4662 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z1809 103),(R (R Z5622 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2526 49),Z6580,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,Z7715,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7747 u104 104),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),(R (R Z4711 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1835,Z5665,Z1835,Z1835⟩,⟨(R u49 Z2578 49),Z6636,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z3759,Z244,Z244⟩,⟨Z1316,Z5158,Z1316,Z1316⟩,⟨(R u8 Z2048 8),Z5797,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2787,Z6849,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z501 76),Z4175,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1472 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2240 u111 111),Z6052,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2991,Z7085,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z731 16),(R (R Z4503 u60 60) u124 124),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u16 Z1612 16),(R (R Z5548 u60 60) u124 124),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3264,(R Z7514 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7774 u104 104),(R u1 Z43 1)⟩,⟨Z1131,Z5071,Z1131,Z1131⟩,⟨(R Z1867 u104 104),Z5700,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2626,Z6692,Z2626,Z2626⟩⟩,⟨⟨(R Z299 u72 72),Z3823,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1357,(R (R Z5184 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2157,Z5843,Z2157,Z2157⟩,⟨(R u103 Z2829 103),Z6868,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z541 76),Z4211,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),Z5449,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2279,Z6154,Z2279,Z2279⟩,⟨Z3038,(R Z7149 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4542 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6508,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3300,Z7555,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7802 u104 104),(R u1 Z91 1)⟩,⟨(R u88 Z1177 88),(R (R Z5112 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1945,(R (R Z5735 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6747,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3873,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1396,Z5229,Z1396,Z1396⟩,⟨Z2179,Z5864,Z2179,Z2179⟩,⟨Z2867,(R Z6951 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z595 76),Z4250,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1528 93),Z5489,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),Z6216,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7267 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z927,Z4604,Z927,Z927⟩,⟨Z1762,Z5603,Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z6550,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,Z7692,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,Z7833,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5135 u60 60) u124 124),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R Z1976 u104 104),Z5757,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2768,Z6813,Z2768,Z2768⟩⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5267,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2212,Z5980,Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R Z7012 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4380,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5516,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),Z6288,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,(R Z7362 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1018 84),Z4675,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1819,Z5638,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6596,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3430,Z7726,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,Z7753,(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1840,Z5670,Z1840,Z1840⟩,⟨(R u49 Z2590 49),Z6652,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3763,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1327,(R (R Z5162 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5801,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2802,Z6854,Z2802,Z2802⟩⟩,⟨⟨Z505,(R (R Z4180 u60 60) u124 124),Z505,Z505⟩,⟨(R u29 Z1483 29),Z5312,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2244,Z6080,Z2244,Z2244⟩,⟨(R Z2995 u124 124),Z7089,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4519,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u88 Z1647 88),Z5554,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2435,Z6424,Z2435,Z2435⟩,⟨Z3272,Z7529,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,Z7779,(R u65 Z63 65)⟩,⟨(R u88 Z1136 88),Z5093,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1871,(R (R Z5705 u60 60) u124 124),Z1871,Z1871⟩,⟨(R (R Z2652 u20 20) u60 60),Z6708,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z308 8),Z3829,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1368,Z5189,Z1368,Z1368⟩,⟨Z2164,(R (R Z5847 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2835,Z6873,Z2835,Z2835⟩⟩,⟨⟨(R u76 Z545 76),Z4220,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,Z5460,Z1500,Z1500⟩,⟨(R Z2289 u124 124),Z6168,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3046 u124 124),Z7164,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4550,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5586,Z1737,Z1737⟩,⟨(R u49 Z2493 49),Z6524,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3310,(R Z7580 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,(R Z7807 u104 104),(R u1 Z102 1)⟩,⟨(R u88 Z1182 88),Z5116,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1949,(R (R Z5740 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2734,Z6759,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z366 8),Z3877,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1403,Z5235,Z1403,Z1403⟩,⟨Z2184,Z5868,Z2184,Z2184⟩,⟨(R u88 Z2873 88),Z6987,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z605 76),Z4334,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1532 93),Z5493,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6232,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3181,Z7278,Z3181,Z3181⟩⟩,⟨⟨Z954,(R (R Z4611 u60 60) u124 124),Z954,Z954⟩,⟨(R Z1787 u39 39),Z5607,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),Z6561,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z7703,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3719,Z7844,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5139,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u103 Z2022 103),(R (R Z5771 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2774,Z6833,Z2774,Z2774⟩⟩,⟨⟨(R Z483 u12 12),Z4139,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u84 Z1441 84),Z5281,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2217,(R Z6000 u104 104),Z2217,Z2217⟩,⟨Z2946,Z7016,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4435,Z671,Z671⟩,⟨(R u29 Z1569 29),Z5525,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2357 109),Z6364,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3233,(R Z7372 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u84 Z1025 84),Z4691,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z5645,Z1823,Z1823⟩,⟨(R u113 Z2551 113),(R Z6606 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,(R Z7733 u104 104),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32146 ok32146)
