import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s15919 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 5771886646) (lf 548869) (lf 548869)) (lf 1396146674501730326) (lf 208915800162364) (lf 774698303697960976)) (node (node (lf 24740957888523) (lf 9396092940) (lf 24740957888523) (lf 24740957888523)) (lf 119310502125765) (lf 3408193) (lf 6641602569237720039448)) (node (node (lf 7822230218758660702340) (lf 14496563288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12544182333624451366932) (lf 79169334018064) (lf 85766202376220)) (node (lf 101166882259080) (lf 15101264080) (lf 10939269166) (lf 7527082324569524437036))) (node (node (node (lf 1335443) (lf 112155958018112) (lf 1335443) (lf 1335443)) (lf 4362575901) (lf 3293449) (lf 810727101253926928)) (node (node (lf 7527046286980976582788) (lf 9932963860) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12249124497688531386380) (lf 3359067) (lf 810731500105793560)) (node (lf 48929945346069) (lf 12617996332616565440534) (lf 83567380529176) (lf 94561087356958)) (node (lf 96768634421388) (lf 15906676933) (lf 10939269174) (lf 8265042159511796252716))) (node (node (node (lf 2617319431) (lf 16375513115) (lf 2617319431) (lf 2617319431)) (lf 680003) (lf 3522845) (lf 1008885487811084304)) (node (node (lf 10035389090457605750792) (lf 828744802190688278) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 13960298638) (lf 3178857) (lf 8265060162915189489688)) (node (lf 120956816359564) (lf 14564270233) (lf 918820090991370268) (lf 918833285130780702)) (node (lf 35737416622125) (lf 7315742797) (lf 954873077803057219) (lf 5771804718))) (node (node (node (lf 79791760533807327459983364) (lf 9127854088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 44535120453701) (lf 3506477) (lf 6346382606463792283672)) (node (node (lf 46732801187861) (lf 114361557975096) (lf 46732801187861) (lf 46732801187861)) (lf 14027432137) (lf 3375485) (lf 7379472334386467536924)) (node (lf 10773348927598900822020) (lf 6510338135) (lf 116559171977246) (lf 954875276826345502)) (node (lf 64325255864341) (lf 1704112) (lf 684626312492679184) (lf 98960341909556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109956934729782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737953558553) (lf 3187075) (lf 79169132412944)) (node (node (lf 42334217674757) (lf 7674521152677973508110) (lf 42334217674757) (lf 42334217674757)) (lf 972891882211819716) (lf 3547567) (lf 7527046284777389129752)) (node (node (lf 47830836387863) (lf 1048686) (lf 47830836387863) (lf 47830836387863)) (lf 119311307415701) (lf 1008895936393117712) (lf 918820090991345692)) (node (lf 59926672416811) (lf 843843) (lf 98966985769012) (lf 900814488306368556))) (node (node (node (lf 1409392645) (lf 123151745466432) (lf 1409392645) (lf 1409392645)) (lf 499765) (lf 3457297) (lf 954842291477266448)) (node (node (lf 25840603750407) (lf 738671709728833556) (lf 25840603750407) (lf 25840603750407)) (lf 130306155323589) (lf 3490139) (lf 900803493190090776)) (node (lf 48932092846101) (lf 48934106603545) (lf 83568655622168) (lf 918828887084204062)) (node (lf 129753983254668) (lf 15369543845) (lf 123151745310774) (lf 8265096202707324796972))) (node (node (node (lf 9597689991) (lf 81372987424776) (lf 9597689991) (lf 9597689991)) (lf 1728707) (lf 3473695) (lf 79170609086480)) (node (node (lf 114910844559501) (lf 936831192845123606) (lf 114910844559501) (lf 114910844559501)) (lf 53331750395977) (lf 3162479) (lf 85764994220060)) (node (lf 1288046537603203086) (lf 679963) (lf 85767678877724) (lf 112155286749214)) (node (lf 1450157) (lf 15906726093) (lf 112155958018115) (lf 116553870213166))) (node (node (node (lf 10268778629) (lf 7674728314962298044424) (lf 10268778629) (lf 10268778629)) (lf 57730333745223) (lf 3195187) (lf 702645110525100056)) (node (node (lf 99516339626131) (lf 12349079608) (lf 99516339626131) (lf 99516339626131)) (lf 15101206729) (lf 3473789) (lf 8264916049926136627228)) (node (lf 125906229502117) (lf 53332690018385) (lf 123151745310750) (lf 1008922871206674462)) (node (lf 101167217803412) (lf 7852679253) (lf 684626313969074192) (lf 954862082686713908)))) (node (node (node (node (lf 1335429) (lf 1008918473160097846) (lf 1335429) (lf 1335429)) (lf 1515701) (lf 3293443) (lf 1008885487810887696)) (node (node (lf 95118293082253) (lf 82473304375316) (lf 95118293082253) (lf 95118293082253)) (lf 1679563) (lf 3244369) (lf 810731499300438040)) (node (node (lf 83573018345606) (lf 882806689014251576) (lf 83573018345606) (lf 83573018345606)) (lf 9003002018649834406036) (lf 702645109250031640) (lf 7822320292945868685340)) (node (lf 59926672416781) (lf 106994141370981130044981282) (lf 918833290969448500) (lf 1008900880973873196))) (node (node (node (lf 10000375941) (lf 8265096220299510841420) (lf 10000375941) (lf 10000375941)) (lf 1441187618913452080) (lf 3277077) (lf 7527082309176361648144)) (node (node (lf 26939175854093) (lf 101165136543766) (lf 26939175854093) (lf 26939175854093)) (lf 8707800064226900869260) (lf 3408225) (lf 1008889885857595416)) (node (lf 972878684850667668) (lf 53332287332377) (lf 774708756574732316) (lf 98959536537630)) (node (lf 61026184060967) (lf 1621353597059760200) (lf 112155286855744) (lf 918833285130780718))) (node (node (node (lf 10134610055) (lf 675614717875765256) (lf 10134610055) (lf 10134610055)) (lf 8412670172896167502018) (lf 3260709) (lf 8265042144118633463824)) (node (node (lf 3422724115) (lf 11006902308) (lf 3422724115) (lf 3422724115)) (lf 1513262256791060552) (lf 3178869) (lf 918820090991067164)) (node (lf 303139) (lf 1728715) (lf 94562496643102) (lf 109955995140126)) (node (lf 3691405331) (lf 15906480301) (lf 123151745466435) (lf 109956934729774))) (node (node (node (lf 13490135177) (lf 9002947931467330224136) (lf 13490135177) (lf 13490135177)) (lf 57730333745221) (lf 3424567) (lf 810731499300306968)) (node (node (lf 117108525703317) (lf 13154189380) (lf 117108525703317) (lf 117108525703317)) (lf 14295916691) (lf 684626310546522128) (lf 900805692213280796)) (node (lf 10847144912192639614982) (lf 1585337444088922200) (lf 810742495423397932) (lf 94562295332908)) (node (lf 1098979476296204436) (lf 16443547829) (lf 702640709794234384) (lf 7822338320538517733428)))) (node (node (node (node (lf 1597575) (lf 954873077803057216) (lf 1597575) (lf 1597575)) (lf 417835) (lf 3482023) (lf 7527046280379342618640)) (node (node (lf 112711552966797) (lf 101165002326036) (lf 112711552966797) (lf 112711552966797)) (lf 1663115) (lf 3408215) (lf 918817891967942680)) (node (node (lf 10134634630) (lf 1098997064925085784) (lf 10134634630) (lf 10134634630)) (lf 12617996333166656897094) (lf 83566507876376) (lf 918820091662532636)) (node (lf 90673421238059478307651596) (lf 7047258149) (lf 98961818411060) (lf 94563771875372))) (node (node (node (lf 13221666949) (lf 11811553307) (lf 13221666949) (lf 13221666949)) (lf 1441222253865271344) (lf 3391773) (lf 79169132609552)) (node (node (lf 44531361882121) (lf 134150485868566) (lf 44531361882121) (lf 44531361882121)) (lf 14027415751) (lf 3514795) (lf 83568655597592)) (node (lf 10478020865789331144716) (lf 119311307448473) (lf 85766403784732) (lf 116553870065694)) (node (lf 61026049777679) (lf 197919140249672) (lf 5771911232) (lf 4295409710))) (node (node (node (lf 13355901063) (lf 107761266884616) (lf 13355901063) (lf 13355901063)) (lf 8412670172895966150788) (lf 3162411) (lf 954842291611795472)) (node (node (lf 1220629) (lf 11141120038) (lf 1220629) (lf 1220629)) (lf 1712329) (lf 3252619) (lf 774704900902060060)) (node (lf 1351843) (lf 15101304989) (lf 10939269150) (lf 123151745286174)) (node (lf 64325255864371) (lf 15906513073) (lf 6346364587667236257808) (lf 1008918473160097838))) (node (node (node (lf 9597722763) (lf 91268860657676) (lf 9597722763) (lf 9597722763)) (lf 48933703852041) (lf 3391803) (lf 954846689523646488)) (node (node (lf 117108525670533) (lf 118760544075846) (lf 117108525670533) (lf 117108525670533)) (lf 48933972254741) (lf 79169333739536) (lf 810733699129049116)) (node (lf 101166882275492) (lf 123709823844560) (lf 1008900880973979692) (lf 1008900880973807660)) (node (lf 30239992635415) (lf 1777849) (lf 7526974222785304559632) (lf 1008905279020646452))))) (node (node (node (node (node (lf 548871) (lf 123151745286198) (lf 548871) (lf 548871)) (lf 1515577) (lf 208915800096828) (lf 79167924453392)) (node (node (lf 24740957921293) (lf 129751768203276) (lf 24740957921293) (lf 24740957921293)) (lf 110514274869385) (lf 3473729) (lf 774702702415675416)) (node (node (lf 7822230220957683957892) (lf 16375513192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12544308436063486623764) (lf 918823943845543952) (lf 900805692213346332)) (node (lf 3154485291) (lf 843877) (lf 123156241842222) (lf 810742496698466348))) (node (node (node (lf 7158066364012550996100) (lf 1008918473160097856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 532541) (lf 3244301) (lf 79168461455376)) (node (node (lf 1171471) (lf 134150351650836) (lf 1171471) (lf 1171471)) (lf 12249124496039062568972) (lf 3391835) (lf 7527082313574408159256)) (node (lf 31337759301641) (lf 1777753) (lf 900809545872900120) (lf 810742494416699422)) (node (lf 129754184655012) (lf 15906676901) (lf 4496818230) (lf 918828887755554860))) (node (node (node (lf 4764803079) (lf 1048603) (lf 4764803079) (lf 4764803079)) (lf 1614019) (lf 3359007) (lf 900799095143661584)) (node (node (lf 10035389090457605734408) (lf 828744803398647830) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 13960265870) (lf 3211625) (lf 8265096191712208519192)) (node (lf 14765236372) (lf 1008925627771322520) (lf 954852741669879836) (lf 1008905279020367902)) (node (lf 26941189365777) (lf 7315742765) (lf 109956934729795) (lf 123151745204270))) (node (node (node (lf 9740205143286557491204) (lf 7231952413996934955016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 48933166964805) (lf 3359023) (lf 702645108377616408)) (node (node (lf 83417800140907063963435012) (lf 12348883000) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15101206733) (lf 3391869) (lf 7527046286976412385308)) (node (lf 88255274414894044026257412) (lf 6510338079) (lf 116553870237726) (lf 112155958018078)) (node (lf 64324987297813) (lf 15839396016) (lf 7379382255796850196496) (lf 1008905279020384308)))) (node (node (node (node (lf 1106053) (lf 1008916274136809526) (lf 1106053) (lf 1106053)) (lf 35737953542169) (lf 3195139) (lf 918813493921300496)) (node (node (lf 42334217805837) (lf 91268994875406) (lf 42334217805837) (lf 42334217805837)) (lf 972891882211819656) (lf 3457357) (lf 7822194189957278826520)) (node (node (lf 47832447000599) (lf 16375611508) (lf 47832447000599) (lf 47832447000599)) (lf 134704470204565) (lf 1008885487811190800) (lf 954848888547180572)) (node (lf 59926403964965) (lf 876611) (lf 98960543318068) (lf 918828887084285996))) (node (node (node (lf 2483134469) (lf 7822338331533634011208) (lf 2483134469) (lf 2483134469)) (lf 4094009373) (lf 3490065) (lf 79170608939024)) (node (node (lf 9731956871) (lf 972858891963138068) (lf 9731956871) (lf 9731956871)) (lf 130306960629957) (lf 3539291) (lf 918817891968008216)) (node (lf 10330573028832560988180) (lf 53332287348809) (lf 1008889885857701912) (lf 954857684640038942)) (node (lf 26941189349415) (lf 7449944167) (lf 109962102112320) (lf 1008900880974135340))) (node (node (node (lf 10134560903) (lf 82472499068936) (lf 10134560903) (lf 10134560903)) (lf 46734412161093) (lf 3490079) (lf 1008885487811166224)) (node (node (lf 936845489248256136) (lf 936831193247776790) (lf 936845489248256136) (lf 936845489248256136)) (lf 44535388905489) (lf 3285391) (lf 810733698323562524)) (node (lf 10551960965571011592206) (lf 1558297153620230170) (lf 1008895937198424092) (lf 116553870131230)) (node (lf 11879686289) (lf 15906726061) (lf 116554004594755) (lf 5771886638))) (node (node (node (lf 110511187370117) (lf 882780300735184904) (lf 110511187370117) (lf 110511187370117)) (lf 48933703852101) (lf 3424565) (lf 8264843990133075312664)) (node (node (lf 117108525670547) (lf 108864805060676) (lf 117108525670547) (lf 117108525670547)) (lf 14027399313) (lf 3506557) (lf 810733698323693596)) (node (lf 8412526040113556504708) (lf 70925010280529) (lf 123158389325854) (lf 123151745466398)) (node (lf 134152768102564) (lf 7852433461) (lf 8264825971336519286800) (lf 98961818386484)))) (node (node (node (node (lf 1138823) (lf 1008922871206674486) (lf 1138823) (lf 1138823)) (lf 12416622745) (lf 3318163) (lf 6641602564839673528336)) (node (node (lf 112710479126669) (lf 6124994653782087483412) (lf 112710479126669) (lf 112710479126669)) (lf 15772262603) (lf 3424597) (lf 83566507966488)) (node (node (lf 83573018345606) (lf 936849884542795832) (lf 83573018345606) (lf 83573018345606)) (lf 9002984002601856041108) (lf 83567380250648) (lf 900805693153017884)) (node (lf 59926403915789) (lf 1876131) (lf 954862087988478004) (lf 900814488306450476))) (node (node (node (lf 11074117765) (lf 1008918473160179788) (lf 11074117765) (lf 11074117765)) (lf 11806492703664571351088) (lf 3293461) (lf 7822230214356251344912)) (node (node (lf 44531361898509) (lf 114359276273686) (lf 44531361898509) (lf 44531361898509)) (lf 8707854109071898132620) (lf 3440993) (lf 900803493190172696)) (node (lf 972878684850651272) (lf 53332287234073) (lf 89620667023388) (lf 3624255518)) (node (lf 61026184060943) (lf 197919140266084) (lf 116553870213155) (lf 954862082686615598))) (node (node (node (lf 11208351879) (lf 90169080578056) (lf 11208351879) (lf 11208351879)) (lf 7822338331541218279556) (lf 3309861) (lf 7822338300747308433424)) (node (node (lf 10134659219) (lf 101166210285606) (lf 10134659219) (lf 10134659219)) (lf 15101206733) (lf 3228021) (lf 954848888546902044)) (node (lf 319523) (lf 14765670602) (lf 98966985670686) (lf 112155286831134)) (node (lf 7717969971) (lf 201218077835366) (lf 123158389325910) (lf 1008916274136809518))) (node (node (node (lf 7379382255801213173892) (lf 936823497874341896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 48933166948361) (lf 3506487) (lf 83567178924056)) (node (node (lf 99516071190661) (lf 134153572876356) (lf 99516071190661) (lf 99516071190661)) (lf 116562394103954) (lf 734172510832263184) (lf 918820090991198236)) (node (lf 11208507526) (lf 1585337444088922192) (lf 94568939175980) (lf 918828887084220460)) (node (lf 31339772796967) (lf 16443416757) (lf 6641530507245635469328) (lf 918833285802065972)))) (node (node (node (node (lf 1204363) (lf 109956934729792) (lf 1204363) (lf 1204363)) (lf 1414163271698956314) (lf 3514795) (lf 7822194185559232315408)) (node (node (lf 6346382602072256233604) (lf 107762072190996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1679437) (lf 3424599) (lf 954846689523777560)) (node (lf 1253401) (lf 103366625961301253300994070) (lf 89620398653464) (lf 8265060165114212745244)) (node (lf 90673421238057828838834188) (lf 7852630117) (lf 1008905283517022260) (lf 1008900880973955116))) (node (node (node (lf 13221798021) (lf 13153894427) (lf 13221798021) (lf 13221798021)) (lf 565315) (lf 3440925) (lf 900799095143579664)) (node (node (lf 44533509398541) (lf 10067378198) (lf 44533509398541) (lf 44533509398541)) (lf 14027382927) (lf 3539297) (lf 1008889885857677336)) (node (lf 1279055281468424212) (lf 14564368537) (lf 900809546141335580) (lf 5771739166)) (node (lf 11142049619144025096206) (lf 7449976939) (lf 123156241842240) (lf 109955995058222))) (node (node (node (lf 13356032135) (lf 114358336749576) (lf 13356032135) (lf 13356032135)) (lf 1630279) (lf 3375405) (lf 8265096187314162008080)) (node (node (lf 29139004497941) (lf 101166881374256) (lf 29139004497941) (lf 29139004497941)) (lf 1843409) (lf 3449251) (lf 6641602571436743295004)) (node (lf 1368227) (lf 14832804045) (lf 4496818206) (lf 954873077803057182)) (node (lf 64324987412517) (lf 1933520) (lf 684626311284719632) (lf 116554004594734))) (node (node (node (lf 13624270987) (lf 96766418878476) (lf 13624270987) (lf 13624270987)) (lf 57729796874249) (lf 3506491) (lf 83568655319064)) (node (node (lf 117110136348821) (lf 13288407110) (lf 117110136348821) (lf 117110136348821)) (lf 64327403610133) (lf 774708755769425936) (lf 7379508363183486566428)) (node (lf 96768164659336) (lf 123709823844560) (lf 1008913530458210348) (lf 810742494550982700)) (node (lf 11437233557518980268054) (lf 16443449529) (lf 7822122127965194256400) (lf 109955995140150))))) (node (node (node (node (node (lf 548875) (lf 918844280247222326) (lf 548875) (lf 548875)) (lf 35737953558581) (lf 208914994790460) (lf 810727101253795856)) (node (node (lf 42333143965709) (lf 9396289548) (lf 42333143965709) (lf 42333143965709)) (lf 119310502125705) (lf 3506497) (lf 774702703086764056)) (node (node (lf 1237015) (lf 1048680) (lf 1237015) (lf 1237015)) (lf 12544308434414017740820) (lf 954852740864573456) (lf 1008892084880850972)) (node (lf 90068884478223274941366282) (lf 827459) (lf 123158389325870) (lf 8264952087519248678956))) (node (node (node (lf 872488965) (lf 116554004594752) (lf 872488965) (lf 872488965)) (lf 4094074925) (lf 3375377) (lf 79169132544016)) (node (node (lf 25840603766799) (lf 9933160468) (lf 25840603766799) (lf 25840603766799)) (lf 12249124497688531337228) (lf 3440987) (lf 8264952076524132401176)) (node (lf 48932092846103) (lf 53332287348821) (lf 954852741401444376) (lf 94561624227870)) (node (lf 1062946280693858444) (lf 16443547845) (lf 116559171977270) (lf 8265060173910305767468))) (node (node (node (lf 1543626759) (lf 936857579513495579) (lf 1543626759) (lf 1543626759)) (lf 1630403) (lf 3408159) (lf 918813493921579024)) (node (node (lf 79724190736521) (lf 7674728322658879438870) (lf 79724190736521) (lf 79724190736521)) (lf 13557612686) (lf 3228009) (lf 1008889885857857560)) (node (lf 14765236364) (lf 778323) (lf 954848888547205148) (lf 4295409694)) (node (lf 35737416622097) (lf 7315693613) (lf 954875276826345539) (lf 109955995140142))) (node (node (node (lf 10268778631) (lf 7674674271766769500168) (lf 10268778631) (lf 10268778631)) (lf 57729259987013) (lf 3457327) (lf 702645109048705048)) (node (node (lf 83418980732527781374738436) (lf 129754720993336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 123709085556881) (lf 3416479) (lf 7822194192156302082076)) (node (lf 12148121765) (lf 6376054815) (lf 5771911198) (lf 1008918473160097822)) (node (lf 93091568025198314593337364) (lf 7852679219) (lf 7526956208386795044880) (lf 900818886352961588)))) (node (node (node (node (lf 1138821) (lf 954875276826345526) (lf 1138821) (lf 1138821)) (lf 1405154423445291032) (lf 3219847) (lf 954842291477135376)) (node (node (lf 81000834017446539126980612) (lf 101164599672846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 972891882211803272) (lf 3490125) (lf 774702704563159064)) (node (node (lf 47830836371475) (lf 972867688056160292) (lf 47830836371475) (lf 47830836371475)) (lf 9003002018649834406084) (lf 702645107102547992) (lf 85767678853148)) (node (lf 59926403964941) (lf 942147) (lf 900818892459933748) (lf 954857684640120876))) (node (node (node (lf 9463472261) (lf 954873077937373256) (lf 9463472261) (lf 9463472261)) (lf 499757) (lf 3522833) (lf 1008885487811018768)) (node (node (lf 79174434898054) (lf 91269531746326) (lf 79174434898054) (lf 79174434898054)) (lf 8707854109071898132676) (lf 3318163) (lf 954846689523843096)) (node (lf 828746454143238280) (lf 53332287348761) (lf 89620666892316) (lf 94563771711518)) (node (lf 26941189349391) (lf 7047274535) (lf 109955995164736) (lf 98960341893166))) (node (node (node (lf 11208302727) (lf 7231799291609604079624) (lf 11208302727) (lf 11208302727)) (lf 117111747322053) (lf 3522847) (lf 7822320286348798918672)) (node (node (lf 936845489248239752) (lf 101166076067876) (lf 936845489248239752) (lf 936845489248239752)) (lf 53331750395921) (lf 3342703) (lf 85766202179612)) (node (lf 1288081172555055126) (lf 1810643) (lf 1008892084880957468) (lf 5771804702)) (node (lf 1450129) (lf 15906676941) (lf 1008922875703066708) (lf 123151745286190))) (node (node (node (lf 10268844169) (lf 936823496263729160) (lf 10268844169) (lf 10268844169)) (lf 57729796874309) (lf 3359031) (lf 774702701744472088)) (node (node (lf 86321931657349) (lf 114362363281476) (lf 86321931657349) (lf 86321931657349)) (lf 15101206673) (lf 3539325) (lf 85765531222044)) (node (lf 30239724199943) (lf 12987084341976450662480) (lf 94568939110444) (lf 810742494416715820)) (node (lf 134152768102548) (lf 13724904574675183108148) (lf 702640708720492560) (lf 1008905279020466228)))) (node (node (node (node (lf 1204359) (lf 123151745466422) (lf 1204359) (lf 1204359)) (lf 1515673) (lf 3350935) (lf 774698304369164304)) (node (node (lf 112711552868493) (lf 9002686729286012026900) (lf 112711552868493) (lf 112711552868493)) (lf 13758980235) (lf 3539285) (lf 83567179055128)) (node (node (lf 10201784466) (lf 936856481612562500) (lf 10201784466) (lf 10201784466)) (lf 9003002017000365523092) (lf 774708756306296856) (lf 8265042150715703230492)) (node (lf 90671650296583557193433100) (lf 1925283) (lf 954862082686738484) (lf 918828887084367916))) (node (node (node (lf 13221601413) (lf 9932333076) (lf 13221601413) (lf 13221601413)) (lf 1441222253865304120) (lf 3424537) (lf 810727103535677456)) (node (node (lf 44531361898505) (lf 118757322850326) (lf 44531361898505) (lf 44531361898505)) (lf 8707854107422429315212) (lf 3473761) (lf 918817891968090136)) (node (lf 237595) (lf 15101272277) (lf 810737553593761820) (lf 4295344158)) (node (lf 25841409253391) (lf 1621353597059760200) (lf 116553870237760) (lf 98961818288174))) (node (node (node (lf 13355835527) (lf 96766150443016) (lf 13355835527) (lf 13355835527)) (lf 8412634141899923931268) (lf 3326245) (lf 918813494592765968)) (node (node (lf 14161191059) (lf 108862791794726) (lf 14161191059) (lf 14161191059)) (lf 1712333) (lf 3277173) (lf 85767678574620)) (node (lf 352291) (lf 15101305045) (lf 98960543219742) (lf 116553870213150)) (node (lf 92487031301390908245950482) (lf 201218077835310) (lf 5756068777307456864272) (lf 954875276826345518))) (node (node (node (lf 1006739467) (lf 78074720927756) (lf 1006739467) (lf 1006739467)) (lf 57729259970569) (lf 3211577) (lf 900803493189894168)) (node (node (lf 117110136316053) (lf 13154385988) (lf 117110136316053) (lf 117110136316053)) (lf 1744981) (lf 702640711203520528) (lf 85767678705692)) (node (lf 12416589961) (lf 1585337444088873040) (lf 94568939257900) (lf 954857684640055340)) (node (lf 31339772796951) (lf 134705476960436) (lf 702640711002193936) (lf 8265060178308352278580)))) (node (node (node (node (lf 1335435) (lf 1008916274136809536) (lf 1335435) (lf 1335435)) (lf 4362575925) (lf 3547567) (lf 774698306516647952)) (node (node (lf 7527046280383705464964) (lf 108861583835156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 59928820162573) (lf 3490135) (lf 83568655450136)) (node (lf 13745439023113) (lf 12617996333166656897046) (lf 83567380447256) (lf 8265096193911231774748)) (node (lf 97318390243469) (lf 7852564517) (lf 1008905279020490804) (lf 7822320301741961707564))) (node (node (node (lf 1105927) (lf 13288128539) (lf 1105927) (lf 1105927)) (lf 581699) (lf 3473693) (lf 954842291477331984)) (node (node (lf 10035244958226898321416) (lf 7674593214670058078230) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 13960298694) (lf 3162467) (lf 7822338305145354944536)) (node (lf 1279055281468424204) (lf 15101272265) (lf 900805692213452828) (lf 123151745138718)) (node (lf 11142328842871013457934) (lf 15839617226) (lf 123151745310784) (lf 112155286749230))) (node (node (node (lf 1122313) (lf 9127657480) (lf 1122313) (lf 1122313)) (lf 109964519030918) (lf 3391789) (lf 1008885487811346448)) (node (node (lf 46731190542357) (lf 118759067680816) (lf 46731190542357) (lf 46731190542357)) (lf 15101206673) (lf 3187075) (lf 774704901438930972)) (node (lf 1351717) (lf 14832803997) (lf 109955995164702) (lf 109956934729758)) (node (lf 31339638464533) (lf 1933488) (lf 6641512492847125954576) (lf 1008922871206674478))) (node (node (node (lf 1155085) (lf 101164465455116) (lf 1155085) (lf 1155085)) (lf 57730333745161) (lf 3522875) (lf 1008889885857398808)) (node (node (lf 6641530511650192507012) (lf 13959495760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 64327135043605) (lf 810737552788455440) (lf 7527082315773431414812)) (node (lf 101166211170440) (lf 15101296856) (lf 98959536537635) (lf 810742495222071340)) (node (lf 1396146674501828646) (lf 16376332472) (lf 702640712478588944) (lf 112155286831158))))) (node (node (node (node (node (lf 548883) (lf 954873077803057206) (lf 548883) (lf 548883)) (lf 31339772813337) (lf 8657838145) (lf 79168461324304)) (node (node (lf 42334217707533) (lf 82472901722126) (lf 42334217707533) (lf 42334217707533)) (lf 119310502109321) (lf 3522881) (lf 7379472332187444281368)) (node (node (lf 30238650343447) (lf 15838740588) (lf 30238650343447) (lf 30238650343447)) (lf 119311307530437) (lf 1008885487810928656) (lf 900805692213428252)) (node (lf 26941055131661) (lf 876647) (lf 98966985687092) (lf 94562295398444))) (node (node (node (lf 2483101701) (lf 1008922871206674496) (lf 2483101701) (lf 2483101701)) (lf 4094074909) (lf 3408145) (lf 918813493921431568)) (node (node (lf 25840603750411) (lf 7969732111551181389844) (lf 25840603750411) (lf 25840603750411)) (lf 114912724082885) (lf 3473755) (lf 83567179120664)) (node (lf 31337759285257) (lf 48934106603593) (lf 954846689523949592) (lf 94562295316510)) (node (lf 129754184654988) (lf 16443547813) (lf 123156241842230) (lf 954857684774584364))) (node (node (node (lf 2617434119) (lf 76974940848136) (lf 2617434119) (lf 2617434119)) (lf 1663171) (lf 3440927) (lf 954842291477413904)) (node (node (lf 97316511015053) (lf 882787997316579350) (lf 97316511015053) (lf 97316511015053)) (lf 1712209) (lf 3309929) (lf 774704900767727644)) (node (lf 120956816359564) (lf 778315) (lf 89620667351068) (lf 109955995058206)) (node (lf 35737416605713) (lf 7315497005) (lf 112155958018083) (lf 112155286831150))) (node (node (node (lf 110511187370119) (lf 828737105206640648) (lf 110511187370119) (lf 110511187370119)) (lf 57729796874311) (lf 3506479) (lf 7379400274593406222360)) (node (node (lf 83418980840614172431630340) (lf 12348932152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 14027432081) (lf 3441021) (lf 774704903586414620)) (node (lf 12148056197) (lf 1843297) (lf 123156241842206) (lf 116554004594718)) (node (lf 134702322458773) (lf 2007157) (lf 7822104113566684741648) (lf 918833285130879028)))) (node (node (node (node (lf 1204357) (lf 112155958018102) (lf 1204357) (lf 1204357)) (lf 12416622745) (lf 3260675) (lf 79170608807952)) (node (node (lf 112710479093899) (lf 9530507278) (lf 112710479093899) (lf 112710479093899)) (lf 1663051) (lf 3539277) (lf 8264916047727113371672)) (node (node (lf 47832447049751) (lf 7674728341350577111096) (lf 47832447049751) (lf 47832447049751)) (lf 8117540287063797563540) (lf 734172511369134104) (lf 1008892084880932892)) (node (lf 26941055082509) (lf 548899) (lf 900818886352986164) (lf 94563771793452))) (node (node (node (lf 13221568645) (lf 954875276960628812) (lf 13221568645) (lf 13221568645)) (lf 499741) (lf 3195157) (lf 810727102059282448)) (node (node (lf 1187857) (lf 96767089967126) (lf 1187857) (lf 1187857)) (lf 8117504253868195217548) (lf 3375457) (lf 83568655515672)) (node (lf 972861642219094152) (lf 53332287332425) (lf 85766403506204) (lf 1008900880973791262)) (node (lf 26941189316623) (lf 7449927719) (lf 109964249595968) (lf 900818886352863278))) (node (node (node (lf 13355786375) (lf 7674521149379438624776) (lf 13355786375) (lf 13355786375)) (lf 125908377247941) (lf 3195173) (lf 900799096083251216)) (node (node (lf 1543675923) (lf 134151425392676) (lf 1543675923) (lf 1543675923)) (lf 53331750363153) (lf 3482023) (lf 900805692213149724)) (node (lf 1288081172555055118) (lf 1810635) (lf 1008913529384468508) (lf 123151745204254)) (node (lf 3691421747) (lf 15906676909) (lf 1008922871206674499) (lf 954873077803057198))) (node (node (node (lf 110511187435657) (lf 8707800026287440527368) (lf 110511187435657) (lf 110511187435657)) (lf 44535120437257) (lf 3408183) (lf 83565970964504)) (node (node (lf 99516339658901) (lf 118760409858116) (lf 99516339658901) (lf 99516339658901)) (lf 5839167571) (lf 3383707) (lf 85766202310684)) (node (lf 56628540203047) (lf 1585320401457315920) (lf 810742501865848876) (lf 94561624244268)) (node (lf 134152566636692) (lf 16443547861) (lf 6346382602065745772560) (lf 8265042163909842763828)))) (node (node (node (node (lf 1335431) (lf 918844280247222336) (lf 1335431) (lf 1335431)) (lf 499763) (lf 3449251) (lf 774698305040252944)) (node (node (lf 112710479093893) (lf 90169885884436) (lf 112710479093893) (lf 112710479093893)) (lf 1925323) (lf 3359063) (lf 900803493190025240)) (node (node (lf 10201784454) (lf 972891875701358672) (lf 10201784454) (lf 10201784454)) (lf 9003002018649834291348) (lf 810737553325326360) (lf 7822338307344378200092)) (node (lf 90673421238059478307651620) (lf 128658162860194) (lf 98966985949236) (lf 954857684640202796))) (node (node (node (lf 11074183301) (lf 10066550806) (lf 11074183301) (lf 11074183301)) (lf 1441222253865304112) (lf 3375389) (lf 8264952072126085890064)) (node (node (lf 44533509398543) (lf 129752439291926) (lf 44533509398543) (lf 44533509398543)) (lf 8707854109071898083468) (lf 3490145) (lf 954846689523925016)) (node (lf 253979) (lf 14564368585) (lf 89620667088924) (lf 112155286683678)) (node (lf 61026049810471) (lf 197919140266056) (lf 10939449408) (lf 1008905279020367918))) (node (node (node (lf 11208417415) (lf 101164197019656) (lf 11208417415) (lf 11208417415)) (lf 8412670170696942895236) (lf 3162407) (lf 8265060158517142978576)) (node (node (lf 14161207443) (lf 114360350015526) (lf 14161207443) (lf 14161207443)) (lf 14027432081) (lf 3309941) (lf 1008892084880654364)) (node (lf 417827) (lf 15101305037) (lf 4496736286) (lf 5771886622)) (node (lf 1482805) (lf 201218077802542) (lf 684626310210977808) (lf 112155958018094))) (node (node (node (lf 2885804043) (lf 82472767504396) (lf 2885804043) (lf 2885804043)) (lf 57730333810761) (lf 3359035) (lf 918817891967811608)) (node (node (lf 99516339626117) (lf 114362497499206) (lf 99516339626117) (lf 99516339626117)) (lf 64327403610181) (lf 89619861585936) (lf 1008892084880785436)) (node (lf 828759099600830600) (lf 123709890961617) (lf 1008900885470511148) (lf 94563771727916)) (node (lf 31339772698647) (lf 2007257) (lf 7379400270195359711248) (lf 8265096207105371308084)))) (node (node (node (node (lf 1597579) (lf 954875276826345536) (lf 1597579) (lf 1597579)) (lf 4362575917) (lf 3211529) (lf 8264916043329066860560)) (node (node (lf 7527046286980976582794) (lf 114359142055956) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12248998395249496195084) (lf 3539287) (lf 1008889885857529880)) (node (lf 31337759301653) (lf 12617996333166656798742) (lf 89620398735384) (lf 1008892084881113116)) (node (lf 130303739076749) (lf 16443613413) (lf 1008913530995081268) (lf 900814489246040108))) (node (node (node (lf 1006706695) (lf 14496235547) (lf 1006706695) (lf 1006706695)) (lf 614467) (lf 3490077) (lf 79170609004560)) (node (node (lf 10035389090457605750796) (lf 6789194535126662774806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 114362766901390) (lf 3309923) (lf 918817892639277080)) (node (lf 10537304204) (lf 15101272217) (lf 918823944650850332) (lf 98960341893150)) (node (lf 1450033) (lf 1941613) (lf 954873083104755784) (lf 116553870131246))) (node (node (node (lf 40133852274697) (lf 134149546344456) (lf 40133852274697) (lf 40133852274697)) (lf 1646665) (lf 3457325) (lf 702645106767003672)) (node (node (lf 46732801155093) (lf 11812208688) (lf 46732801155093) (lf 46732801155093)) (lf 1712273) (lf 3219847) (lf 774704902110019612)) (node (lf 10773348923200854310916) (lf 14832738461) (lf 112155286855710) (lf 1008916274136809502)) (node (lf 64325255864357) (lf 15839396016) (lf 684626311821590544) (lf 123151745466414))) (node (node (node (lf 24740152582155) (lf 114358605185036) (lf 24740152582155) (lf 24740152582155)) (lf 114912455614661) (lf 3375425) (lf 774702701878804504)) (node (node (lf 7822122132367603810436) (lf 14496366680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12544308436063486623812) (lf 89619861864464) (lf 8264952078723155656732)) (node (lf 101166882275464) (lf 15101296848) (lf 98966985670702) (lf 7379508371979579588652)) (node (lf 1396146674501828630) (lf 8658002029) (lf 8264843985735028801552) (lf 116553870213174))))))
set_option maxRecDepth 524288 in
private def p15919 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x177406e85f28bab038406f85d483df03fc0f74483845e100a1dac92d0469039e22f848280130024073402b876a00aa0f3c245057900de01b81e6938b05640ad817893730d8c4dc403f876600fa4e1c10902952706045813c937f0f241e68396873f0e841cf830c935b101c21c840283cf079c4d649bd936a24ec1b849bb936a24ec1b949b9829e26de4a1837092db0b544b649b58456020c09e49b385de0ca4181499180da07344c849b181de07c24d4c21f038226a24d7c06d039a033216bc2d7014126b61d3816a92df03c44b749ab80aa09724d4c18303310c3e078830e934f121c1a549a586b224ca4d1c0930281268619f8924933f0fac0f2499d867e0df21e7c3cf09cd266e03e8194933303bc09f493181b224c226fc22b09be0fac22084ed132911be207846f03f5265e4ca845902710b8e171835706fd26561e3840493270d644b34991842a06021e7c49306050e46124839087970f3c1e58396931f0f9c4bc498d867e262e16d8380931308a41f58400930f05940f4492f80da24ba4c2c9350801260e49a8402930311c4223497f888212524bec22f077e100a4bdc0ef03d925360b281ea92630f9c0f6492585ba0e02032c06503010db627584a106d902561e88095034d235606d893681f703ec0a142ff89260bfa0c5c18b081d13be0e7831689cb076c0cd44df844a022c070813889b30cd41aa837c854313a424582a0899f021c05281c3029e253425fc429089111ee18b845b03310f5e140825687ab126418c402b873200aa179c3a90076096206ac35301aa0bca1dec30901710e1e150848b08f50a4e1ea838707ad063e276840482bf0a4c1de402b8056063c0af44b986b625ca1dac39907690ece22784c3076512de1018130895b03bc255c35f02850ade23781fe85630ac41a782b689530dc420884b0894f0d4416041718836247a023c04702e1129623c843687730c3c1dbc351055d0e0e1dc8383076d10c61d08972801310c400444a3880e23520a8c22b124900fe0a8803e829304dc0a4414f826e053a0b1c15102c505860a88160827b04d409e4139826a04e2244c2051261053609b814c829704dc0a5444d89121132220c489088111a625c8468894312e425b448d89721232124c4ad0491122e267848a8853133c214441189ca1042207c4e5081d11e6277847888db13bc236449189b212420eac4df03a90e4625f8390869712ac1a5448f894a0d2a23dc4a7069511e6250834a88d312a41a5441189460d2a10dc47b0435103e23c821a83ab11a40ea4009881e0022124c4110011090e0ac848e81af092406b40b9848602e2155c243055505ae0ac816a84a7090c12942598486096212ec24504b90bce12482f292f308bc200425584860952128c24304a125de02d817288ab090c22a4975869e0b02142c28512d309144b4443f887e086c25c847a92e70a44159495f86be257a4b8c15b02f911de215823082e3054c1d6817080b3091402c825c869b0a441a9431789de11dc10d431386260d3418b42578486095a4b7c35d028105c60fb817092db0a44160496b88361112210c4ad084125a6027825c8227002c089496785b60dfa08bc223045a1df208ac117002a0452485c90b11a2078c45249659092217c0f1885292c70d8c21942bf85220afa4b0c2e9067a0e024afc08f02892576274845f899e117a4adc2c3057a01ec056448f875205aa03cc079013510b621682a50912123a4acc0790159136e03c809c89ab0d3c15e447d8436122423e447189b611c2185c243074a09641ae830b0285132e00b839688a3114426584d481af035c179445788ae13024abc2ff12ab139c249c4db09250a1e1218287005e095a4a9c21b08fe13bc23b4951844208d20afc15102bd253e2f485df021e175a050c291055d027e04f800d0141253616680be886710cc1b8494b86b609341574949826e041c0a648d7845a0f1c20148d584460d8421ac373086708dc20fc4b709721212206c31d0817105c223413b826a0dc417d813a85770a5c1de40b98072094a021c41f00121034205404189b610d201ec041008600f421988d4807f0e640af403d8172010401e803f02e6235a01fc041007e0aec219c03d02e5104e209843287570eac1db488b86b60aca26ec223046d0aee15d888a85570e841558258893b0d6c1a943b5893a0ed2217c4df085d132626e84c8893b113c2614455875200ec12a444f89be113a20ac41508a9110e24e8442928f0d5c14882d3055d10762268373083a12ea4a1c943088525161ac8144928713bc25740f981f203ac011492186ba24824a0c35b061d05ce0ad8172927f0efc0cb442389b2108a49ec341123510c62658430892f13bc24b493b883612c222ec4e508b9127627784e0893712e424e4417882e126a494c35f125111ae23584db0875116649384ea887324d411a4419883210a405f442b8902106e27284388813106c2154185881211640c241a182ca068249cc2ef063924de09a813a926b138c240493381de050a498c1cf03fd24be07a813288af137422b4487883a121a25ec409097a0e42232c4cf08c9118e277846289c71394271492d88fe24ae2778442889712e4225492981320512493c41b087d249609a8083027a248e05f842788721394213492181e2050a48fc135044204ea48ec13706c6053248dc0710265) (q (ReplayFast.packedGroup 6 0x88c0328a0b02a2028c4b683ab07b21de43e1873d0fb20f1c3ef897b021e0d941f3814d088610121ecc223014a1cbc3b2818313c6117c274824307ce25ea1d5ca0b015e027c0db87790fa61bdc3ec8083078e0b2c43d888307b221fa0dbc0a50e5e1b5c3b283c70755054605781d7079a0194505822302a203bc0db87c30f221d3c0c18409088a124440a440988ba278c40881e906be07f60ae899b028d07e620c8448817f02fc2048460836f15ec0db85830b0a1de439e87df021e052422284e312f60f9c1f88243072e1f644df82ba836f282c11180ef12f607a41f383f307e205640ae81b7026e07e427081fd0892111c2258465082e086c3d087ab0f52043c1b28327127107e609b82231256118c1d4849103f20c5a0dbc56b036e0e5c22f82bb09d20efc202457b88fe24ac2bd873d140a1f7a2bdc48109c6117423f892b01de282c111897b03d20f9c1f8815902ba06dc0fec4910ba610141cb83bf057506de2b5872f072e060c49f82ba82a3019450581b70f861e4438283ab02a207de1df82c707b506de05781d7079a01945058223015e06dc3bc87d30e7a1bdc04189b502a210dc20d82c7059624ac24087d9029208c4148896d03ee0acc2d78878836f282c11181b710ee10dc2cf813703fa11242258465043615ec2bb86e90b561e9416a89bf07b507f62cf81fd092226d43d54877844624ac23181fd075204d418b81830e5e12443d541b79416088c23f84811256118c20d859f026e052424881b703ee06ec0fcc1830f5506de236888d11ce16bc0db88d303f20c5a2cfc72f136a1b5a26dc779136a1bda032c1c902ca132403281728993072410cc16502f107f636b84910e3d06de10c81b703f9115e1178457126d0a4e1e6859f141e0a4c264879b10061d6435d87cd08f627d4411844505c2106c14889b505660ac438744c98f9a1d6405284c9039205940d08179009a0602264c6bb10061d640838115110d0a4e50782930b3d13160ae81e8892302944fb445788b225e21e6ca0f0b3e0a4c02343ab810626d4168c9a90533117c21e429385b2079c1a083db07fa0a4c1f9897700e205f41468159137e0bca149c95b00ce0a2a023ca0f05b2079c12f83e1022a0f6c0df8a25143e0a4c168896d05820b0c419834f053225dc0438031013e011a168c5af05a20f341e48a0685a3287c4198087008e256400584da808f220443c88770706115c02342938446238447388e304620eac24084c1098a11742648491052628341684a2585b2288e0e483e081d303a407b8022944310ac11b492d925a08da50cc92d029d20ce36088111066082450c4a1f8f561e443978a17021e22c246ec16503e1236e08a88db11ba22bc09286b1143b1b14087867c94371ac440a81090e9d286608588b0942f1e44104868e93d70d6c12689eb061911ee0e18183045a0f1c04389e308b624ac2318759026e029423d8803142b06ec0fc814894270d7c0a34a1181ea27fa507c2110b3d00c60a18031028928360c189e2941707140e38778806300c404e4a09838e27ba503c3970996007405641a192b20682502c10f0291079e12381e694070ed44a44a01925a08c2156c24d055927fe1268339062525ce03e897293f3071426e459f8fda088c2cd859f13fe1edc0e28a010f0a060c4fc845b13c626fc3fa4a018b36167c1e549ff8fda088c4f887b713f61e140c189f908b6278c3fa89fd85c20f6a4f1c3c713c527e649589f90e8527ee0e483dc93cf0cdc4f3430f86720c3a4fcc0a50ff227de1b2814e93eb0294083814893e711fc11849f1837e0f724f7c22311ae13b4243823693db043c1b2814c93d70d4415649e981ea0c4a4f3c24d062527961a083fc93c7021c0cc49c387ce10124e0c2d907c126b611189ac855f0a44157479386c21e4a4cac3651385235611388d4812b072c04a41d582ae07520c2c15503090e8e11589c0848708b44ca40fb86ba03ea019c3a30065016e02d825c807700ec12149e188ee2702498c22f0836138c49b893112f1277e06e89dd845e24da4edc29105a60b02218c21f038e08c2157c431055d2766048899892df024c4b749d7820e24724eac36106e1274e1ab82d306f11036206814c897f053c25f80c093a30b6c03ac2c1069e0de2004c075005200224e6c365021205324e3c0a3029d1e4e19289388be708444a6442983920f440d3416b82d62074214816b103a1f143a88643014a0d641ab8707102e0214117813d086e24ac0a78365103510a6214837e8b5f014c0b9442982d60b6c40e42b38b5e0b020b5c64306ce05ac4e38429059a205c158c35f028905ae3a887c50c8602941b1814f088a106c38389b50f26190c4e382c7059a17cc40b829107a206a415882b300760d6c0b549c786ce190c40e875106c61f14052814f088a106c49584af138e27343838429028927364da8793139a273e117813c939b01f4042881707a2272e16a8972938f0dbc4e3881906ba0d6c3838817139308bc2d5c085027910a63a887c50c86029440e8363029e112421485f30b55271e192881a8be7190c16382cd102e25b414885af92b2015415e45ab80fa190c3e285af0b5602fc0df81c30f260f2c1ee43a98432067c118421b8382060c118821b033f07cc0dd416b8752095a019c033033e05aa1d9c3b302c1014602881188997006426545d58baa) (ReplayFast.packedGroup 6 0x28361998a0c81d303a40a14a0d865617a2505ca0b0dbe071436c4a0b838e070c3774a078746110427688d693ef115412880b9074a07c2313c6270c89270e4e186b7065a20924e1c331064a1ae20bec97702f903de07b8035027d032e0e680ca92e305644b8460b8c0217b41d1860a936f0214363400d8e5a0f1c3b1400b801a002c056499f859a205a1d0c3a104a102d605980b5108d266e4a1814c930b0d8c4db814c9303021c04186d092bb1e1c31c89bd0e01180e301895c8c4f189c0e0861892e7070c3e5495d8e4e1cd40e1860892b70f9c07a409381260ac24acc4e311ad180e3018721038a1802301c1c1038e180a4a6c35f0f4925061b183731286053a33fc1c5038e19fa18cc361063124fe34288d70d6924e61e6893592d627b20dac137036907ee1d1842b05310696117841b09c6273c201807d034906d6495846d062e05240da81fa8fb3073c46643a7874e286a265c7d909960e5a028c01500a100fe1cc803e874f0e9c50e40158036005405644cb8996007c0564141839e0792076c35f01da0502473c0a5097d1c6e06d871a8333073c0cc4141812e0502472c223080506ae0d581fa81870b2c06148e381be26ca446c44708e22232466c183044a103a446c1cf040e238a43bc229080920ce1028a00881b2334206893682ff08540bf4199844e06641e647dd92d612423ecc01d002e02b2235c20703fd06961df81a4882b089c1e6846b08291e9615989ca8f430efc4e14779844221da2e9c1c50ba51c6e06f871c88b30f3422c89888b3f082c0d188d4833303840cc412b821204aa0c6c18d062d161619d81308a9f0efc1ed443f887e04e226dc47f08610196032843a88c708bc23141bd80fa06f2264c33707f911ee1c883511295118e20d84e3126e07844bc441581c2267a206c1e312f10f4e1f783fc879b089c0708936878b120411a41e5821e0d940ff89810299066623581e4831f08bc0c789ce832f087c0cb4167843e0662009c01300160272079c16701e50ad61ad82b506a20c521d7c34105190e9e08581070ed50e46126894085170d0414540478422011a14cc21f046d06de2238065808204aa025c1e9074e07b2023c047015e0e4402381b70532012c02a83af015e019407d81d7079a060c02a8115068620cc03183bb87ce0ff21d7c0650096075c057872f0d1e1e941e680a50f42017c16584bf06ca1eaa14cc0af00ca03ec025805503ae1de43ee869f079a1f4c02f82990fb20e461af816d02890a6604383c70596092c21680c2836f012c3cd87cd008e11ec411835f028a02bc0b6c29105aa0aca07ac223130a137202aca0b00aa1f32069c3650652034a05ec18300c501560e281c30f35011e023870f00ca012c37b870f0dd208b436b86e90306070c382888d0b3e11fc2c24047817a05b40258a0b00aa011c04180f4808f02f40b68065009606dc02341bd877e065616a84b882db019402584db086e24ac34f873d139a1f7a07ac18301e905760b7816d072103d611581eb03da057406c8299027102f602a804b0f9a1e6c11689b50106070c0c1843d08be06540ae81ea80ab0154025870f14161bdc1f386e90306018c38d83f10a9e152c0af839680ab103407a804b036e011c02581b703ae015203cc959001601e202ac1830386020c11589b5017a10dc21e846308be06f40dd8199032a0eec1d783c5004e10541e940478096075c057879b0d1e282c02387a100be02f404287a50d1e1e8402f80af05220b544b682bd00aa02b40068073142e215a0dbc0a3014a1d644b681b681eb10341f3804b09b610ec24983f301e9109e49a8978881b012c03287cd0f3608b44da81c30306020c21e845f03320efc1f3879b0f9a070c0c1806310460d1616a83da80c708b4121895d13c5010e021806285330a640ca419f888a11242078465033d063e220818e85270b6414541a3885608d20c0c2ef06ca10320bbc22102e7037449b40f58d3e1f7437b87df01ba26ca025c21109921f343ac80a51006012c0b2894d03d20f9c07a86bb020e014c0b9404b89921f343ac80a5100602bc0b2894d03d20f9c07a86bb020e07240b281770302012c44340f581b213243e68759014a075c057829301ea03bc213881d104e1c3c21b843b088208bc495849309da053c2028345077e0c1418181a3035209cc0df807d017908660e48218884f036407789dd0e1d0866108821883430f2c15d8396830301240d040d385de103202bc07d00ad012e069804b022100b60168072817b273c21380bc82f311b421b4057924e273a029c05300ae221a026c181009a05e2471c10703fd238614e840291a7082411a44c991a60714057806503ae1a7c3e18209008e1f4c108805f10ae1324026c04d02e5236e10888e891a7084403281c9129a0fdc46d445188a20fb2069c0d303d1223633582090e09220e0e488de9103088c200487f85aa25ca0afc3c902bd21f61f980f503e121ee0b281c9034921e619d8132899b07240b283d1034910560b084150999039e07389a890ef28842d547a991ca23340c9887c8ba711dc2d540f381e607a22cfc0a507551616118843104421ba22bdc2210b55019610980648ad70b2c12582a48833120411b440988b2273a1ecc1fd03d10eae09b892b08c6285418b40998132284a0b4ca21126d05460b483f103e1019605781d7079a))) (q (ReplayFast.packedGroup 6 0x7e20c9c221046e120420d813c820308bc0b481e301e903fe07f80ad0136166c20382210326080c12b8a5901ea08dc0b483e70902121406c841b09c612844e781010b2d064e203822105fa08d404681a307ce120424283bf00fa106c250891f01b2064c2c882b5049a16342cb8199865627520c9c22102b2281c529856f09fa072c0d2410186c2275419583730b1a23844ff859081ff03fc04d81010326164c2a9822106c628bc11a83c5046d064e22c81930b3e14920c9c459042a064c10285a48327088411a822102b21034240410181fe02b404d859b08b2173207fc0ad0136101c2cd85cd07d606642d340fd844208dc07e80f4815b0404056833f032502b600b801d01fe02b44e840ff81fe04020c9c1e9002200840ac833507f607ba07fc9a1002200840ac84d9124a03fc1fc83f703e103f61f38481148e07c205ec2ed06fd026e05e809b01fa152c203852d0a96143c526854681fb0bb40c9852d0a1e0de41aa80fc832714b4287833501fb150c0698546813702f4279809b038a14ca04dc09b043225842a58203080e08e424084e3003e0f9c008802102b2084429a80fd1215026e10c850f09e6004400b853b00e6017c101801102b20074429885503920844298809b0202211c2a5819313590866287801102b200744e281bf039214c404d82190a96101c4c18537077e08243d442198022005c4b8896100e502f60ad8233080e152c19f81011342084c27989d30a6614fc0e283fd07ce086405e85308467146c29b82330a86056407a83e707d614d410981ea8467088c0ac887d020214d42a58205039e101c28d823308fe11b40ff8547021e14b228dc1bf0a2d10e610282230872100228bc2151389145641c83b2884f070411842fd884e08d212bca5704ad0ab62ba8515041215ca12bc5870b42082c28d414386c6284a088c2e1055904064c68011004204041ac8142820304044c683930022008407e84d907ea145c12b81110a6a164c06e851e8223044406f80db0a85044600b802111460fac08885a51476158212bc4fd09e6141406d8a3c820325841c98011131a262c19a8257004204041fa80af002e01cc29182fd00be297428b42fd82b22164424896510be0bf42c9452380220084080839307ea148c2c685bf01be28f252ec359131a0044010814389b204040a14517931a145c292440d8836138c231840c878b080c52c41a5834a0f1244ac1cf0829224e0e281b48b130d5419a83788a3f145c010801101fa147c29a852d07d601ac2a3451f82b6005c010851f0b12154c1108177086e106c49584810b0e04440838a571126052411881af0afd147e1f583cd088213b420d848107260bd41fa80170042044444a851f020e06642ac451f844e1684105840504620efc0df82ed07c5145e28b850f0a3e0fac0cc851a836f0d9408481b694b7041c458459f844e167a52cc1bf1389295e52b8207040a147a52bc517041216220f4c011004205640f581e907e603fa52ac011003a026c255809c88d7073c2354141840a05020ccc205033125fe0238650876b0ed40a6445592fe115443e4a53810a068a528c1c103f524b60e2892d1425293e1668a30949b0424196898494970704524c40713dd25664ac84b093670cb44ea49838446260c11b406b936601ac4e64a4781b2106c4ee499b925624720dbc1b702990c0e070830281a70424069406b8926111a033c06b00ce008a004c9dd0012273a14bc36313360dba074c2970581006600c80e8834300640d043cb80320f2a4dfc019137d03e600c80f8872f00641cb40238032008a002c00507d929160638144945700bc1294997840a08d21d9c8cd09010e661cc83b28833088409e841b0c9e106244cc20b1455215e117808b132d04764588857023a2262089c9c31489003e0078112948b209c41483290d75290e0e3829883ab075418b417182e212c2520c21d041608d251fc2eb07c121c60838a0c90df28044e6422b90de0ffc43841918456064409e4a2b876a273225ac32d0865107e1108a30848f088c5184245821e06020f3c48b0969007e20388808033091400c8247003e079a162c41f0469079e16280ad05be079a4f4c0df1455250e4a1836e92ff0fcc19d89e886070f344bf8302947b0fac4514a3b820e22424d1c35f134504b6036812c947301bc09948d38446234a46ec21111b928de25884e3131128d60378a0e94670b341b94a0d86c62832269c0d913b90c0621d849306011346117841b09c623844e744bd80fa1026204848285f322d4459836b11750bde17c889b05ee228a17cc2fb05f223ca211c33b0625023611784390905001626884d3097a108c002808c876f09141cb431586b60edc18a41b5843a073c11881b508fd019606e806502e5032e03680ca94630d8c21a4a2f8902121420d84e3094228b609d89789457041c4a48207036d1276148849c9453092c1804351864a2752186c351069e0c32513c93b06dd28860838984943f27744b5814c943b23544b589cc879f26241f583ce88cf08544f2430f86ba0c3a10dc4670435278611589e0834708840d14a1b845a100250bc22312c521f6109887c8347068c09e4a15814a26e2509c0a5029d28364cd83728c9f0d8c21b841b125612c40a780b706e5178e50685e3065a193a188c351069e0c42507c0ef0265006e00d800f0139) (q (ReplayFast.packedGroup 6 0x101c111832f05ea0a6c08d823b000e00041208389047e058c27084e709d213b4249848b090e09fc182825901c603dc42088f3120611e41798369119e0a7c0ee802b047103de07b823b11e9096611d8389070a10bc26183b1120623d407bc3a504b203dc1fa427f865e08ec120823d047e0f9c1f582fb05ee20d444e847906d20a7c44f807d04fe26642c7416385ea0a6c0008389070a235c200898907ce0bec17b82f3112e058c22784c307622282123c9210132101c120823f048e17142e583610656170414084e1108611e2140c40711ca0efc4fe42479242026420383230476090419783250b861724256859907d626242738493060a036410a891a80230b8400842198aca0c942b140998b720c942da4091812202642dc41a9848208fc09b83630951026615185d1013215920d0c40706e904fe151854d080e14e204cc363048d0246048853901220a8c0d0854c81230264048813f06c206a4280824709f106a60d085b1059a0c3c1b0816f09620dba0d0c361048208f418680ed81da12ba09fc2a30b5215a41b282be81db125c18c4091834224840d0809901da0244151856901de03641404091854615a409f807d012208ec11f855b0aa2157c203821881db0d9409b82d081330684151835f013225bc49989a301da15a418d85cf0b3a04dc0d440ed81b203b4140c55b080e09042b183cf0aa903b61b08137048e0ce204cc1a105020d840768099055a1404123c407048d0ab609b823f04821044258830d06de0b1c16780110b590266076809905020d8427c855b0aa2088c15640ed86a613e41a980ed0ac50ab620381c7086503b61408361125212b407682ad047608f42c581a907d620ec41f883d10820e941eb42ad880e0c3415684bb0ae2121c521435386a60a0215fc241047a0afa1a9c13706c212b411f8241082212c418683398b6a06a42c5428185460a04285431b85460c6a140c2a305020c6e1b2856885030a8c2de8569026e011c2ce81a90b9e02642bc85a9038e02b20d4c23b048208fc1f581a883430684151852b06c2090411e823f0632126420881370a25091e120823f026e12a210bc22304ad06860d08361042e04242ad823b048208fc20382230952095c140883b107e047c1848834842f0684123831a83ff085c0ff431b847a09041b0831b082e12cc2ad830d880e0dc2123c361026e091a0d0c2a3034215a2140c2a3047608f441f883d10760a041a142a385460c34187c1370ab50c36151855b061a0a8c2dc89610b5a0c9c1b28247021e168a186c2a306190b46120823d05a10c3626c85b486030d641bf42ff894a2772123c241047a091a15fc10f13da102c18d407585b601d41bc89ab09a90ab611d824113120fac4ab42a393160cfc4c98323066a0ab42e5852905461522156c33513260c8c15f82ac85a305bc1ea42ad8a5e0ab428942bf86ca06840f4810f0a3906861b281a108162732158c221041611dc46a42ad8ac60a8e11d824101ba0c040bb4057849a015c1f389eb061a0efc25e894a848f05bc24c831a8433235c1e384e909160a8a0f5c3bf13d507a609b8241047e0d2c226814c83b707143bc41a985fe123a0d0c241047a042418d418b87ce286a0bdc3550d9505e649d81e8809b07240b2804c82eb23540bc846a82df08fc120841082db0b4c15f4011849a0ce41ad80f1061e0ee4178808f00220a3202bc35b08ae25e406c84eb00ae0ee20adc2e10519009e203802682b3088c10483ab13e502fe0438183038602fc107410192fe1fba033c45102c1004600880668033004400c40ff8022068207ec011076d03e600883ca817b00444df4073802203e2011c011072d0076011801181fa004416f801d07c1005e1ac80bc802300740ad8011002e05640bd89c100e503f600e8516815b087410c401d839a007204ec08b05a20e8a04dc407048d00fe16684a2804f0d8c496402186da262200ec01d072a0e4c00b8021004e15642c084cb0b6e04640c585a0804f07240ac80ad080e23440ad88d9037e00fc04d810101fe009c10180fc807f0564056840711a2056c46c8843044606fc01f809d004e080c0b6857f0b0e060c26e81f312a505b60ac895b03d5009e474817510c2241401383ad073102762b7809d055a236a01fc159015a101c468815b11b206fc0d488e902da05d42b6857310c224140b78027007d06a60ef80f482db0564056840711a2088c0df82390902138c00f88e503b60efc0b640ad815a00742dd81c90aee011c2cd85a7040a073c21884810b06233409b8566831702940878886815b264c056416d908623440c5890682d3035c1a9409d81de29544cc401d89fe13dc0df8011003a05a40d481c902da02720d4c2b10a060fec27d8945035214241df83c487f729244a28508835305640d443c5880e260a0b4c223013602b42848363080e091c0c9823702d203d44c18963058e01f451780d907ce0efc14e83230a0a0c44445850287530d04099435593121b4a17ec3f313ca1152090c22108fe1204495841b123a048449b411186b60442162c21d113105761b184ce82a7054c0ae421b890a086a10bc2170751083e11689e281e7083c079409981e2026215ac1c30349095e16283708467043c45d4219906627b2059c22106c6107c11b80b3143107e6110816883df07140d241e9844e16aa0d2c143014a) (ReplayFast.packedGroup 6 0x10640d480b2809b24a43eb82cd009906a632784190b5601f421487d683430d8c3e58143125612bc1b98163858e288a07bc363080e1f2c0a1892b095e03dc11782290e1a1fac49480fb1042270c0d440f7880e1f2c0a1892b095e05bc1b1816301ee05444948821059a06941b7807d13860d740a240f78286111420d80f682c7101c3e58143125612bc222841b02de0d8c0df80f702a224a441082cd06de0ccc4e0881a81ef235409e85ab0fd601f42668820816f000c0b78363034202dc111802701ee059450481631306026c3eb8151077e0b1c148894c816f05bc1b187990f9608b40ae8143014a2084222892b1372138c257832313860ccc200840306e602dc40d41a182de04dc20387990f9608b40b2818302860294222840f10020454083819f039e22c410887ea82e7000c3ab867b0e76101c4fc81c50902260c20d800d080e27e424284a1038a260c1df84810836088c0b986d512521d8c16681a10666288c16c875c82e7076c09e81730ec601f40ca8766801b0efc001872d001a26d414886d506be0b543d241a9859a0dba0b7c6b90d3a02ee11180268163106405980b1017625020b2c1c712e5058e04189bd140e26ec20c832313860ccc41082c700ae206a0a8c70d004e1bd207bc777125a1e62026c8710f8100161ac899c80070014072804d037e18ac31f86490c3a087c0c180030c6a073c102823108fe0c5c09b860e80070014001804d0c5618740c18649043e06fc31f89a5042217a408a860f0412041c0ac823108fe11b446081b904010136002862b009a039430e40b9888a111c207847103550136324863f009a18d410281cf043a070428a8230809b192431580b903821874108804c8173000c00289a50bd218fc324860f020e04541048211117d000e00180b90c69000e00286490c7e08140e785fd082a000a05cc0b901ee04fe109804c81ef08440a840b98c9217f411080050c7e187407b81bf027e18d410289e104621954240841b079a02e432c413f8c3a17f432480050c56084409f81518c1e192431f85e9022a082452d40f78bfa1924002863f0c56070430780f70bd204fe19f89d30caa04ee1e3809c81ef046c0838115115d001632e8005080e1922076c88d129103ae109815081730cd44e940058c1e00141b1865d0172039616d8a22800b039432e80eb000a1922075c5fd045e02e432480eb088a24ac20d84e308fe273c241823500fa0efc231887b0c6903ae0a780a305b625d44b340e58c56038c324809b03ee0f12071c909036606c444785af11b102e630e8649043e18ac0c181c109ba18fc4c1847f07560f1c051896d0ca902de16383e703d502660e084dc812f271c4b64035886e13840c88482800f03ac1c84005800a18d44d285e90c7e045408382090422230a002c2230c7e081411a848109c62624001c4d90cb100060008003000e04d4120823f0aca0d844d38001000e00142b2832b0aba086404c80030ab6088401a8557046a08142aa887d07e605945088551140e157a047c165132100160008565006a001c120823d01da2752000c035000e06a40038363006a000c09a8241047e0014117834b08d205bc22084eb096225e4201813b000216d2002c00706c600d40018135048208fc23484eb011e263c002408f800e0d8c0474005800608bc0018135047e0904003836308d213ac01a897d0006001c1b1823f048204d41a58441027a01f41918311006a05bc2588373058e11a427582f51116120c001800706c608fc12081350696110409e803502de12c41b9829d0b62000601a8003026a08fc120800706c611a4275897902de12c41b9834b088204f414e8937090e11341c7838d00020e241c2838b005608d40028035046d023e06c808e800b07840c88004806b02dc04b85b90ab6001c1b08241047a00d205bc5a3012f101c00340918676084c1f983fc811f000c09a8241047e0bfa030c221021e0d941da4007854615a400382a303d216a408785d0800708fc12082a3000615a409b85d106ca104422289ed0b51001e1b285d08007000c003813e806b043c4f6840b0641000e0038091000614f419585488007000c00381370a5d000e04780b70172097c01a811b0006000404b806110c1025e1c483850842131c1d88904811f001c2a480b70172025c2a08361011e28ca05cc23b050623d205bc00701221524192854506c20b6401a8323047a0a4c144806f049a13d42a082cd108a023c1b94097800e024419183250a8a09340ad408f82de12c201ac007012214441968548803b023c04b801c800f02440038035016e149c1928528816f0cc419685ca806b00d42038521065a16e201ac0fb048208fc04c813706c611e40b7847f088a00d429489ed0a390266289832d0ac900d619685b914821662015c3630446101c1b98237016e053a003c02b0122026407d80ef006a091c14d811b01c6075c1c6823b000e00041c2889b11e6039420984d707d900d6048802b0132266403e80fb048e0a6c11d83e7006a20ec05c801f0b6902e611d8241047e1384274847909160da414f4099848e0a6c04c89210b6a101c07b4099848e248414d823b0b2a16d420388f505e6242c23380b88057024417a802b0131038e179821303e100d601a830a805702441928407005603640778599047609041f5898912aa0c12015c091048e)))) (q (q (ReplayFast.packedGroup 6 0x262c26c83230012091434540a9878e07040a880a9010e05bc22d84611256123426c8009092219d42b58678815313c42eb85df011227b400640a780ce0bb417d409d878e0274286865f0cc602244f68668811304dc13983c70382060c111844508961174271840f0436059c0cb824303a202a40538089073a030c229816080cf1b0435d869f00ce1a3c0e986a5008e0a520e9c0670d1e074c14ac2ff0bd5074e358867d074e0a52033c67d026e1ac413986a5008e17ac0e083c7013a19ac0c18223061e1b141d3825b06ca27b4222844708ba138c20784171352065c12181d3064202241ce82ef00cd09ce10281cf0766083a030c20500c108ce48a891704e621b2067c11504650006067800082e307044f7403185d204a40b8832d06c207b418f831b139a111c4958417095e0dbc1638a2300610ce6114840f0f8e060c3ca41ed82520ba40f684070e1107b608a812905d205c418f832d0636287419789cd088a07b420d840713be207a0f6c3f3088a106c19c89dd01b207b219cc3f911690cbe20387e6863f101c3a94171880e2082094c2e90252203c4108763044605c2094c9b3095e12ec4958487065a04a418d891d11a61d2218dc10b02121d22094c1290ea5036e06d86fd01be1c5a06dc0db01ba1fc20c5c4e303150bd637980990dc50ba6174840702e90bc6105807b843a08c2018c31f04b60c3c15e82c309aa01ec018420f843e109a0bac30d001a0cb41b38175041e03ec08a825f05e222d43048343059a0b64459420f801a0cb408a825f116a083c39f8745040e0fe4458420f865a083c14b818102d60b3419b864682eb0c34006832d06c205d417886cd0c120bd44e442f1861a003412f832d022a22d41fc820f052e06040b582cd05e2191a0bac11502e90c460e689c0861f0b7c16184d5148a0f82186c2df05f707341f0425f821604243a24175865a0d8412f836f05920bec366873f02ea1d1217dc32d0212273406988b5088a111c20d847105f611ac3f483370fc9097e25784b11256106c4e6825e8617084417842f5859a289a0bac10b02e90bc61f984c885d30bc404b82e908fe1204242892b09c612844d982f514961cb44eb878e85d30c2c4d98a4d0962138c46982e88617088c46982370f1e07043e0430591ae1b6217fc2df14450bc617882ff06c20cb41b884b109c60c12183c5fb0746186a182c27d11ae288439342ff8eae1e641b188d709c224ac4a4880085e3045417882ff021622ea178c16305e10bfe526874485f71f8446a870085ef0cb412b42f591ae1dda179c3e7003d04ae196812a85e31d5c438880085d3235c39242d188fe00d414c417186c60132094ca210ff90486110836302420dc412b8171130904961668158824308840948121046a10dc092899a857f088c0264129923e08840908129046900861978020855b08b41e383a3011610dc21e818f062e117c272420f8592083a152c087136d00ce01983de854708bc11486ca8543235c3904171823e05c214fc21512790a0e1418968852b081444941b5840a06d210dc21f04350a061178a2e84ff088412b427d91ae1e1a12fc6cd11aa1cfa12cc15911ae0f1c1a382a08497080c4984249851e0b02123c229022d090649884b0847f18141e685ec847b048c424423b888a24ac20d84e3095e28b211cc3631286050a10cc27d04e221a2107c333052d056e1e8815a84030fc41fe41ff835222020fbc1c5046d07c614882d5057907ae16681a483d3081444a41e78baa17ec2f380db0c65077632389890c5d01ce14a807283670b3c4cf402b89c213ac276892b0942121c01541b1859a25020d5c21d132d069e40f89890fcd06961b1841d0285010e197824b06de079c152403d807a010a003c2f1000d0596111846304690036004800302ca003400481bf016f03e41ee400d8eee07143cc4009801a2634004400d800602dc111800d0fbe1dac02387f9012e1eac40a8183014a08141d584da812f03e44fd400d816e00342038882801b000c1118407046e11fc495848108360f140068a4f06c6025c3b181430fad05664ac837281ef0cec02b40b780061f2c41487570286111422e841b026e02dc00480f70f3208b40c189b5081e1c341af8801039e1fac077821307b103de05b82d5144502fe4b589b4816f000c41487cb10420b343ab815d034a1e6403e80f90392069a013c209020e0524224844712561194238847f03fd00260048027016e000c05f82e30d7d02fe111867b0d5e1a740e280a501ca1a340b781830756116a042c08501ed002605f82e3004d000600080088087000402141538002054a061c001049102fe01380b701ca000c4b080bf0fae1e8c3b181c5030602940ac880e817f136405f87770fa21f6c0e383c7010e0b2c125842d018502fe05f81c504460824118847f090224ac22e816f13ea1cb205fc74d0f1e202405282cb017d0546174815083530f9c2f940b7816e1ae20d0c307093905ce1f58876816f02dc013817305c620820b9c0030e1a272421b892b0eae1f2c0528149020e20020b7c1c30306083a0adc1c907c5030e02f80c282a30cf41bd40f79246273a05bc993004d02ce126833702b5009e001802710521f7c36280470ff2082c111876b014a0714118847f12560e9c0a4404d8412280a013c173000605bc05b80f70342088c013804d02a2) (q (ReplayFast.packedGroup 6 0x43c222805311720ffc07c88b680a7106c1f98685045a03ec3328937027a26d41d180d900fa178435a82e700a5044e35b8367022619cc12286a68083006433980c706ce0104195811306161aca020c985021e1a9a00cc0c70022063c203818f028a0064196810900620a5c16389cd088a106c1b083f30082287c4e780d900fa014e18a824f07e6045445c83ff03a622da020c0fb052e0b1c08a82f9066e1c1c01a80d10be900660a2810900620cb414b82c70032056c01889cd088a106c069870b0f2e26d40688646803300c4494814502120cb44e68447008200c425580d902560a5c1638445026e034c3cb8183045a04543ff840f03e605fc1af864712be22b4052805300310516018818f022a097c0a2875507e622e41ff80bd116d051612f81450d9a277c0c98436828b097c196836103360dbc0a284990f250516163803106be0bbc12f811506c205140bfc0bd02fd05161638145106e104414782b2833712bc0c9c4970f25063e526818f136612c425d84e3090e07fc0c78099035e1c920c7c11504be22ea0bac67313da1a9a0b1c3bf1115055e46b822d078e063a063c01102c600340ab8175033606f4063808f06c6292c3738407032606fc16f83e0818f06f44998999080e031a0dec2e9149606ee17f868c8337066c525808f0e59066e174867a82eb00440b18157001a1d8c2e381750236066c38c8121011e1e8a090c40704420d8c04c82d109020a04495841b024224720cdc17513b224cc3d18223069e203c20381830132070423f8a3107560b1c05182c082eb00c435f41578eae20840ab8174831f13a422f84c50335055e1098363001a024441281570e1a063c17f8798831f022c1e3818f00860f9c4f2881a82af084c00689d913321e6403e83c70086055c40d40e392662664063c0e3018e237a0bac1750d71064609486be8313292c3634163801a034617380568137106c27189cf037a120a040c22f0475015e05e83da806b0b3c11c402989c625e4241839b005204dc0c18081006a103c1e181bb07ca0342026c1290d71004602287ad080e025c02287ad008a1db439883630afa013408d821f00221bac0588a0705a218843d8892b05ce24740a787b5021a1ecc000833b00ae106c0cc87ae802301143988363009a046c3da810d0f660cec07880110f6205641e382c9135a1ebc101891a80230114398804d12de004431087af038e0b3c04d40cf830e0c3a022c04d03aa033c0fa8189011e003404880450f7e043c0b18a0c808b00341928351008a2614258810f09c61bb400f80ef048106260ea82130312276437780910f9208cc3e5418983ea00340c4809103221f220fac1d50e6a024439c873b06a212c427181a9003d0756203873501221f243e5818903231cd419281808313043c3dc410d84460d8c09b832506a2258c10b8985095e12c4087810d09c6083400f88e508ea0fa40c481d4830f25dc06440cf809a0244125826b019e061c3ed87bf13da043c2228a0d09c60b1c47283bf02fd061e1118187064a0d444b189850962043c20d84e30ede239446b81910f7a12b4376418784460d8c09b87770f82096437a8281140e254416882990fae24ac173891d02fe07d41df8187062d09660778999095a01f43eb825905920a7c3e84187830e1022067c24b04d6084c00680cf064a0cac31487cf00560bcc4f240cf930a043c067426b84d602443e4426b8f960d44257892b13da1ee2125c735049609ac39d83510962138c47282a1077e1cdc173817e84971cd4301800d049609ae048873884970d8411183250865010e1648042824300040a7404586c60dc413f824b096100060228001126d033e3b78623043e071c4b1404d809a1eb4203804d0e621a4452687b4809b013406784070d29033e203873504fa1ee41b1810713ae111420d80cf0dde08bc50f89df027a03643e4807d07e6279c08a826b116a0a5c16381a10629033e39a80fb0f92034c3e5404d809a19bc34980cf0d39013614e829506c60ab40908223009a1bb214ac29d0e6a1b2414a832d0e750a563998209052a09fa14ec0fb053a0d8c15682b706620afc3df42b7949a28843e042ad949a1f2a14ec7350e6606bc39d429586c21cea145c93b136909f634a82e90f8d09e613e87fc84ef0c94195881884b7096c0f841538836138c0a9426b865a0ccc3e841938442064c4c1829d0869090e109833b125d054e0c888e481a303440a9419989620662120c3e711b908ce1208350835f0d84111840704120bda0a4c137020e02e40a481af035a11ba0d1c1cf119a0ada0c6c2eb075d00de099803707f90236168808d031a068a10cc2eb0515074e1e4802281d303a40114197832e0864119419784d609dc13c886a81970b7c065417f839a0f8a032c32900c903260e6806d02fd031e06380c912e9059e036821510f1058619d8a3882af01bc1a08a0e82ab01bc1d4415182aa055c18b40c38cbe043c33140a983060ab2053c3eb0605002604b8008813b072c17683e080cf0e841f1400980ce029c00486b50d121a642f286770382087c0c18137014a027423f820f0d56067c24886be813b0eac3554009813a1a542ed867f0cde1a4c4c584d906460024122869a813b027434285e1045a060c0e1816f08b619cc05283ab0d4d0276054809d018502a61ac80a9018717640e286830cda) (ReplayFast.packedGroup 6 0x56148801500160d7c16a82b313960abc0e9402981b20a7a00ac093001700041238061014601f4046800b002a0d8c0a78941088a1124495841b09c6119409e893704f201e420d83a300521f1a03cc4d10f290056005807d031d002e046807d00c2000416a80d10136002c1ad81f100f2065415783c901f9002e00080a30016005403c80810206020a04dc2d501c603dc0c44083910a2294070808281030d8c3f48081029d020e32380830f2d026610a817c811b01f403080a300021be436f86cd044a04dc1b180cb0bea00343778a0b0e02060c50981cf033e079203ec09b011a02641b180610146053c495847f016201f400086130356185204dc099011a0d8c03080a3029e24ac168409980fa023404c809b0e5218040ed87208137023403e80990136106c24086030531026e4da860a813301f404682210002026c39186010e4202640fb409b80fa180c04680010532120420d89b5047e06a204cc48108360f3404d872a80fb0234030807d06c6028c0a78445137224ac23f8941058e02640b2800100da0c8c4c8803b031a065c3bf40998442054c11b407d811a034403e80990e4a0b7c102854f135901f604680d1013204d404f8a5100fa1d2204fca070e6d026600087230e822944008408d80c2028c0468099013e0d8c0a7892b08fe02d42f781b10dc5027e04f819b0bd9026604680610146000408c8363029e111449584e308fe0bd44a082c902b6026407a415b82a21b8208cc08d02f21b42065c2df000200ca046c06101460004068808d06c6053c495847f016a1b6c0d586dc816b290c04c85f0811b034403080010d8e1b2403c829105aa026424084e311ca058c0bd4033839a00cc4d740618002032c030811912da02d439386170f2a1df41b182cd011902d60658061023225b404f818b06c6056c04189bb10ea06cc03880b482b7281c322411980c2032c2fa86df0d9a0d8c4b681250e110186065819900c225b40588119013e2212030c199019600040c9815b0c26000c030861482b7032c4b6819306c6066400081af02b60dcc16381bd140e189a0dec1fb03f203840748652835f281c31841938332032c0c941a9813618320ccc0cb12da027c0cc819b03521b8c0f586d883530d8c10f81c7125a293c379419b823222120ccc96d019617bc2fc81710be1056e05884af096212ec495841b090e247448f83cd12a2041406c815b040616120c9c0010c0a180409a807d0c0d063e36687270317281c3a941898ea2026c0cc875681d325d4253833b01d20e7c1ed417983121b220abc105076901f6110807c82a301bc0c6803b1321006e102801a80fb073c03e40f5860a1bca071c73f08b21d52019c033132102360bc837280fb081404640458c521dd409287d4803328dc1a840018002075c00c8213018e011403e80e301ea0c8c195832502ae1d6c51a815082af075c048801882a31d543698a51029b03443b040f581c6075c022807d0002031c1b08371096212ec27184870132235c068875281c701f400081d70032084c0638361008a180c071832b064a02443aa80f50eb5038e0c181d700320dc425884bb08ba138c24380990c1208b450d88d7137a0f9c3a986cd13620d7c07781fc80fb00040eb801900fa00040eb87270446031c1b08351064a12c421984e3037e100c1df83dc80fb0244395400183ae006400080ef008a084c06380e303060534191832b064a054449089991346283c03e815700de20aa0a8c14d01c6075c00c809103ae031c19280450032084c1b08151043e0264496847f125627b431e4151864a0cac3238491088a062c0cd414d81c6075c00c800101de01140638361142a26141b8810f096212ec2718487013218e44d1827881c700040eb80190426031c071832306560c940a68921141e01bc3ce414d83ae031c1928019008a02440bf80bb0c35038e00081d7008a031c00c80e302a100060eb80450032084c0638193031e0cac192800101221c2c38881c101eb03d41f389e48003075c06383250656011400c821306c208bc048811b029a25e41f380010337279440c418f8326075c02280c706c226141b8810f096212ec2718487031e026406882788003026421580008327075c02280190426031c1b0811b0122064c195832502fe1e74372822313ca05341794193826e0d844dc8985031e028c087878d05de0b7c12484a8831f0d8450a8371130a12ec087848712ba026430a40bf817e12420a8ca15130a043c30a414d89c213ac4958927029900061b182d10002266a0a6c14d000324ac09b814f02a200020bfc797064a1e6208cc2a513021ca200dc10f0769004e4cc84ad0036004c08c415b860e194a0a2c1d7003104ae20386b88243101c339411f8d56235c341411185220442089c28b06dd030e08f823c80a70bfc3364041864a1af200cc041080e004406380190082014c08a80bb02260cac06188bb021e253c35481cb147d030e063801100320104029812b022a03ec45d810f01861464090868282570d84111811306460c9435689ed021e11141da84e304060eec44041138176285c4c281c1021e253c17f868280a7006402080c706c20044029867907e6044c195830b0ce9044e1118433038217cc336405384460d841a88325096210cc27181c1110206a433640418032031c339804102260454353817507e6))) (q (q (ReplayFast.packedGroup 6 0x54018873f007a05140488755064a0d8400f86090d9a0dbc117801d09621c9c20d85ab13ba1d4c06c815f01d6008a00ac06d00e6051410980310022050c22284e300b60054163840714460b3416381b30f2a2794116803a802b01b400f8073028a02440188011001a08e400a8407144a09da02dc05b058e015a02dc031002201b403981450426057c11c83230402008a00ac0310022101c0398143125612bc22280a5003e01b40a2800d012201841b181370472016c192817f0ffe16cc0e182b5030608b403f84bf081e074400a406d803e0034039803100da0b3403e807b002101f6018832e80f701cc03682cf06d60b1c2038a23006201ec041406d80620044203807300da01f40a1892b095e00c402d8a250fc901f620380310fce05743be406d80e600c4008807d080e00c403687e880fb01cc018807d0022050c49584af07a20d6c040887f03dd0206018805b02221f9203ec031002201cc0188239064a01f420387e880fb01cc0a1892b095e016c203807b80e600c43be87e5017e001c37c4073803e01cc0a2800d012201f4192807b030101f600f84070c8d01ee087808080e700c400f84070c5d01be24382f080db0c9411c4035840a01ea00ec3610069001e17080b3049a0cdc0038289009e00744a5807308f5016e1b082cf06560dba01dc7a107b500d619281128063101c00f8035001a011401d805b006203b405e829105aa01bc15984b880b704dc0eb86a702ea111404b805a807700d40908031006f02f41a2403583ae007c0068407012e00ec0b5832b006a00dc3dc8625021e0b3c14b4035803e0034195806d026e00d431c807d0c2d01b61958361003e01b4304872704520b3c0c1836f095e12c424b84ef08ba0d240b7831904b61d4a01dc097068201c416c8293051a00ec04c4081803e101c31c406d880e1d1201bc4070e69007e01b801f0256101c174806c806f00dc00f803d080e1faa01bc407006d01b60688820806f034400f880105fe073c0408215132201b419d803681031d5c3e58821104a1e6409b8183078e08a418b84e102e501f60e789ed119a1112029c21305f9010e4f6810f026e08740568205039e02e200fc04300fa014c20380d1003e199434a81450d421ad409b80a905fe1a1203ec0d100a6010c00f8120809b0bbc053404381a2010c16f80e90b5e0322021c2ff080e01f4029804d04ee020402187fd048a207a021c361011a043c3c387ff0ff6022c1e38042811b09dc14b818105922062041c7e1048a1fa2040c70b048a1c0203ec2ff01060364029807d0486091c04084070d9a1d4c39a87450e4e04d404581cf030610fa03ec05300fa020410984070d9a1d4c3aa8727011608bc42b832505de04e41f3843b13ca124c51487508107014c0418053042602440aa840706c21b343a987550e4e1d4409a808b05de0f1c1648387051e0b7c15e80590259020e040816700f90206203873e80fb101c36687530eaa137c393405381a2014a037c6a701a61ffa02dc6950d421f643424053880e0c4406780310d6a1a5409086b305920b7c18781150d4e016c12e810f0156232c44481b9117901360378187043100ce0688033004a014c02682ff02ea110c49f405380660094029869d032205c40dd405380660094029814506c601f4351821d00361aaa03ec033028a009403e801102e20bfc340407d806600940298363043a006c17f869302e21a0a029c033004a19bc01980250cee19cc0b8805280f3051433840218f8a00843e4403380160b7c04780328063046c018407780221eda030c11b028900f60eb80c6804b046c094401f823607b200ac0250079002e00f801500161e5439380cb0c2e07ac3b8400b803e002c03088d709c224ac0068045024a18244f6863880c3002c00f8001008a235c0ac84e1059224ac0a8881b0ea227b43fd404586c20d8c3ab400b803e00543a9800b0ffa00043f3800d039e04dc4f683390889002e000801f002a1f9c0058821003201e440f401f80fa0034022806100fa088c00a808101060d8c00d801f06e60b3430a401f8002088c0308363008a01f400a80810106006c09b800b095e12c425d892b09c6121c0a78235046e0234078833b003e23941f381d903c2077c1e0831308fa00ec03b81ad030a229c45484c106560e0a041c0010c2607ac00840818c3202ec3b9407d8446002c0308363008a020c03e8341012602043d383eb08721e3a049c06f01e20584097820302ad0206111806106c60114049808280fb0114030808101060d8c03e879f05920dcc25d848703561e3a03ec00b008a0184041822306c6006c04d80f1067601f419587888137088c1b180938036023600c878c810700043c1808302a21dfa041c00106562614087877a81030004111806106c6011400a87810f46006c3c540618016011439680010e46006439580f10e4a018421c404580162484022407981e2059a030c3e7084600ec485404580f20d8c0008081008a020c006404586c600540008061011a05c4022408d86c6020e0ac82c70065018608d8060810301e400a8001010220bc3f983eb0872203a040c137002a046c000808100c21f54139880c810304343f84079802a000403c808114961cea040c0811496006439c40819496004203cc0790ec501f64c28257020a12da03cc74100321d82030c0190219) (ReplayFast.packedGroup 6 0x17c002401f80260234009804100d90076030820500f1000e00e80030066007c01d808901f6034c059401f81c6031c01d801b011200cc03d80cf039e082c10e8070803b00ec0058002800b007c40d80570536007c03f80250042001400e864305ba162402389a10d65015e00f8817003e0b8c03f4025932601fc00fc01f004a001404d8021044202a402b8009041201d419a800d00ca19343e785d3105501d603a802480af015c01240a985c6009200fc02509b202a401280051342005c0108223003e02c60688008803f082400f882d10de1d6a054c025134202a400b85890042088c00280b10d2e1f3c03287d08163009400280170446008405485891342070451186870f3a01943cf40a985ba009204dc9930049009e1718008804b001418680eb043a009c102800d004a001c04d406582160824032401d902e00743a8405d823a030c07740018002016c03c80e10151000600080b1007d01060578041002b025c00a40418082082c10e80af01ed010600980770082088c057800700190106009820901710086383805d0bee010433386f1000a0084367404180ae010202ec00500820bb411186cf00821bc402b86670b121c44389820910de010c19481c10df606dc37080d900b9015e19f8074800b1fec02b88050e8e02dc00286a909b22024069880680af0b8c05b4005816e001405b8057134218ea02bc7bb0e0615ec21b892b0922202201dc037017e00ec06780c7012e04ec02b40f790de003207ac0f500da088401f40f5843a089c02240f3811601b40228939014503c61ab834c81bb082410580b881630374039407d844215ec49b807d01c202c2023c8190e0e1d4406e881b0e0e0d940234071829203d202ec211130d014e1b2849111ce111402e841b09a604ca023c109143d008e36386df01e21984023833f13a603dc36d821300a6080401182db06fa01d415d80f300e20aac14640f7808e1b640788661134217bc0e286dd015a1b9a07ac107036903c602386c70dce136406986e481df04744258127112103b605581e901190006000871a8013000400440eb80020402074c0010cf9039e000868e81c7000432040cf800218b2065c0010e790326000869e818f000432540bf8002195a05ec0010f8502ee0008704817300043f140b78002202a05ac001100502ce000865a8163000441840ab80021da2054c0010d85029e000881281470004413409f80021c7a04dc0010ebd026600086d6812700043b2408f80021d3a046c0010e85022e000875881130004308408380021aea040c001104501fe000881c80fb00043fa407b800218da03cc0010d4901ce00087f680db00043f6406380021b12030c0010d61016e000866a80af000430f405580021cba025c0010f35011e00086e8808b0004387404180021c5201fc0010dfd00f6000871c807700042ff4033800217aa018c0010ded00ae00087cc804f0004328402580021f4a010c1c5014a009a00fc22108ee05da00ec9351391006e005800c802b005400080548033039c10740158002192c30f81c10c59004610a83fc80170014000800b002201dc31680138002011a008c001001600440238001001600443088641027e187c000864b0a0e27b404480370cad004600086370fc61d0c3f6810f026e0d94052814b0896086c04b87848017264c490800100221cf40058611038a1da41f580970e5e060c03180370ec9004649089930016004400081410f85004600580110922111422e8043000200dc408816f012e1e42008c0010016001432d862d00020bbc1b281370c82043c1028489034611cc30f849b14460c7416c83270ca1002e4c980010eb2192c00087cd014a04dc11480970f36060c005840f039e200a005c001088a28144014007838a280424840018026001c04b8000800f004c019800b000e004c008801b0032045c00a81f708fe121449584a1028601e44d9800c802b001c00580150019006600380110036002c009800d06c200540e2801901760a8c25a8078802b00542ee401b8016001c009802b0d41002e0098097001500660038929038a02ec01f8740800f004c0158013006600640038013006e003404b800b003a007c1b0821d0026006c33180b10bbd00660098033001a00dc009803b0032002c19d8a2312020b64195816a800f004c0198021012e001c0188037003f004c00580250cee282400f4031800e004c04b800b0bae00ae01b8024800f004c04b800b0062008410e8363007a001c015800d003600dc08f40078026002c2ec8041000e178c4a789848083004c2f281710bb500f6162800c8063008410e800d06c2004c018800b022a22ec01b801300160d84012894f0cfe10d421982cd008100c60098a2301f20b1c4f884348043004c019800d004200c401b803b8026009435a86730bc207ac34a403186ba004c005833b01e2051c0098a2305b205ac19580ff016e22ac1f7819d1232078c4864021806e00660098025008a008425884e30032002c49f4019808a0064010c00d00260d441b98647059a207a00cc045001a075c00984b109c6069c0ee82cd14460b640108019034a1d5200fc013001619b200ec1150026253c45d4015802629343024013880e005400f860900260b1c16680570ea5004e00a80310e7e0514109801f003a03bc4bd804b07ee03fc0098130803b)) (q (ReplayFast.packedGroup 5 0x249c4ee80d902660a7c098806900b2019412a82a900a20b0a003c04700460f740e483db05aa001c049808b00aa04ec065400785b60b7c00a82df0006004c16c800b058e007c00d803101ea006401380030676003400e80530406001a00ec077015a02f200dc2df0006011c00d80a50039006e16f8003008e0b6416f8003058e0b5400d8008803f0b7c00182d9058e007c0158047014a020c00dc02101821094495801a803f0b7c0188003058e00ac052808505aa020200ec0c9008200aa00dc9950019006601182b1003d005e186800d002e006c00180190066008c005801d01da0d940878029143d007605c80a7011e02f43ee83cc803300cc07980b4802f005c0df830d001a00cc00e805b00da028c04580df07d601aa00bc9c100170c34001807b061a00cc022800d0016016c00d8023002e0064056804d014d00661868033001a000c00c8445083600dc03e4017802e0134046405b861a00cc0068003003a010400b808d07d6238c037849480170114186800d00da028c04580b506ca03cc00589e901050116186800d000601fc00b807b014e00cc03980ad0145010e42c808910b900fe44f88a100ae212201ec03f007a026c0448866807f243c4328005122500f64318057122100ee464809b118d00060008251074a28ac1d080db023600ec0f38021015208ac439403b80020734033400182360b6c0004035808600d4478805f11f500d6044807511d5008e018803505fe008a018c0bb0006004c07a803f008a081404f8031000e026201ac0bb0132011404f8035028200fa01ac099013e043c022803500b60454104803a806b024401e8099013e043c1b280350006073451f8061093e11344f6406185de01fc18e4035808a071c009803f006a11fc495809f13da0262021c8f711da01c447e4027804e007607480630086039c06480b1000608b40418033003a001a021c00900c603a4064808300c2010c03c8095006502ae16b82af050e033204ec2230461021e00e80b5040e01b203dc0af0029006604689ed0171005e3aa80ab013a01ec33c80170c1a02cc3958087078e1ce43a58209003102ce07280aa80f7005c30680ab008e1b4c03d809d85c61d8203dc0ab0e7204ec072872a802f1d540558017013a1caa00bc0ab0e72005c369813b0299019603d88fb11fe0194478407b816e01ec05988ea816f23e403888ee800b09d400240b384e20012054c2cb0009026e1378004811309b4002407f864e001203dc269000901d6133800480e30994002406584c6001202fc2610009015e13d8004808f02bc00d401d81ba007201dc211116100ce0098002804b0cd41bb80d48043) (ReplayFast.packedGroup 4 0x2c00c83f90006006c0018001001a0074003800f000a0094004400f81ae008a004c013004d001e003804f0006012401040078026000c0068007002200b2003c003002a00040504003800200340098009000e003c001801f002e0a14012c03d0246010c42d400f801a01640034003800e004c0048001001a003c002805d0572000a007c285000f002c000800d006900060068013003a0004014800700360024515805c800f005c0078253054e05a2000c0070026003400e8025005e00e401b8000804b003400e803704a5000600489f7000200fa002c0250076001402b88c48053005c1de8309054e0352012c84f109a02244284003804a000a011c0f1000500860b68002803f259c001401d866a000a00dc2d3000500661c08002802f0ddc001401586ae000a009c33f0005004600189d30022251c06289da8023000c1728357039a0a0c0b680c5034202aa006c33d0005002e16d8002800f0c04001c007061a000a003c007004e02bc0198087001601b405a808b026e041c04b804b034600aa005c097015e001c01980270082021c005805509021174065816f006e024a005c041013a071c02a4007802e0cec00883f3008e008c07a8007067608541e983bf00220f9c057840509d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15919 : (runProg 6 (evenMask 217) (s15919,get4 s15919 0) p15919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h63 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u59 := (R u123 Z2999 123)
  have u121 := (R u127 (R u124 (R u123 Z3026 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3030 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3031 123) 124) 127)
  have good : Claims4 f s15919 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5657 u91 91) u96 96) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1385 u31 31) u59 59),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R Z4769 u79 79)⟩,⟨⟨Z255,(R (R (R Z6940 u16 16) u80 80) u116 116),Z255,Z255⟩,Z1846,Z3615,Z4953⟩,⟨⟨Z509,(R (R (R Z7473 u16 16) u80 80) u128 128),Z509,Z509⟩,(R Z2158 u46 46),(R Z4007 u96 96),(R (R Z5127 u91 91) u96 96)⟩,⟨(R (R u84 Z1041 84) u116 116),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z4378 u87 87) u96 96),Z5434⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5719 u96 96) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1503 29),Z3357,(R Z4813 u87 87)⟩,⟨⟨Z299,(R (R (R Z7196 u16 16) u80 80) u116 116),Z299,Z299⟩,(R Z1948 u46 46),Z3733,(R Z4980 u96 96)⟩,⟨Z569,(R Z2215 u59 59),(R Z4079 u96 96),(R (R Z5208 u79 79) u87 87)⟩,⟨(R (R Z1142 u85 85) u94 94),(R u113 Z2554 113),(R (R Z4470 u91 91) u96 96),Z5468⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6337 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u49 (R u1 Z1679 1) 49),Z3458,(R Z4844 u91 91)⟩,⟨⟨(R Z378 u16 16),(R Z7349 u119 119),(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R (R u103 Z2027 103) u111 111) u119 119),Z3793,Z5024⟩,⟨(R (R Z719 u77 77) u80 80),(R u124 Z2288 124),Z4155,(R Z5238 u79 79)⟩,⟨Z1203,(R u62 Z2742 62),Z4563,(R (R (R Z5526 u87 87) u91 91) u107 107)⟩⟩,⟨⟨⟨Z163,(R (R (R Z6792 u16 16) u80 80) u128 128),Z163,Z163⟩,Z1819,Z3533,Z4906⟩,⟨⟨Z478,(R (R Z7436 u16 16) u80 80),Z478,Z478⟩,(R u120 Z2068 120),Z3873,Z5092⟩,⟨(R Z907 u20 20),(R u45 Z2383 45),(R Z4226 u79 79),(R Z5278 u79 79)⟩,⟨Z1323,(R (R u120 (R (R Z2891 u116 116) u119 119) 120) u128 128),(R Z4740 u96 96),(R (R Z5587 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5666 u91 91) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1419,Z3318,(R (R Z4773 u79 79) u96 96)⟩,⟨⟨Z266,Z7060,Z266,Z266⟩,(R Z1865 u116 116),Z3620,Z4957⟩,⟨⟨Z519,(R (R (R (R Z7485 u16 16) u80 80) u119 119) u128 128),Z519,Z519⟩,Z2177,Z4030,(R Z5139 u96 96)⟩,⟨Z1099,(R u49 Z2497 49),(R Z4426 u96 96),(R Z5444 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5738 u96 96) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u62 (R u29 Z1507 29) 62),Z3395,(R Z4819 u87 87)⟩,⟨⟨Z317,(R Z7209 u116 116),Z317,Z317⟩,Z1962,Z3739,(R Z4992 u91 91)⟩,⟨Z581,Z2246,(R Z4099 u107 107),(R Z5213 u79 79)⟩,⟨(R (R Z1146 u85 85) u94 94),(R u113 Z2558 113),(R Z4495 u91 91),Z5489⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6749 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3464,(R (R Z4853 u96 96) u107 107)⟩,⟨⟨Z395,(R Z7371 u116 116),Z395,Z395⟩,Z2041,Z3818,(R (R Z5059 u79 79) u87 87)⟩,⟨(R (R Z745 u16 16) u31 31),(R u45 Z2308 45),(R Z4167 u107 107),(R (R Z5249 u79 79) u91 91)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R u120 Z2763 120),(R Z4599 u107 107),(R (R Z5535 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6840,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1826,Z3555,(R Z4915 u107 107)⟩,⟨⟨Z491,(R (R (R Z7443 u16 16) u80 80) u128 128),Z491,Z491⟩,(R u120 Z2073 120),Z3877,Z5097⟩,⟨Z927,Z2440,(R Z4235 u79 79),(R Z5293 u79 79)⟩,⟨(R (R Z1354 u89 89) u94 94),(R u62 Z2952 62),(R Z4745 u107 107),(R Z5601 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5675 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u124 (R u84 Z1454 84) 124),Z3325,(R Z4779 u79 79)⟩,⟨⟨Z287,(R (R Z7173 u16 16) u80 80),Z287,Z287⟩,(R u109 (R u103 Z1899 103) 109),Z3691,(R Z4966 u87 87)⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z7691 u116 116),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z2185,Z4051,Z5150⟩,⟨Z1111,(R u49 Z2505 49),Z4434,(R Z5449 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5797,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1627 u16 16) u31 31),Z3417,Z4829⟩,⟨⟨Z356,(R (R Z7296 u16 16) u80 80),Z356,Z356⟩,Z1973,Z3759,(R Z4997 u91 91)⟩,⟨(R Z614 u80 80),Z2255,Z4130,(R (R Z5222 u79 79) u87 87)⟩,⟨Z1155,(R (R Z2649 u56 56) u60 60),(R Z4519 u96 96),(R Z5512 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6773 u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1759,Z3493,Z4863⟩,⟨⟨(R u1 Z414 1),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z2051 u39 39) u56 56),Z3842,(R Z5064 u79 79)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2322 109),(R Z4195 u79 79),(R (R Z5258 u79 79) u96 96)⟩,⟨(R u29 Z1266 29),(R u120 Z2776 120),(R Z4675 u107 107),(R (R Z5545 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6860,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1832,Z3575,(R Z4924 u79 79)⟩,⟨⟨Z498,(R (R (R Z7447 u16 16) u80 80) u116 116),Z498,Z498⟩,(R u109 Z2116 109),Z3973,(R Z5105 u87 87)⟩,⟨(R Z960 u20 20),(R (R Z2458 u16 16) u46 46),Z4319,(R (R Z5420 u87 87) u96 96)⟩,⟨(R Z1359 u94 94),(R u124 Z2987 124),(R Z4754 u87 87),Z5618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5710 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1477 29),Z3335,Z4804⟩,⟨⟨Z293,(R (R Z7191 u16 16) u80 80),Z293,Z293⟩,(R u109 (R u103 Z1912 103) 109),Z3718,(R Z4970 u87 87)⟩,⟨⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R Z7831 u128 128),(R (R (R Z564 u79 79) u91 91) u107 107),(R (R (R Z564 u79 79) u91 91) u107 107)⟩,(R Z2210 u59 59),(R Z4073 u91 91),(R Z5159 u107 107)⟩,⟨Z1119,(R u49 Z2526 49),(R Z4447 u107 107),(R (R Z5458 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6301 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1631 u16 16) u31 31),Z3452,(R (R Z4838 u91 91) u96 96)⟩,⟨⟨Z366,(R (R Z7304 u16 16) u80 80),Z366,Z366⟩,(R u103 Z2004 103),Z3763,(R (R Z5006 u96 96) u107 107)⟩,⟨(R Z692 u16 16),Z2283,(R Z4147 u96 96),(R (R Z5228 u79 79) u87 87)⟩,⟨Z1167,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4531 u96 96) u107 107),(R (R (R Z5521 u87 87) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6783 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1763,Z3517,(R Z4883 u107 107)⟩,⟨⟨Z459,(R (R (R Z7422 u16 16) u80 80) u128 128),Z459,Z459⟩,(R u120 (R u103 Z2062 103) 120),Z3854,(R Z5088 u87 87)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2359 109),(R (R Z4210 u79 79) u96 96),(R (R Z5263 u79 79) u96 96)⟩,⟨Z1311,(R u120 Z2882 120),Z4736,(R Z5554 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6933 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1836,Z3591,(R Z4930 u79 79)⟩,⟨⟨Z503,(R (R Z7454 u16 16) u80 80),Z503,Z503⟩,Z2151,(R Z3983 u79 79),(R Z5116 u96 96)⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R Z2482 u111 111) u128 128),Z4351,(R Z5426 u87 87)⟩,⟨Z1374,(R u124 (R u123 Z3088 123) 124),Z4759,(R Z5638 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5658 u91 91) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1413,(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R Z4770 u79 79) u87 87)⟩,⟨⟨Z261,(R (R Z6941 u16 16) u80 80),Z261,Z261⟩,Z1848,Z3617,(R Z4954 u91 91)⟩,⟨⟨Z510,(R (R (R Z7476 u16 16) u80 80) u116 116),Z510,Z510⟩,(R Z2159 u46 46),Z4014,(R Z5128 u91 91)⟩,⟨(R u29 Z1044 29),(R u49 Z2490 49),(R Z4402 u87 87),(R Z5437 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5720 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u62 (R u29 Z1504 29) 62),Z3375,(R (R Z4814 u87 87) u91 91)⟩,⟨⟨Z300,(R (R Z7199 u16 16) u80 80),Z300,Z300⟩,(R Z1949 u46 46),Z3735,Z4982⟩,⟨Z573,Z2242,Z4082,(R Z5209 u79 79)⟩,⟨(R (R Z1143 u85 85) u94 94),(R u113 Z2555 113),(R (R Z4471 u91 91) u96 96),(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u113 (R u65 Z1695 65) 113),Z3460,(R Z4849 u96 96)⟩,⟨⟨(R Z379 u16 16),(R Z7352 u128 128),(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R (R u103 Z2028 103) u111 111) u119 119),Z3794,Z5037⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R Z2290 u107 107),Z4162,(R Z5242 u79 79)⟩,⟨Z1204,(R u62 Z2743 62),(R Z4567 u107 107),(R (R Z5527 u87 87) u91 91)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6829,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1820,Z3536,(R Z4909 u91 91)⟩,⟨⟨Z480,(R (R (R Z7438 u16 16) u80 80) u116 116),Z480,Z480⟩,(R u120 Z2070 120),Z3874,Z5093⟩,⟨Z908,(R u45 Z2386 45),(R Z4227 u79 79),(R (R Z5279 u79 79) u107 107)⟩,⟨Z1327,(R (R u120 (R Z2892 u116 116) 120) u128 128),Z4741,(R Z5593 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5667 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1425,Z3319,(R Z4775 u79 79)⟩,⟨⟨Z267,(R (R Z7069 u16 16) u80 80),Z267,Z267⟩,(R Z1869 u116 116),Z3675,Z4959⟩,⟨⟨Z522,(R (R (R Z7487 u16 16) u80 80) u128 128),Z522,Z522⟩,Z2182,Z4031,(R Z5141 u96 96)⟩,⟨Z1102,(R u49 Z2500 49),(R Z4427 u96 96),(R Z5445 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5754,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1508 29),Z3397,(R (R Z4820 u87 87) u107 107)⟩,⟨⟨(R u103 Z333 103),(R Z7277 u128 128),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1967,Z3741,(R Z4993 u91 91)⟩,⟨(R Z588 u16 16),Z2247,Z4103,(R Z5215 u79 79)⟩,⟨Z1149,(R u49 Z2576 49),(R Z4514 u96 96),(R Z5494 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6764 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1723,Z3465,(R Z4854 u96 96)⟩,⟨⟨(R Z404 u80 80),(R Z7373 u119 119),(R Z404 u80 80),(R Z404 u80 80)⟩,Z2043,Z3823,(R Z5060 u79 79)⟩,⟨(R Z746 u16 16),(R (R (R u45 Z2312 45) u46 46) u61 61),Z4170,(R (R Z5251 u79 79) u91 91)⟩,⟨(R u120 Z1243 120),(R u120 Z2764 120),(R Z4651 u107 107),(R (R (R Z5536 u87 87) u96 96) u107 107)⟩⟩,⟨⟨⟨Z182,(R Z6842 u116 116),Z182,Z182⟩,Z1829,Z3566,Z4916⟩,⟨⟨Z492,(R (R Z7444 u16 16) u80 80),Z492,Z492⟩,(R u120 Z2075 120),Z3878,(R Z5102 u87 87)⟩,⟨Z934,Z2452,(R Z4236 u79 79),(R (R Z5298 u79 79) u107 107)⟩,⟨(R (R Z1355 u89 89) u94 94),(R u62 Z2965 62),Z4746,(R (R Z5602 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5688 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u124 Z1455 124),Z3326,Z4800⟩,⟨⟨Z288,Z7175,Z288,Z288⟩,(R u109 Z1905 109),Z3710,(R (R Z4967 u87 87) u91 91)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z7706 u116 116),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z2186,(R Z4055 u79 79),(R Z5151 u107 107)⟩,⟨Z1114,(R u113 Z2510 113),Z4442,(R Z5454 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5802 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1628 u31 31),Z3418,Z4831⟩,⟨⟨Z357,(R (R Z7299 u16 16) u80 80),Z357,Z357⟩,Z1974,Z3760,(R Z5002 u96 96)⟩,⟨(R Z617 u80 80),Z2260,(R Z4134 u87 87),(R (R (R Z5223 u79 79) u87 87) u91 91)⟩,⟨Z1158,(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4525 u96 96),(R Z5514 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6779 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1760,Z3495,Z4869⟩,⟨⟨(R u65 Z434 65),(R (R Z7412 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u103 Z2058 103),Z3845,(R Z5066 u79 79)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z4202 u79 79),(R (R Z5259 u79 79) u96 96)⟩,⟨(R u29 Z1267 29),(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z4676 u107 107),(R Z5546 u87 87)⟩⟩,⟨⟨⟨Z189,(R Z6862 u128 128),Z189,Z189⟩,Z1833,Z3578,(R (R Z4926 u79 79) u96 96)⟩,⟨⟨Z499,(R (R Z7450 u16 16) u80 80),Z499,Z499⟩,(R (R Z2133 u107 107) u121 121),Z3978,(R Z5106 u87 87)⟩,⟨(R (R (R Z988 u87 87) u91 91) u115 115),(R (R Z2459 u16 16) u46 46),(R Z4322 u91 91),(R Z5422 u87 87)⟩,⟨Z1362,(R u124 Z2988 124),Z4755,(R Z5619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5711 u96 96) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R u29 Z1483 29) u31 31) u61 61),Z3337,Z4806⟩,⟨⟨Z294,(R (R Z7192 u16 16) u80 80),Z294,Z294⟩,Z1924,Z3719,(R Z4972 u87 87)⟩,⟨Z565,Z2211,(R Z4074 u91 91),Z5160⟩,⟨Z1120,(R u49 Z2527 49),Z4450,(R Z5459 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6309 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u49 (R u1 Z1669 1) 49),Z3454,(R Z4839 u91 91)⟩,⟨⟨Z369,(R (R (R Z7306 u16 16) u80 80) u128 128),Z369,Z369⟩,(R u103 Z2010 103),Z3764,(R Z5007 u96 96)⟩,⟨(R (R Z694 u16 16) u46 46),(R u124 Z2284 124),Z4150,(R (R (R Z5229 u79 79) u87 87) u107 107)⟩,⟨(R Z1169 u31 31),(R u49 Z2682 49),(R Z4534 u96 96),(R (R Z5522 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6785 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1765,Z3527,Z4884⟩,⟨⟨Z471,(R (R Z7423 u16 16) u80 80),Z471,Z471⟩,(R u120 (R u103 Z2064 103) 120),Z3861,Z5089⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2360 109),(R (R Z4211 u79 79) u96 96),(R Z5270 u79 79)⟩,⟨Z1316,(R (R u120 (R (R Z2887 u116 116) u119 119) 120) u128 128),(R Z4737 u87 87),(R (R Z5566 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6934 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1837,Z3595,(R (R Z4931 u79 79) u107 107)⟩,⟨⟨Z504,(R (R (R Z7455 u16 16) u80 80) u116 116),Z504,Z504⟩,Z2152,Z3990,Z5117⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z2483 u80 80) u111 111),Z4352,(R Z5431 u91 91)⟩,⟨(R Z1381 u31 31),(R u124 Z3094 124),Z4761,(R (R Z5653 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5663 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1414,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z4771 u79 79)⟩,⟨⟨Z262,(R (R (R Z6945 u16 16) u80 80) u128 128),Z262,Z262⟩,Z1853,Z3618,(R Z4955 u96 96)⟩,⟨⟨Z512,(R (R (R (R Z7478 u16 16) u80 80) u116 116) u128 128),Z512,Z512⟩,(R Z2161 u46 46),Z4022,(R Z5133 u91 91)⟩,⟨Z1065,(R u49 Z2493 49),(R Z4404 u87 87),Z5438⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5732 u96 96) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1505 29),Z3392,(R (R Z4815 u87 87) u96 96)⟩,⟨⟨Z308,(R (R (R Z7201 u16 16) u80 80) u128 128),Z308,Z308⟩,(R Z1950 u46 46),Z3737,Z4986⟩,⟨Z575,Z2243,Z4094,(R (R Z5210 u79 79) u91 91)⟩,⟨(R Z1144 u85 85),(R u113 Z2556 113),(R Z4486 u91 91),Z5476⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6569,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u113 (R u65 Z1701 65) 113),Z3462,(R Z4850 u96 96)⟩,⟨⟨Z380,Z7354,Z380,Z380⟩,(R (R (R u103 Z2029 103) u111 111) u119 119),Z3795,(R Z5042 u107 107)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R u45 Z2302 45),Z4163,(R (R (R Z5247 u79 79) u91 91) u96 96)⟩,⟨Z1209,(R u62 Z2752 62),Z4595,(R (R Z5532 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z6831,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1821,Z3540,(R Z4910 u96 96)⟩,⟨⟨Z481,(R (R Z7439 u16 16) u80 80),Z481,Z481⟩,Z2071,Z3875,Z5095⟩,⟨(R u84 Z920 84),(R u45 Z2395 45),(R (R Z4231 u79 79) u107 107),(R Z5280 u79 79)⟩,⟨Z1330,(R u49 Z2902 49),Z4742,(R Z5598 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5673 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1437 u20 20) u60 60),Z3320,(R Z4777 u79 79)⟩,⟨⟨Z270,(R (R Z7071 u16 16) u80 80),Z270,Z270⟩,(R Z1870 u116 116),Z3677,(R Z4960 u107 107)⟩,⟨⟨Z525,(R Z7551 u128 128),Z525,Z525⟩,Z2183,Z4049,(R (R Z5142 u96 96) u107 107)⟩,⟨Z1105,(R u49 Z2502 49),Z4430,(R Z5447 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5768 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u62 (R u29 Z1509 29) 62),Z3399,(R Z4821 u87 87)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z7294 u16 16) u80 80),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1971,Z3756,(R Z4995 u91 91)⟩,⟨(R Z612 u80 80),Z2249,(R Z4122 u79 79),(R (R Z5216 u79 79) u107 107)⟩,⟨Z1151,(R u49 Z2579 49),(R Z4515 u96 96),(R (R Z5510 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6769,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1749,Z3467,Z4861⟩,⟨⟨(R Z405 u80 80),(R (R Z7400 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,Z2045,Z3825,(R (R Z5062 u79 79) u96 96)⟩,⟨(R (R Z747 u16 16) u31 31),(R u109 Z2314 109),Z4171,(R (R (R Z5252 u79 79) u91 91) u107 107)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R u120 Z2772 120),Z4654,(R (R Z5537 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z6857 u116 116),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1830,Z3572,(R Z4922 u79 79)⟩,⟨⟨Z496,(R (R Z7445 u16 16) u80 80),Z496,Z496⟩,(R u120 Z2076 120),Z3879,(R (R Z5103 u87 87) u91 91)⟩,⟨Z953,(R Z2456 u46 46),(R Z4314 u87 87),(R Z5418 u87 87)⟩,⟨(R (R Z1356 u89 89) u94 94),(R Z2970 u60 60),(R Z4751 u79 79),(R Z5603 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5693 u91 91) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u124 (R u84 Z1459 84) 124),Z3328,(R Z4801 u91 91)⟩,⟨⟨Z289,Z7185,Z289,Z289⟩,(R u109 Z1906 109),Z3715,(R (R Z4968 u87 87) u96 96)⟩,⟨⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R Z7742 u116 116),(R (R (R Z561 u79 79) u91 91) u107 107),(R (R (R Z561 u79 79) u91 91) u107 107)⟩,Z2187,Z4062,Z5152⟩,⟨Z1116,(R u113 Z2517 113),Z4443,(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6173 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1629 u16 16) u31 31),Z3434,(R Z4832 u107 107)⟩,⟨⟨Z360,(R (R Z7300 u16 16) u80 80),Z360,Z360⟩,Z1975,Z3761,(R Z5003 u96 96)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u124 Z2280 124),Z4138,(R (R (R Z5224 u79 79) u87 87) u96 96)⟩,⟨Z1160,(R (R Z2652 u20 20) u60 60),(R Z4527 u96 96),(R (R Z5515 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6781 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1761,Z3496,(R Z4870 u107 107)⟩,⟨⟨(R u65 Z441 65),(R (R Z7414 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 (R u103 Z2059 103) 120),Z3847,(R (R Z5067 u79 79) u107 107)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z2356 109),(R Z4203 u79 79),(R (R Z5261 u79 79) u96 96)⟩,⟨Z1278,(R (R (R Z2811 u39 39) u56 56) u63 63),Z4733,(R Z5552 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6886 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1834,Z3582,(R Z4927 u79 79)⟩,⟨⟨Z501,(R (R (R Z7452 u16 16) u80 80) u128 128),Z501,Z501⟩,Z2136,Z3979,(R (R Z5109 u87 87) u107 107)⟩,⟨(R u84 Z1032 84),(R (R Z2461 u16 16) u46 46),(R Z4326 u96 96),(R Z5424 u87 87)⟩,⟨Z1363,(R (R Z2997 u121 121) u126 126),(R Z4757 u96 96),Z5620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5712 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1501 29),Z3339,(R Z4807 u107 107)⟩,⟨⟨Z296,(R (R Z7193 u16 16) u80 80),Z296,Z296⟩,Z1940,Z3722,(R (R Z4973 u87 87) u107 107)⟩,⟨Z567,(R Z2212 u59 59),(R Z4075 u91 91),Z5173⟩,⟨Z1133,(R u49 Z2531 49),Z4451,Z5466⟩⟩,⟨⟨⟨Z88,(R (R Z6313 u16 16) u80 80),Z88,Z88⟩,(R u49 (R u1 Z1675 1) 49),Z3455,(R Z4842 u91 91)⟩,⟨⟨(R Z374 u16 16),Z7324,(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R (R u103 Z2024 103) u111 111) u119 119),Z3765,Z5022⟩,⟨(R (R Z695 u16 16) u46 46),(R u124 Z2285 124),Z4151,(R (R Z5230 u79 79) u87 87)⟩,⟨(R Z1172 u31 31),(R (R (R Z2731 u85 85) u119 119) u125 125),(R Z4535 u96 96),(R (R Z5523 u87 87) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R (R Z6787 u16 16) u80 80) u116 116),Z141,Z141⟩,(R (R Z1815 u107 107) u115 115),Z3528,(R Z4889 u107 107)⟩,⟨⟨Z472,(R (R Z7427 u16 16) u80 80),Z472,Z472⟩,(R u103 Z2065 103),Z3866,(R Z5090 u91 91)⟩,⟨Z883,(R u109 Z2362 109),(R Z4215 u79 79),(R (R Z5271 u79 79) u107 107)⟩,⟨Z1321,(R (R u120 (R (R Z2888 u116 116) u119 119) 120) u128 128),Z4738,(R Z5567 u87 87)⟩⟩,⟨⟨⟨Z247,(R (R Z6935 u16 16) u80 80),Z247,Z247⟩,Z1838,Z3596,(R Z4932 u79 79)⟩,⟨⟨Z506,(R (R (R Z7462 u16 16) u80 80) u116 116),Z506,Z506⟩,Z2156,Z3998,Z5118⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4369 u87 87),(R Z5432 u96 96)⟩,⟨(R (R Z1382 u31 31) u59 59),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z4762 u107 107),(R (R Z5654 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5665 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1416,(R u62 Z3280 62),(R (R Z4772 u79 79) u91 91)⟩,⟨⟨Z263,(R (R Z7053 u16 16) u80 80),Z263,Z263⟩,Z1859,Z3619,Z4956⟩,⟨⟨Z518,(R (R (R Z7482 u16 16) u80 80) u128 128),Z518,Z518⟩,Z2164,Z4029,(R Z5138 u96 96)⟩,⟨Z1098,(R u49 Z2495 49),(R Z4422 u91 91),(R (R Z5443 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5733 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1506 29),Z3393,(R Z4817 u87 87)⟩,⟨⟨Z314,Z7208,Z314,Z314⟩,Z1951,Z3738,(R (R Z4991 u91 91) u96 96)⟩,⟨Z579,Z2244,Z4095,(R (R Z5211 u79 79) u96 96)⟩,⟨(R (R Z1145 u85 85) u94 94),(R u113 Z2557 113),(R Z4494 u91 91),(R Z5488 u107 107)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6716 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u113 (R u65 Z1704 65) 113),Z3463,(R Z4852 u96 96)⟩,⟨⟨Z382,(R Z7356 u116 116),Z382,Z382⟩,Z2030,Z3799,(R Z5058 u79 79)⟩,⟨(R (R Z722 u77 77) u94 94),(R u45 Z2303 45),(R Z4166 u107 107),(R (R Z5248 u79 79) u91 91)⟩,⟨Z1215,(R u62 Z2754 62),(R Z4597 u107 107),(R (R Z5533 u87 87) u96 96)⟩⟩,⟨⟨⟨Z176,(R Z6833 u116 116),Z176,Z176⟩,Z1824,Z3542,Z4911⟩,⟨⟨Z483,(R (R (R Z7440 u16 16) u80 80) u119 119),Z483,Z483⟩,(R u120 Z2072 120),Z3876,(R Z5096 u107 107)⟩,⟨(R u84 Z923 84),Z2435,(R Z4234 u79 79),(R (R Z5292 u79 79) u107 107)⟩,⟨Z1353,Z2946,Z4744,(R Z5599 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5674 u91 91) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1453 84),Z3323,(R (R Z4778 u79 79) u107 107)⟩,⟨⟨Z282,(R (R (R Z7081 u16 16) u80 80) u128 128),Z282,Z282⟩,Z1871,Z3679,Z4961⟩,⟨⟨Z531,Z7689,Z531,Z531⟩,Z2184,Z4050,(R Z5143 u96 96)⟩,⟨Z1107,(R u49 Z2504 49),Z4431,(R (R Z5448 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5796 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u62 (R u29 Z1510 29) 62),Z3413,(R Z4827 u96 96)⟩,⟨⟨Z353,(R (R Z7295 u16 16) u80 80),Z353,Z353⟩,Z1972,Z3758,(R (R Z4996 u91 91) u107 107)⟩,⟨(R Z613 u80 80),Z2253,(R Z4123 u79 79),(R Z5217 u79 79)⟩,⟨Z1154,(R u49 Z2588 49),(R Z4516 u96 96),(R Z5511 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6771,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1755,Z3489,(R Z4862 u107 107)⟩,⟨⟨(R u1 Z408 1),(R (R Z7408 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,Z2048,Z3830,(R Z5063 u79 79)⟩,⟨(R (R Z748 u16 16) u31 31),(R u109 Z2315 109),Z4172,(R (R Z5253 u79 79) u91 91)⟩,⟨(R u29 Z1255 29),(R u120 Z2773 120),Z4655,(R Z5544 u87 87)⟩⟩,⟨⟨⟨Z185,Z6858,Z185,Z185⟩,Z1831,Z3574,(R (R Z4923 u79 79) u87 87)⟩,⟨⟨Z497,(R (R Z7446 u16 16) u80 80),Z497,Z497⟩,(R u45 Z2084 45),Z3881,(R (R Z5104 u87 87) u96 96)⟩,⟨Z954,(R (R Z2457 u16 16) u46 46),Z4318,(R (R Z5419 u87 87) u91 91)⟩,⟨(R (R Z1358 u89 89) u94 94),(R u124 Z2986 124),Z4753,Z5612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5708 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u29 Z1469 29),Z3333,(R Z4802 u96 96)⟩,⟨⟨Z291,(R (R Z7188 u16 16) u80 80),Z291,Z291⟩,(R u109 (R u103 Z1911 103) 109),Z3716,(R Z4969 u87 87)⟩,⟨⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R Z7797 u116 116),(R (R (R Z563 u79 79) u91 91) u107 107),(R (R (R Z563 u79 79) u91 91) u107 107)⟩,Z2188,Z4070,Z5158⟩,⟨Z1117,(R (R (R u113 Z2521 113) u115 115) u121 121),(R Z4446 u107 107),(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6233 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1630 u16 16) u31 31),Z3451,Z4833⟩,⟨⟨Z363,(R (R Z7302 u16 16) u80 80),Z363,Z363⟩,Z1976,Z3762,(R Z5005 u96 96)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u124 Z2282 124),(R Z4142 u91 91),(R (R Z5226 u79 79) u87 87)⟩,⟨Z1161,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z4530 u96 96) u107 107),(R Z5516 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6782 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1762,Z3498,Z4871⟩,⟨⟨(R u65 Z447 65),(R (R Z7415 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u103 Z2060 103),Z3848,(R Z5068 u79 79)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2357 109),(R (R Z4207 u79 79) u91 91),(R (R (R Z5262 u79 79) u96 96) u107 107)⟩,⟨Z1307,(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z4734 u79 79),(R (R Z5553 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6917 u16 16) u80 80),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1835,Z3589,(R Z4928 u79 79)⟩,⟨⟨Z502,(R (R Z7453 u16 16) u80 80),Z502,Z502⟩,Z2150,(R Z3982 u79 79),(R Z5110 u87 87)⟩,⟨(R u84 Z1036 84),Z2472,Z4350,(R (R Z5425 u87 87) u107 107)⟩,⟨Z1368,(R u124 (R u123 Z3081 123) 124),Z4758,Z5633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5718 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u29 Z1502 29),Z3352,Z4808⟩,⟨⟨Z297,(R (R Z7194 u16 16) u80 80),Z297,Z297⟩,(R Z1946 u46 46),Z3724,(R Z4974 u87 87)⟩,⟨Z568,(R Z2214 u59 59),(R Z4078 u96 96),(R Z5178 u107 107)⟩,⟨Z1140,(R u113 Z2553 113),Z4452,(R Z5467 u107 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6321 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u49 (R u1 Z1678 1) 49),Z3456,(R (R Z4843 u91 91) u107 107)⟩,⟨⟨(R Z377 u16 16),Z7332,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R u103 Z2025 103) u111 111),Z3773,(R Z5023 u107 107)⟩,⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R u124 Z2287 124),Z4154,(R (R Z5236 u79 79) u96 96)⟩,⟨Z1201,Z2734,Z4562,(R (R Z5525 u87 87) u91 91)⟩⟩,⟨⟨⟨Z159,(R (R Z6790 u16 16) u80 80),Z159,Z159⟩,Z1818,Z3531,(R Z4904 u79 79)⟩,⟨⟨Z475,(R (R (R Z7433 u16 16) u80 80) u128 128),Z475,Z475⟩,(R u120 (R u103 Z2066 103) 120),Z3868,(R Z5091 u96 96)⟩,⟨(R Z906 u20 20),(R u109 Z2364 109),(R Z4219 u79 79),(R Z5272 u79 79)⟩,⟨Z1322,(R u120 (R (R Z2889 u116 116) u119 119) 120),(R Z4739 u91 91),(R (R Z5572 u87 87) u107 107)⟩⟩,⟨⟨⟨Z250,(R (R Z6938 u16 16) u80 80),Z250,Z250⟩,Z1845,Z3614,(R Z4952 u87 87)⟩,⟨⟨Z507,(R (R (R Z7468 u16 16) u80 80) u116 116),Z507,Z507⟩,(R Z2157 u46 46),(R Z4006 u96 96),Z5122⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4370 u87 87),Z5433⟩,⟨(R (R Z1383 u31 31) u59 59),(R u62 Z3169 62),Z4763,(R (R Z5656 u91 91) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15919 ok15919)
