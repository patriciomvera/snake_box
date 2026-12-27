import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 7046897705) (lf 136353669906516) (lf 7046897705) (lf 7046897705)) (node (lf 5839069255) (lf 9150539935839179931724) (lf 5839069255) (lf 5839069255)) (node (lf 16443580645) (lf 747672312182259720) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111943) (lf 3522881) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583834159) (lf 138550143057966) (lf 7583834159) (lf 7583834159)) (node (lf 114912724082829) (lf 1098963530625744908) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 9395961868) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670533) (lf 3277175) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 8855337961075482624028) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 891802896575283236) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306159701) (lf 101166076067876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12886196380) (lf 109962437656616) (lf 12886196380) (lf 12886196380)) (node (lf 4362575917) (lf 7822284272944942678060) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 16845946950) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968232630) (lf 1044943972181147718) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 2483101701) (lf 3326229) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 112160655638556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 1130484879457419272) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 9002902895471056437256) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 138550679928886) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 85221681332238) (lf 7449665551) (lf 7449665551)) (node (lf 7584210991) (lf 114358739402766) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044238822162438) (lf 3441023) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 8855220874082240544808) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 1044926383417786406) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 107763280150566) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517413499013) (lf 98967723868206) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 7896026214343152943150) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 138005219033176) (lf 794719) (lf 794719)) (node (lf 13872496543862660726840) (lf 130855843250256) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 131951999451166) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745161) (lf 1044920334828765192) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139051561) (lf 5534662810227242549260) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 918820095354028164) (lf 3375457) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 138551887888456) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1130504671472320532) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341934) (lf 114359142055956) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 253979) (lf 1835104) (lf 253979) (lf 253979)) (node (lf 136902151184567) (lf 7822338313941447966760) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348809) (lf 1130534360702631992) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618382004) (lf 108863999754296) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10847144912193109417990) (lf 136351522422836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114341567) (lf 9150539922645040398388) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1130537662861443182) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 15972810860) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 139649252048936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 747682759690207244) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132506789388457) (lf 91268860657676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1130504671606538262) (lf 16309215443) (lf 16309215443)) (node (lf 16175186152) (lf 82470620561430) (lf 16175186152) (lf 16175186152))) (node (node (lf 1302559) (lf 92369580261406) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 9372026945722454507560) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 1130537660042870852) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 936856480538820676) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 31338833174565) (lf 138551351017536) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940565911115726917) (lf 8855337980866691924032) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1990885) (lf 666607518889443336) (lf 1990885) (lf 1990885)) (lf 14093884496544902398014)))) (node (node (node (node (lf 155659) (lf 3211529) (lf 155659) (lf 155659)) (node (lf 92919941079177) (lf 138554572243056) (lf 92919941079177) (lf 92919941079177)) (node (lf 118210990497927) (lf 9298122900026426048596) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 8560117987306438590472) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 3227973) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583834153) (lf 109963242962996) (lf 7583834153) (lf 7583834153)) (node (lf 990906280989769924) (lf 16845471756) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792478797) (lf 135249326424076) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954848892909928580) (lf 3187075) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 7822338308443889827870) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 90170356236324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 114360215797796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15033958556) (lf 138549740404776) (lf 15033958556) (lf 15033958556)) (node (lf 8389107765) (lf 8855337969871575646252) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1130531063778312272) (lf 8389369885) (lf 8389369885)) (node (lf 2039929) (lf 13288439878) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 131951865233436) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 747682759421771784) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 936823496532164616) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 3359063) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579221) (lf 116561118134336) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407022094) (lf 137998239629326) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735087) (lf 127552879132686) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532435) (lf 1277980) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542185) (lf 7379517376979811090472) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 1130534359494672422) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028069) (lf 1044926379995103270) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 810742502202318980) (lf 112161863598126) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4362592303) (lf 9371765740242601426990) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 2056280) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 15570108504) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 95668786282536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035271) (lf 1130534357481406472) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 639588118806249484) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828892453707908) (lf 3514795) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973625493) (lf 131955086458956) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898653896) (lf 137998642118676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 127553281785876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269907) (lf 2080894) (lf 1269907) (lf 1269907)) (node (lf 136901614280873) (lf 9371864816135868874792) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769429) (lf 16845832248) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 1044936275599753272) (lf 2023543) (lf 2023543))) (node (node (lf 100616656707719) (lf 109963377180726) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457315920) (lf 16846323828) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675347548) (lf 135256305746036) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 109962706092076) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 1130511268005314572) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 882782498684698636) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 3260781) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 138554572243056) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 137998776336406) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175136976) (lf 10067214358) (lf 16175136976) (lf 16175136976))) (node (node (lf 86441664369572064459407374) (lf 105563719991326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 16845930564) (lf 2056415) (lf 2056415)) (node (lf 136905775440087) (lf 107759388000324) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 2751782921) (lf 117661166649416) (lf 2751782921) (lf 2751782921)) (node (lf 117111747322053) (lf 8855355995265201438784) (lf 117111747322053) (lf 117111747322053)) (node (lf 133056612319460) (lf 6789140484234552836104) (lf 133056612319460) (lf 133056612319460)) (lf 1148555360443678942)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 139654889193596) (lf 128104447402121) (lf 128104447402121)) (node (lf 117661167575174) (lf 9298276023513268551766) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449944167) (lf 882780299661443080) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667114024) (lf 139650057355316) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 990904631520952460) (lf 1130494775464869902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722466349) (lf 90169483231246) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954862087519248516) (lf 3416479) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 7084324435803647606824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254343) (lf 16845668388) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 1044925280752042020) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10773348923201055662084) (lf 109962706092076) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953559221) (lf 9371864818334892130348) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1130538760359821392) (lf 15101304989) (lf 15101304989)) (node (lf 66528440295513) (lf 1044949469739286608) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 882790748243132424) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 9127526408) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3277145) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 136352327729216) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 1130538755930636302) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 738671709997269012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 1425454) (lf 118209782210711) (lf 118209782210711)) (node (lf 94300641436780481776877608) (lf 8855301938875533361192) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 999917328870719638) (lf 11141341222) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205941) (lf 127554489745446) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1026919682631049348) (lf 136351119769646) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4228309023) (lf 7379517383576880857140) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 1130537662458789992) (lf 8523603999) (lf 8523603999)) (node (lf 1121531563521933496) (lf 1108019656671527000) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1543626759) (lf 3309863) (lf 1543626759) (lf 1543626759)) (node (lf 846771849111306380) (lf 109962437656616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455598217) (lf 9127026696) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 82472767504396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460773) (lf 117661971955796) (lf 134702859460773) (lf 134702859460773)) (node (lf 131956429430984) (lf 1130534358286712852) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211025) (lf 91269531746326) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606868) (lf 98966515908636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1116994424628740264) (lf 9298113868637915480104) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 12691900403601495457864) (lf 107762542116932) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528440148023) (lf 12348915768) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127005875298439) (lf 136351656640566) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575929) (lf 9298023804341949300790) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 6051171642093026263048) (lf 843877) (lf 843877)) (lf 139105000128732))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 131952938975276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162635) (lf 85221547114508) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579048063176) (lf 891789697939456012) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610133) (lf 1130537656955863062) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 747687704002871332) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095695) (lf 136350046027806) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 9297969755648862617644) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 138001997561926) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 127556503011396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57727112241161) (lf 138551887888456) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 9372081002112122585152) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 738665112927502344) (lf 7047258181) (lf 7047258181)) (lf 9408965512754617893054)))) (node (node (node (node (lf 80273610948740) (lf 3293453) (lf 80273610948740) (lf 80273610948740)) (node (lf 128105521160329) (lf 95667980976156) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 1130480481410842632) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 7674737322161552801800) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 3342663) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 116560447045686) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 1130511268139532302) (lf 5436399631) (lf 5436399631)) (node (lf 1957999) (lf 8781532962685419290638) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371463) (lf 3539325) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653868811560468630) (lf 9297933724652820332584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 1130511269750145062) (lf 65427317907527) (lf 65427317907527)) (node (lf 112434528969722038816768052) (lf 134151425392676) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95119098552453) (lf 131952938975276) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 9371909854331165917228) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 138004279394392) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 8781695128555888640080) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 109961766567966) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 936833943771676680) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 9127690248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 3473755) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740197) (lf 116561655005256) (lf 101716973740197) (lf 101716973740197)) (node (lf 7584096337) (lf 16845488142) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788374758) (lf 882786896731209748) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 963870385950048390) (lf 1638472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 8855337967672552390696) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1130512370469748792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 882806687940509752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10846928735012546469894) (lf 105565196386356) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8523341855) (lf 8855337974269622157364) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 138004682096748) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 15570141288) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 4764917767) (lf 4764917767)) (node (lf 7449468971) (lf 123156577386536) (lf 7449468971) (lf 7449468971)) (node (lf 936859236700815496) (lf 698136016963354636) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915945) (lf 738667311950757900) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95667109314694) (lf 3228009) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 139652204838996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12470512451469814947858) (lf 10403086356) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7584161873) (lf 101165136543766) (lf 7584161873) (lf 7584161873))) (node (node (lf 14832345229) (lf 131951865233436) (lf 14832345229) (lf 14832345229)) (node (lf 516123) (lf 8855446054063609479208) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 138001863508036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 7674737355146901635140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1035927981128999046) (lf 112163071557696) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1613893) (lf 9298059833138968330294) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 639585921125171208) (lf 942187) (lf 942187)) (lf 1139548161054572732))) (node (node (node (lf 9740205152082650513412) (lf 3375425) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362461229) (lf 112161863598126) (lf 4362461229) (lf 4362461229)) (node (lf 59928551661581) (lf 85221547278348) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 936825695555420172) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 99516339626131) (lf 3342709) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 7527046286976412385308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 747687708499165220) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 7231952429390097743908) (lf 16309182643) (lf 16309182643))) (node (node (lf 12953313437) (lf 95668786282536) (lf 12953313437) (lf 12953313437)) (node (lf 2056363) (lf 7896026213243641315372) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1130534361642156102) (lf 6510321749) (lf 6510321749)) (node (lf 140204310192311) (lf 135253084520516) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338833158153) (lf 136353133035596) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649892996) (lf 8855401035659521736776) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693605) (lf 7231871349203642138632) (lf 7315693605) (lf 7315693605)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 7046766601) (lf 138552693194836) (lf 7046766601) (lf 7046766601)) (node (lf 5839052807) (lf 9298239989218691383372) (lf 5839052807) (lf 5839052807)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477))) (node (node (lf 92368171745412) (lf 3547567) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362444841) (lf 139649654702126) (lf 4362444841) (lf 4362444841)) (node (lf 112713566560397) (lf 1130537656284774412) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 127552744914956) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 3342711) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505339063) (lf 7822338307344378200092) (lf 135802505339063) (lf 135802505339063)) (node (lf 990909030104334484) (lf 1130512369127571492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329415253) (lf 882795692824231972) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15033680028) (lf 112161460944936) (lf 15033680028) (lf 15033680028)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 114359611883600) (lf 6241820701) (lf 6241820701)) (node (lf 9150697582724241866934) (lf 1071965570348023878) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 116558702215196) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852103) (lf 1130485978969063432) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 108860778528776) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932933) (lf 3293523) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308920467) (lf 139650191573046) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879407054918) (lf 137998239465486) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735147) (lf 78072574050318) (lf 8523735147) (lf 8523735147))) (node (node (lf 10256777044239291965446) (lf 3473791) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953558569) (lf 7379508369780556333096) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 1130531060959739942) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 108862791794726) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229502117) (lf 100067235512366) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091037) (lf 8264961095818015064110) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 720923) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554793) (lf 134154378182736) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 136350046027806) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 1130531058946473992) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 6051171644292049518604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891447050372) (lf 3408225) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 139651399532616) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 882790749048438804) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144045712696983726) (lf 81371108933652) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 221195) (lf 1966192) (lf 221195) (lf 221195)) (node (lf 136901614297257) (lf 8855355982071061905448) (lf 136901614297257) (lf 136901614297257)) (node (lf 66526963769431) (lf 1130537659237564472) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150688575524852891828) (lf 936849883469054008) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 100617059377319) (lf 138550545711156) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 9298113875234985246772) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1130538762373087342) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056435) (lf 16375513196) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 95669054717996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 630859) (lf 1130494775330652172) (lf 630859) (lf 630859)) (node (lf 136904835899593) (lf 7674674273965792755724) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570207763) (lf 3457387) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 131956428636256) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 1130511268676403222) (lf 14430134419) (lf 14430134419)) (node (lf 132507124957392) (lf 10067050518) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10551960965571011592206) (lf 95668115193886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 9372062974519473537064) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1107993270875504708) (lf 1810587) (lf 1810587)) (node (lf 140204444672231) (lf 8560226106682844512324) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 22542605918217) (lf 139650862661696) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940561512800755716) (lf 9150485886046581620800) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925351) (lf 81372987424776) (lf 1925351) (lf 1925351)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1161938600137375748) (lf 3227913) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104447402149) (lf 139654083887216) (lf 128104447402149) (lf 128104447402149)) (node (lf 127007083520135) (lf 9371909876321398472788) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 101164197019656) (lf 15369543845) (lf 15369543845))) (node (node (lf 109962438189190) (lf 3260741) (lf 109962438189190) (lf 109962438189190)) (node (lf 1369129474180087848) (lf 116560312827956) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8117504253868195217548) (lf 1130485979371716622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 7305586271203111387150) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968418967) (lf 9371909846634584522782) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653250196) (lf 1071946881670430756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727597867061) (lf 1044925280483475492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 7822338316140471222316) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 138002668814416) (lf 15101305045) (lf 15101305045)) (node (lf 66528440393833) (lf 130855172161606) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616842) (lf 136349911810076) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121271134789642) (lf 3424599) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 64325255864371) (lf 117660629778496) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920488879004368910) (lf 1071941932995690510) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140203907735787) (lf 130851414065166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145171) (lf 1294366) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524816023605) (lf 7896026211044618059816) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068439) (lf 1098969578946330662) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104933028053) (lf 91266713583654) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1026919682631073957) (lf 116559910174766) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362592287) (lf 8855337970971087274030) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 138004279427176) (lf 6376054815) (lf 6376054815)) (node (lf 136905708437736) (lf 134148204101720) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 1543577607) (lf 1543577607)) (node (lf 103365704237220) (lf 98967321215016) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912455614601) (lf 1098963530357309448) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 639588120148426764) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 136353133035596) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 1044920335634071572) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584211053) (lf 130851816718356) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269899) (lf 92369446043676) (lf 1269899) (lf 1269899)) (node (lf 136902151184553) (lf 7896161319033439420456) (lf 136902151184553) (lf 136902151184553)) (node (lf 66526963769417) (lf 891820488761327684) (lf 66526963769417) (lf 66526963769417)) (node (lf 69827109511283) (lf 1098979471933505592) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 100617059360903) (lf 112162400469046) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 7379562420672666271798) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401323098192) (lf 16846340214) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14020088513050675216444))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 112161729380396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772246155) (lf 891797947766325260) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803241) (lf 8560172032700990390284) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 139654083887216) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133264076869) (lf 1130531059885998102) (lf 51133264076869) (lf 51133264076869)) (node (lf 1990771) (lf 134150485868566) (lf 1990771) (lf 1990771))) (node (node (lf 10671546511) (lf 112160789856286) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 7379508371979579588652) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 936857584546742342) (lf 1826971) (lf 1826971)) (node (lf 136905775440055) (lf 1098986069003272260) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7046766631) (lf 123158724870216) (lf 7046766631) (lf 7046766631)) (node (lf 125907840344261) (lf 8855392024062220468288) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (lf 1148555360443678910)))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 86871887822876) (lf 101716168319113) (lf 101716168319113)) (node (lf 126457260597382) (lf 137997836312584) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986815079) (lf 8560172030501967134728) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 3211591) (lf 2885804043) (lf 2885804043)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 990906280989720716) (lf 828747553117241358) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68726792429645) (lf 8560036925811680657422) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7379472340983537303592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 828753601303609382) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676557187077582389332) (lf 127554355527716) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10773348927599102173188) (lf 112161729380396) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559213) (lf 8855392013067104190508) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 13959913552) (lf 14832804045) (lf 14832804045)) (node (lf 66528440295481) (lf 114356457766992) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1044909887589253128) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 3342681) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 138551351017536) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965261) (lf 9529679886) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 90169885884436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 819742003734659206) (lf 1474612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11511308765289750364200) (lf 7527172394363048755240) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1108007568553951382) (lf 16845684774) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641074869) (lf 11140956198) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 7379562419573154644020) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1130538761970434152) (lf 15101321431) (lf 15101321431)) (node (lf 136905708339384) (lf 16375513176) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 2617368583) (lf 2617368583)) (node (lf 103365704188044) (lf 112161460944936) (lf 103365704188044) (lf 103365704188044)) (node (lf 128106595131529) (lf 10402988040) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 6789140486433576091660) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 131955623329876) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 1098963531162615828) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 7305739397988488773654) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10478164998020038606860) (lf 100066027552796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1116998273120780456) (lf 9371900844932887904296) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12691900407449987481672) (lf 138001863344196) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826975260759) (lf 130854232637496) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 819750800968704134) (lf 138550679928886) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1441187619047702584) (lf 7896107283534492270646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 6124958618387998687240) (lf 942181) (lf 942181)) (lf 139105000128700))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 136350985551916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162629) (lf 137998105247756) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063144) (lf 8560181039900245147660) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 7379454319987958022172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1130538756467507222) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 8560036937906308562980) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579343) (lf 138549069316126) (lf 14966579343) (lf 14966579343)) (node (lf 1466523) (lf 9371756731943835041836) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1044943975603830854) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 13154222148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825541157) (lf 139651399532616) (lf 3825541157) (lf 3825541157)) (node (lf 117111747289221) (lf 8855355999663247949896) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 9002749773083725561864) (lf 7047258149) (lf 7047258149)) (lf 3162371)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 100066027552796) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453701) (lf 698136016694919176) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 891787498916200456) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 117659958689846) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 891797947900542990) (lf 7449747471) (lf 7449747471)) (node (lf 69826572574823) (lf 107761669537806) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 9371720700947792756776) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1130512369261789222) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187076642734132) (lf 7231952430489609371686) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 125905692598437) (lf 136350985551916) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058205) (lf 8855446056262632734764) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 16845209688) (lf 14832738461) (lf 14832738461)) (node (lf 66528305946681) (lf 127557308317776) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 11074117765) (lf 11074117765)) (node (lf 7315234859) (lf 112160789856286) (lf 7315234859) (lf 7315234859)) (node (lf 57730333810761) (lf 1130517864806744072) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 130851011411976) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3490139) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740181) (lf 117661166649416) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 1130485979774369812) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017710) (lf 107762072190996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386419851398) (lf 1671244) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107974313) (lf 9150485872852442087464) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 138001058037816) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 107764488110136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10847144912193109426215) (lf 109963242962996) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12953575607) (lf 9150485879449511854132) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 138005084799084) (lf 14967038111) (lf 14967038111)) (node (lf 1040507) (lf 130857453863016) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 4765048839) (lf 4765048839)) (node (lf 3154436111) (lf 131952670539816) (lf 3154436111) (lf 3154436111)) (node (lf 8560226109437932765320) (lf 1130481581190922252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 90169349013516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95668115988618) (lf 3260777) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002839869819446395028) (lf 131955757547606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 16845537300) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992464) (lf 107762206408726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 103914386137229) (lf 136349911810076) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 9150593959243499175976) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1071964473856475204) (lf 1827037) (lf 1827037)) (node (lf 113038991888536552793096246) (lf 891820484265033796) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1035927981531652230) (lf 116561118134336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734412161093) (lf 9150548930943806783542) (lf 46734412161093) (lf 46734412161093)) (node (lf 1594336947366314084) (lf 8781289765007005958152) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2089087))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583686701) (lf 117659421818926) (lf 7583686701) (lf 7583686701)) (node (lf 100344237589254090412032012) (lf 137998105411596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052578913616040) (lf 114358605185036) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117108525670547) (lf 3162487) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 9297933718055750565916) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1130494776941264932) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 828752497295687716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15100797085) (lf 98967321215016) (lf 15100797085) (lf 15100797085)) (node (lf 2056347) (lf 9371765739143089799212) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 1130537660177088582) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 936857580050448454) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57728185999397) (lf 138552156323916) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276696404100) (lf 9150548940839411433544) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852564549) (lf 7674593206973476683784) (lf 7852564549) (lf 7852564549)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 57728185999369) (lf 139652204838996) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504451858438) (lf 8855401042256591503444) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241445) (lf 7231952413996934955016) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 3178821) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583670313) (lf 100067638165556) (lf 7583670313) (lf 7583670313)) (node (lf 121510062301381) (lf 1107970729880502284) (lf 121510062301381) (lf 121510062301381)) (node (lf 1126030764498567338) (lf 9396125708) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 117110136283269) (lf 3424633) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 8855392004271011168284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 90170356072484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415221) (lf 107763145932836) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 123158188507292) (lf 123156577386536) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 8855301941074556616748) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 138002668650576) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957162926262) (lf 13288276038) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1409392645) (lf 3277079) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962452104) (lf 117658213859356) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874311) (lf 738675560167014408) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 936823495189987336) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3342675) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089971177462849682) (lf 109964048269376) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12322848423588385046542) (lf 1044920335231418382) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735143) (lf 1071934784022446094) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546408279781031942) (lf 3506559) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023607) (lf 7822230227550390878248) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164759) (lf 137999850242086) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 8560226090190170095654) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125905692565637) (lf 105564793733166) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 8855256906177794457646) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1269848) (lf 6510338079) (lf 6510338079)) (node (lf 136905775554745) (lf 135253889826896) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 138549069316126) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 137997836976136) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 6124958620587021942796) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 918828892453707914) (lf 3440993) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103916265447573) (lf 116561923440716) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 1130511268542185492) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 9932832788) (lf 1974385) (lf 1974385))) (node (node (lf 1286299) (lf 2031736) (lf 1286299) (lf 1286299)) (node (lf 106115288703145) (lf 9150503887250951602216) (lf 106115288703145) (lf 106115288703145)) (node (lf 66526426882121) (lf 1130538758749208632) (lf 66526426882121) (lf 66526426882121)) (node (lf 9298262528114529304756) (lf 8560226100085774745656) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96218610196615) (lf 139650057355316) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 9150548929844295155764) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 16846274670) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056427) (lf 16509747308) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3195187) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 100067101294636) (lf 96218744414351) (lf 96218744414351)) (node (lf 7181279307) (lf 828747552983023628) (lf 7181279307) (lf 7181279307)) (node (lf 136904835899561) (lf 101164465455116) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570224147) (lf 3195245) (lf 5570224147) (lf 5570224147)) (node (lf 34638441930791) (lf 138553498501216) (lf 34638441930791) (lf 34638441930791)) (node (lf 1089988771796639890) (lf 1130512368188047382) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16175186128) (lf 1044917584170647574) (lf 16175186128) (lf 16175186128))) (node (node (lf 10551960982613777399830) (lf 98966650126366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 6641611587432091074604) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130538759554515012) (lf 1827027) (lf 1827027)) (node (lf 140204444672215) (lf 114362363281476) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 57727112241189) (lf 112163608428616) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910847266820) (lf 9298059838636526469184) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990887) (lf 675614718144200712) (lf 1990887) (lf 1990887)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 138555109113976) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023044231) (lf 9298239993616737894484) (lf 127008023044231) (lf 127008023044231)) (node (lf 1099005867796758692) (lf 7305793433487435923464) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 109962438189188) (lf 3293509) (lf 109962438189188) (lf 109962438189188)) (node (lf 11216124835161132335144) (lf 131953475846196) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 936861435992506508) (lf 738675560569667598) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930637) (lf 82472901722126) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954862087049461892) (lf 3375485) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 6420241649148895789096) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1107975678689460260) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 90167201955876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29140078370853) (lf 95669054717996) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 8855355984270085161004) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 1130534362313244752) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393817) (lf 134153707094086) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 138548935098396) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 828747552714588168) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1044909887320686600) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136196747268) (lf 3178841) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 123158187999296) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 1130534357884059662) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 82473304375316) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 1376296) (lf 100615985488007) (lf 100615985488007)) (node (lf 66524279119913) (lf 9150404808059149271080) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 1130537658029604902) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028021) (lf 11140792358) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1026915284316102788) (lf 123156980039726) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8523358271) (lf 9371846805035894243374) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 1071984265065775208) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933496) (lf 884824) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 2617319431) (lf 2617319431)) (node (lf 95119165653132) (lf 100066832859176) (lf 95119165653132) (lf 95119165653132)) (node (lf 128106595147913) (lf 1130537656016338952) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 6051198665889813790732) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3154370575) (lf 3162467) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025301) (lf 138552156323916) (lf 134702591025301) (lf 134702591025301)) (node (lf 131955422757064) (lf 1130531059751780372) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913489) (lf 134150351650836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 864792845495992488) (lf 8855392010868080934952) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 103972048137830297584173128) (lf 1130512371275055172) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 69827109511255) (lf 1107986671322464312) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 7527136373262611120182) (lf 17114325151) (lf 17114325151)) (node (lf 15101321425) (lf 7674476113383164837896) (lf 15101321425) (lf 15101321425)) (lf 14020088513050138345532))) (node (node (node (lf 13355901063) (lf 3178809) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 116559775957036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128656552321162) (lf 1130512367516958732) (lf 128656552321162) (lf 128656552321162)) (node (lf 132506789159081) (lf 882782500026875916) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013723795) (lf 3342701) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 138555109113976) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610181) (lf 137998776500246) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 135249997512726) (lf 7986913395) (lf 7986913395))) (node (node (lf 12819095703) (lf 116558836432926) (lf 12819095703) (lf 12819095703)) (node (lf 1564827) (lf 7527082324569524437036) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1130517868967493702) (lf 1728715) (lf 1728715)) (node (lf 136905775308983) (lf 13154058308) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 31338833174537) (lf 131954818023496) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 9150548936441364922432) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 738665111585325064) (lf 7315726437) (lf 7315726437)) (lf 1148555360443547838)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 92369446043676) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789254) (lf 138004682096667) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274567) (lf 882780301003620360) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 3691405331) (lf 109963377180726) (lf 3691405331) (lf 3691405331)) (node (lf 5436432455) (lf 1130504671069667342) (lf 5436432455) (lf 5436432455)) (node (lf 68726792233005) (lf 91268994875406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 30238650327059) (lf 3473789) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 7527046293573482151976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254295) (lf 1130504672680280102) (lf 65426915254295) (lf 65426915254295)) (node (lf 112434676557187077582389300) (lf 11006738468) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10773348927599370608644) (lf 116559775957036) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559197) (lf 9298113870836938735660) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 16846028880) (lf 16980353237) (lf 16980353237)) (node (lf 66528440164409) (lf 13959364688) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 100066161770526) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 891797947497889800) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 127552476479496) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 3359067) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 139650862661696) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 10403037198) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485231) (lf 91269397528596) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963857191810515078) (lf 1490998) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11511308769138242404392) (lf 7822320299542938452008) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1108003719927611542) (lf 882806692436803640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461525) (lf 130853024677926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30239724216359) (lf 139649654702126) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 8855301945472603127860) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 15570526312) (lf 17114603743) (lf 17114603743)) (node (lf 136905574121656) (lf 16509747288) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 9127813128) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 7231862344203410636812) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783713206178758790) (lf 3178857) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 136353669906516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 1130537656821645332) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 828744800714293270) (lf 7584194665) (lf 7584194665))) (node (node (lf 85837127663780156267462668) (lf 109961632350236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1116998273120764072) (lf 8855401018067335692328) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 9076897063737167347768) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1035927981531660455) (lf 139650191573046) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12953575609) (lf 8855337975369133785142) (lf 12953575609) (lf 12953575609)) (node (lf 876647) (lf 639585919782993928) (lf 876647) (lf 876647)) (lf 1139548161054572732))) (node (node (node (lf 1188972292462395396) (lf 3391803) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8781505959233624260750) (lf 138550008840236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 1044920335097200652) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 891789699281633292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801187861) (lf 3195253) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 8855193845887406506012) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 10403102742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 747687705345048612) (lf 16577880275) (lf 16577880275))) (node (node (lf 122606218043535) (lf 139648580960286) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056371) (lf 7084369473998944649260) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1130531063107223622) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 130855037943876) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2751766537) (lf 116561923440716) (lf 2751766537) (lf 2751766537)) (node (lf 1026937276964864197) (lf 7896161336625625464904) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852630117) (lf 90169080578056) (lf 7852630117) (lf 7852630117)) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 3195157) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468516) (lf 105563585773596) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 1130481580922486792) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 8560181037701221892104) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3539277) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 131953610063926) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 1130512367651176462) (lf 7449698375) (lf 7449698375)) (node (lf 8523751535) (lf 891790797451083790) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256632915856606773254) (lf 3383707) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 6715398561528040243240) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 1130517866820010022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028083) (lf 8560118003799113007142) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99517145063557) (lf 138550008840236) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 138004682096728) (lf 16980353181) (lf 16980353181)) (node (lf 66527500640313) (lf 1071971067906326608) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 116558836432926) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852041) (lf 85221278679048) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243913) (lf 134149546344456) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552966797) (lf 3539291) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 131954818023496) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 747682760227078164) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 108861583835156) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551422750854) (lf 1736788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136901614297269) (lf 9298059825442386935848) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106603593) (lf 1130531062167699512) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298276040563618513108) (lf 891813887195267128) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10847144907794660253702) (lf 116560312827956) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953575599) (lf 8855355988668131672116) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 1269868) (lf 17114587295) (lf 17114587295)) (node (lf 1007723) (lf 134155988795496) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (node (lf 1044945627757707400) (lf 698139315498287116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803301) (lf 7305658327697637818380) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95668115988614) (lf 3309929) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 136353804124246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 738675561106538518) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074449) (lf 108861718052886) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506572181645) (lf 138548935098396) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558540946620442) (lf 9150666016837537234984) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (node (lf 140204444672243) (lf 8560181070686570725444) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1384489) (lf 131954281152576) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 7527172407557188288576) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 9002650693891923230728) (lf 1892581) (lf 1892581)) (lf 14093884496544902529118))) (node (node (node (lf 1188989886728839174) (lf 3440961) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 4362461225) (lf 131953073193006) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939109294114947084) (lf 1071941932861472780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1044912086343942156) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 3211639) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957911) (lf 9371765730346996776988) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 828752501791981604) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 15101075615) (lf 100066832859176) (lf 15101075615) (lf 15101075615)) (node (lf 9224227824150015983770) (lf 7379562415175108132908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 1130538759688732742) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363734) (lf 8560226107782356140102) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 57727112224777) (lf 139651667968076) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276964839556) (lf 9298122893429356281928) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7852564517) (lf 747672310840082440) (lf 7852564517) (lf 7852564517)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 155655) (lf 155655)) (node (lf 101716168335525) (lf 136355548954736) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023060679) (lf 9150548947436481200212) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 828737104132898824) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812293645844612) (lf 3195205) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583834157) (lf 105565196386356) (lf 7583834157) (lf 7583834157)) (node (lf 114912724033677) (lf 10403020812) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 134149814779916) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 810733704834072708) (lf 3449251) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 1044925283906158628) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 64329148440629) (lf 108862657576996) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 15033958558) (lf 131952670539816) (lf 15033958558) (lf 15033958558)) (node (lf 4094074909) (lf 7527172396562072010796) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1044949473161969744) (lf 6241755165) (lf 6241755165)) (node (lf 9372058511608756486326) (lf 127556637229126) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1130493675550572552) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797112474035109892) (lf 3539285) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407054862) (lf 1130531059349127182) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 69826438291503) (lf 9530179598) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615985488019) (lf 3539327) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524279136297) (lf 8855247895680004816936) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068487) (lf 1071947981182058534) (lf 135804653068487) (lf 135804653068487)) (node (lf 134706483601589) (lf 114360350015526) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229436549) (lf 109962840309806) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592311) (lf 9150404811357684154414) (lf 4362592311) (lf 4362592311)) (node (lf 778327) (lf 1007704) (lf 778327) (lf 778327)) (node (lf 136905775456441) (lf 127550597431384) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 3326245) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 139648580960286) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 1071941932593037320) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 7305550241306580729868) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7527046286980775231620) (lf 3490145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702859493557) (lf 117661435084876) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353737) (lf 1130512368053829652) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 1044916484659019796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302683) (lf 2064508) (lf 1302683) (lf 1302683)) (node (lf 136902151184565) (lf 9298077839840896450600) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287332425) (lf 12349300792) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298276040562678857908) (lf 114361557975096) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 127005338443943) (lf 105565330604086) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325175) (lf 8855446060660679245876) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 1130538762775740532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072701) (lf 134156391448686) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 105564659515436) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772262603) (lf 882790748511567884) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 7305793435686459179020) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 136355548954736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1130517865746268182) (lf 1744981) (lf 1744981)) (node (lf 132507124957392) (lf 127553416003606) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10551960982613777399822) (lf 100066161770526) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 7527055302971760164908) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 13154607172) (lf 1827019) (lf 1827019)) (node (lf 140204444672183) (lf 1044942872669519940) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3825541159) (lf 116561655005256) (lf 3825541159) (lf 3825541159)) (node (lf 11953940565911115702276) (lf 9371846814931498893376) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1990891) (lf 82472499068936) (lf 1990891) (lf 1990891)) (lf 140204310388959)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 139654620758136) (lf 128105521160359) (lf 128105521160359)) (node (lf 126458200129735) (lf 9371954913417183887446) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892455) (lf 7674728314962298044424) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 1369155862459154472) (lf 136351522422836) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 990906280989769868) (lf 747682759824424974) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930605) (lf 6125057700878335901710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 6641602578033813061672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587159) (lf 11007123492) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329300533) (lf 11006574628) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10773348927599370633253) (lf 105564659515436) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 8389107741) (lf 9298077842039919706156) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 1130537660848177232) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393785) (lf 135253218738246) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 139648446742556) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 1130504670667014152) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 74774039166984) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121271134789636) (lf 3211609) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 31339638464533) (lf 131954281152576) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 1130537656418992142) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 6789140490831622602772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532423) (lf 1409068) (lf 118208171532423) (lf 118208171532423)) (node (lf 66524816023593) (lf 7379562412976084877352) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553951430) (lf 1130538757541249062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205973) (lf 1044926380263669798) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026919682362613892) (lf 131953073193006) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4228309039) (lf 8855355985369596788782) (lf 4228309039) (lf 4228309039)) (node (lf 778271) (lf 1130534363923857512) (lf 778271) (lf 778271)) (node (lf 136905708437688) (lf 15972810840) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 4764803079) (lf 4764803079)) (node (lf 103365704237196) (lf 105564391079976) (lf 103365704237196) (lf 103365704237196)) (node (lf 128107132035269) (lf 1130538755527983112) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 7305577262904345001996) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961448981879698046982) (lf 3195235) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 139651667968076) (lf 103915996881045) (lf 103915996881045)) (node (lf 131956429430988) (lf 137998642282516) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211049) (lf 90170020102166) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164980977407000588) (lf 95667980976156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1116998273120780468) (lf 9150539916047970631720) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12691900407449987498068) (lf 936856485035114564) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 69827109511223) (lf 12348751928) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005338427527) (lf 131953610063926) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 76974940848136) (lf 123709958095056) (lf 123709958095056)) (lf 114852565098911132447113276))) (node (node (node (lf 13356032135) (lf 3211577) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 117659287601196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 936833944040112140) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 107761535320076) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 139654620758136) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 6789149506826970382372) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966579351) (lf 131951999451166) (lf 14966579351) (lf 14966579351)) (node (lf 2056383) (lf 8855247897879028072492) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 108862053744710) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 1044942872938086468) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57728185999399) (lf 136352864600136) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 8855446067257749012544) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349)) (lf 1148555359906676926)))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 94568469331996) (lf 128104447385737) (lf 128104447385737)) (node (lf 126458200121478) (lf 698134917183275016) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047274535) (lf 107761266884616) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3293511) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158069854226) (lf 112162400469046) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7449747527) (lf 882790748645785614) (lf 7449747527) (lf 7449747527)) (node (lf 110016382146554406048989228) (lf 101164599672846) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47830836371475) (lf 3506557) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 8855211866882985787432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 882796796832153638) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434676557187077582258228) (lf 130852890460196) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 99517413531813) (lf 123156845821996) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980123837) (lf 9150548925446248644652) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 127553751547992) (lf 14832803997) (lf 14832803997)) (node (lf 66528306077785) (lf 1044949470007853136) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438154) (lf 105563719991326) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933166948361) (lf 1130512367248523272) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1098953083654602760) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 3391835) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 112163608428616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 9530466318) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452463) (lf 101165002326036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419851410) (lf 1572928) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11511308769138242388008) (lf 7896107275837910876200) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1108007568553853078) (lf 1130511270958104632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461493) (lf 134151559610406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30239724199943) (lf 100067638165556) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341871) (lf 7896107282434980642868) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 16846225512) (lf 15101321375) (lf 15101321375)) (node (lf 2056315) (lf 1099005860212736104) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617434119) (lf 3326251) (lf 2617434119) (lf 2617434119)) (node (lf 3154468903) (lf 117659019165736) (lf 3154468903) (lf 3154468903)) (node (lf 1044949476249747652) (lf 16845438984) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 738667310608580620) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86871016292486) (lf 3211625) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759972) (lf 138552693194836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1130538756333289492) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 9076626829067826954262) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537312397) (lf 116558702215196) (lf 10537312397) (lf 10537312397)) (node (lf 516147) (lf 9150548923247225389096) (lf 516147) (lf 516147)) (node (lf 778323) (lf 1130531062973005892) (lf 778323) (lf 778323)) (node (lf 69826975162423) (lf 134152767569976) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1035923583082487942) (lf 109964048269376) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 106115624304824) (lf 9150485880549023481910) (lf 106115624304824) (lf 106115624304824)) (node (lf 942183) (lf 8559928836122088685576) (lf 942183) (lf 942183)) (lf 139104999932092))) (node (node (node (lf 1188989884648439812) (lf 3350935) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154485289) (lf 139649520484396) (lf 3154485289) (lf 3154485289)) (node (lf 59928820162573) (lf 1130531059214909452) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 108861046964236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10182981059645083369476) (lf 3277173) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 7379472334386467536924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 16845553686) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 91270471270436) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 94569274638376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 7379517379178834346028) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 138001997725766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 134153572876356) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7046766629) (lf 131955086458956) (lf 7046766629) (lf 7046766629)) (node (lf 954875284611965060) (lf 8855392028460266979400) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693637) (lf 6789149491433807593480) (lf 7315693637) (lf 7315693637)) (lf 3260675)))) (node (node (node (node (lf 1409359877) (lf 3277077) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 109961632350236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 698139315229851656) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 891787500258377736) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 7449698319) (lf 936833944174329870) (lf 7449698319) (lf 7449698319)) (node (lf 69826572574767) (lf 108861181181966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044239291965458) (lf 3408255) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 31339772813353) (lf 7379481348182792060968) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151126) (lf 137999850078246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320661) (lf 101166210285606) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 125906229469349) (lf 139649520484396) (lf 125906229469349) (lf 125906229469349)) (node (lf 12684992669) (lf 7379517380278345973806) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 138005084799064) (lf 6510338135) (lf 6510338135)) (node (lf 13872496543863466033208) (lf 13959528528) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 117658348077086) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 137997836812296) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 135249057988616) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907278172292) (lf 3318163) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573477) (lf 136352864600136) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192777) (lf 1130494775867523092) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374702) (lf 936830092259754004) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 237595) (lf 1753174) (lf 237595) (lf 237595)) (node (lf 106115288719529) (lf 9371846801737359360040) (lf 106115288719529) (lf 106115288719529)) (node (lf 66526426882133) (lf 138001058201656) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618513076) (lf 9076689898154307928120) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10847144912192706764806) (lf 131953475846196) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953575583) (lf 8855392017465150701620) (lf 12953575583) (lf 12953575583)) (node (lf 1144037465621446814) (lf 2056300) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2072827) (lf 135255500439656) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 138549740404776) (lf 7449468943) (lf 7449468943)) (node (lf 1044949476249747592) (lf 738675560435449868) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789388489) (lf 747674511205515276) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783713206178758790) (lf 3342697) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 138552827412566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 132507124957392) (lf 114359276273686) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 8117414155484147122316) (lf 139648446742556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 9298239969427482083368) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1098986071620747332) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 108864805060676) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 2751782949) (lf 136352327729216) (lf 2751782949) (lf 2751782949)) (node (lf 46734412128261) (lf 7822320312737077985344) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 78074452492296) (lf 1925349) (lf 1925349)) (lf 14093884496544902529086))) (node (node (node (lf 1188989886728839172) (lf 3506497) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 7583686697) (lf 136351119769646) (lf 7583686697) (lf 7583686697)) (node (lf 114912724082885) (lf 1130534357749841932) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261412394) (lf 76973062422540) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 7379562406379015110684) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 882795697320525860) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867123) (lf 9002839860469435924516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15101075613) (lf 105564391079976) (lf 15101075613) (lf 15101075613)) (node (lf 4362575925) (lf 7527136367765052981292) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 13288824902) (lf 6510321693) (lf 6510321693)) (node (lf 9372063017957968363702) (lf 114362497499206) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3825541129) (lf 131955623329876) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 9371909869724328706120) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p34204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19da8a5c2e903de06fc876864ca2931fb43615147802200340995145801a04d28a1c61700ae06fa8a0c6ef0f4a1e0a89fc0e105ce06fc090913d909e20964778824a27701a420951398eca1d9c09b42df833a041416dc2df06c20b6a89bc1410f76168c1dc87e11faa059281bc06f206d44d622786030ce104ee2b0855b078e1fb209bc13b002a04da899c32922632a3c1978a868e8f039c08347418e8e17843a0512f89821634249512d8c2a192a895c60b036113e627c8576a2531bbc39f51278dde181c39f430386060bfc1be512587860c3a891c0e70269448643b88dea23f009c1218190a23b040c16c4785812a030a3c0c7810bca1e12487c35d121e243288dc63503b541461de9050a2330364117809504a1241e2c5858d07f921ae483886aa22f1d443a68aa2a22b092c129822f0181444e3bf877d061a14c2888c4f11515443e04a80c089bb137437d510d912623d648588f4a217025406b5109845e0062883c2e9037d3ec612a86bc9eab3d543cc87971e993d567aa879d1f6143e601090f8a20b016c2025103908623de47788f6a2030a641be50ff8c6217a287ec6bf100d43ee87d89c30e1226f287dc70b0e1a280a87cc42703c6013487bc19121eb01e441fc83f21e7242c40448ff91b2218647f8860a1e31924877c1bd21db1afc46a50eb92122172874c8911212201a84ec0152139439e116826aa1cb00dc1fd50e38bd21f0c37a8576921f24744394905a05606523fec90f0ffa230c2e247ff8ffe24123e4c57d0f9143864848890a1bf0ba459450dd80be021286dc1ff1259436649f8935023624aa86bc6250ce143463e190d0a1ab17c421883e2a1a71af4116837ca1a31bc42bb50cf855e17cc0158192a19b17c421a864aa197015c17381bd0fab0ccc424890910d91ce639c87d4819316f41e687ee818b031400780c8a193164c1f4848aa18f1f042dc87790fd943160a083b5019a059a861c6690e6b130c37447238e6a1c8c2f450c1871a1a543e650bf918e232443f47d78f820e5c2c787d6a17b16d445550bb8f7e165439587d891571f041e087ee8a3f147c4558834a17304fc2e284f102a104462cc87d68217042c0088110811b00d430482cb042606ba045c08d001a022a85bc04107ed42d6340846ca15b01b485650b38f821d743f685650df542c62e387e3215f246c46050ad8a5a4132855c60307e942a6302820b0ce9429e182820f03b1429636786110c99428e2f98190949329243548a6089f70f1c3f544f789ee13ec2bb50a1872a060a84fc16b026a427600b80d6a137061c2c88180a1330a841be50978b26123a84ac7330f61424e3148414a1230a64188508b82d6422c06a508f80820432846d07510dd422e00b81349163242446a47f98ff222c42a8508981ce04e23f8c7c10fe121c64778870a10f010c00c508589b615da841c44520dd42061168248a04b001c0009024903b242c40e4cab995a32ac2bb507fa0ea235a83ec60b00860fe2446c8bf111941ee0b5813320f3005c06a502581ee40942a85077915e41d6485883ea0e705ac06d5071889241be3148412a0db03a41be4fdf81ce00fc169810c908f05ac7ef47fb8ff6211a410c7fb1041027e0a5809ea0d740841f2502f91de22c2418d02f106141a6317863704d90afe15f86090de61d1282ad0551061419e34c8270a0cb1294831c801106d1f263dc87c89fbf035c00b813291433f7c45050618f82076c31886350fe1417e31b8412a0bb18d40ec505b81ce04ca82cca3702f6287282bc14d0311415648e88c0a0a7040407d8018a0a308b4138504f8b26140a826c633082d412e0be817f1425412681885c6a08f18dc20b50458c6e076a821c4db0a114106444881791fe205a44fc91d113d207e477881e91cf23fc473503f8dde1cf281ec58d09154096812881ca0771efc3eb50399216221a81bc63703b122a648e88a8a06b20a4461480190022282819c8c10b8d40c67ed88c2a05f247448648ab8ffe22aa816c39707ad40ae44688bf108940a61c99004a04f15444439025921622ba811c34b0cde1eca3f5c7c10fd54086443890b11ad407e0a3814b01ad244e38583890f95219e43389071225407631686b8a03708b413650198c4e19c280bc22d0336092a33dc5dd0efd19e633c85dd0cf540562f285e70d71404e2ee85df0d7140464018916a01f0284802500d8c5a1dfa478c80111e13fae1c58feaa017246c4864fff870e3ffa804c70b1511401e18c837104e94016116824ea00721244848884a0031efc1d087d89fc31ee47f04fff8f72162438587ca9ffb3f8c1e94ffb90f620a648888289ff30e647fbc22d10ab065c12547f58fea21541154ff5832e0e641244ff3890215da7f8c0bb1fdf06841284fed81e61bf42824feb8b121a3c3e64fe985323f9e116839906f93f9609f858902a13f8e7ed887a9fc316243e548818c0e0fea360c83d0d7f242442440dd8d7e178c36040db81b6004c06e4805900a2202466c7f5119a176a7efc8f31245216e479885a90b3247442c4fdd89b614127edc911121d3f6602e80d69faf24744184fd5924a20e646488389237247448d4fd38142093a7e8c399049520b648d891d10f1200e401882c9f9f12e42d085c69f9b04fc2bf838302a1172e0a085a5075605922e4c467091115562e585550b913f2e34283770aed) (ReplayFast.packedGroup 6 0x2a6a91ac5f10f3a094a919c0fd01e148c62f787990c9544ce0149132a45f17ec1f2522d806e48ae30183f8a453086404552058c4e1e9c33b508b853603c277ec21100c2021a777c6270f46471a327d08b1dfa07ac777448b8a0615b4245464d8c9e1744326520191aa19128f8c4ff1101474e0318410923b1e4c48e51c380c6424a8d3c5bd02ed4686234809e9a0734046818576a00f0f0c803506ba29617c4016906aa2c3150c55d514f80a6096c30b81bca29717c43245141a2e645f2899c47521a9444e2f787990c9d43be80a877ca1af404c86b50c19fb622ea85cc2e10f0d422e10081e71de541ee31881d68017207c00550598c6e1052825c57f21713fae31691609f9718d4889491d8c2e452a489c42d229d244630b9204912317b4448490b8c2e43ba484c6172401240602691d291e7019483d48ef80ca422a423c065108d238e3e28fca91c310a48f848d38d96469a457c057115d234602d91a09193016c8e148c7879e44ca45fc7b921811ce63df8738917b412c82c4151827e05420b3c14102cd1f3e3dc87ce82a704fc0a94155827e05520a7c13f029d05a60a0816882cb05040b241638282058a3efc7bb0fbd1f963dd87e48fc31eec3f047dd8f761f7245dc7b91fd522e63dc89128f971ee43e547cd8f721f323f1c7bb0fc5220e21a91409077220c41d482f910620ba432c8c910c921de46488c6845721dc115481190ee20423fbc8bf0fed225e45f8896903322fc40c467f91e619fa44dc8f3113522d648888b490af244442b435d92220d7243ac91d10e922de4778900852f242c14b4815921620523f9c9090fe519fe471867e916b238433f45db91a6176a452c8d10bb5156645e8558914722e42ac4875916a1562432c8bb0ab1215e45b855889b3229426c47f7914613621aec87506b90a5e43282968457215c115400b8fee002a3f9c7f30015489e317840ea2fb016c8be51958856465226ec7c309b9447e2fc911e82231efc08850c58b5e4312867c1fb219d42a631590a881e3052407846fb8f861bea3f4c7c10fd11fb63e087ec8fdf1f043f7415f828a057a342c7c50d091f4e3df87d28fa31efc3e84177828e05da3ecc7bf0fb13f861c78fe0a0bb01ac82e51d98c664762853c06b214d431e1e390c681931f04064504580de4112800c5992001489624383f8a4470dc41b58310a4431b1435c5203886a480a8ffc20d23d1094e30b91ff037d0936126836304a5487e3b687b0a43b1b1c322514380ae469489e9142a43718cc2095219806e111c044521780c6104a8a0c02d2281485600b80bea40b07ac902521380c622c631784129093185442488b122593fa61e18fe8a4230a9c086520f82d603528c3c061041a462a429c87710a5224610091de9093212444881bf230e1012906c469091d482e17d837ca1df07ac852825d21dd48260419207801e0362902c25d0d9e43c2901c02d219a40848a0520183de1e4c03f91ffa1da192a82ec30d20b9427e02f909ea3fb118420951fb860e47e631a81d4a28317c48ac50d1804601ea27ec635060e4502272d0d10aee03bc27244f989fa13e28fbc261037947d61cd8188a3e701ac186911aa3e317bc3cb912ca3df007c03d51ed8a2610128f5c307206d47a61829036a3cf01a420b51e58be218443678648a3c7019409c518b8c6a462a823c06f208d448640891210c9147868908810a3bf1b5432451dda1fa01d28cec5272339476e42985db10ee234a8ecc06d0a5a105289fc057227d475e2c98504a163168c85851d5879e0602472c90b11c9474e0f691d185d21f5403f481b9212206a8d3c2410bee11e48d351cfa1d60a3a8e6c0330111472e01b808490e72474439835ca39313c42a851c78dde1df28e2c5e70d79470e173917ca38318a48dfc44d0825240e3ad890310a5142e01980828a0f141c2ae850a910f016c44351bd8eda14d28ddc5df0d7946e63138672a36f15b42b3852ea36b19cc2f482350d5a09c28d9c4792363090453551af8062020a875d0eb109146b61b1826aa35700c4042518f88a6463a8d4c02d09de03841f28121110a208e4848822915f1744162c2e7037d0aee16282bb06f9221e8bc917300fd154e44384ef121622bc2a951a78cfa1a5a8d2c0e10241468e0ab8180a3430bbc8a8917d22e745cc44b519f82d6442a8cec5210aed466e04a80d8a333095406c51978eba17a28cac04f22f1464e2228674920721dc48148cf9216233c2ed48fb921223ea8c8c629088a463e3018676a31b000c09040c7802e031a883c04d00ff1884883407d80fa000403f518b860e07628c4c02307c9461e28682e10271461611a837ca1e743cc443518382b6043a8c0c02322c545fe31082ef037d45f631181bea14f18ac853517b84b606f28bcc61f0a2210128bbc0e10239237e46f8852a2eb1e043c1862d217945ce45f8850a2d3225c8b48644a2e3159c244516f8bda192a8b6c62d0f0e45ae2f386c2a2d322fc46e5167a1c223528b2c25d0379458e2fd84ed07c945863bf86b50bd1457e503869d141d14de22390e48a6b14d42b28536a0bf01bc82f515d89b614ca8adc6ef0c0e17a28acc4ef07c9455e01c8157221d4556177914291bf21dc46f8646a2a7144c55d51518c3e146c202514fa25a013c46e807b101f22fc407431780be022218ac31506d20c5a8a6c6010f52)) (q (ReplayFast.packedGroup 6 0x5240a58018a78308fc62f53bf829605248438c67003600d460b84390c922374407814b028e057406b8c588e7316541ce87388ff314443fc917883570b2c0d553bd814a054a9ddc5470a9227ba9dcc57d1ffa1f329dbc5bb0eda04c4299487d90d621f29dac7c50d0215da9d9c1050e66141a9d8c129025e00629d7c4c30b32136c1f493a10a02172439153ad89b6140a9d5c2d327214ea611982708e4b1c9439b85e8a74f168c99290af0b894e962f285dd0e854e8e23084590c52105a992c3b326494e86329840708ad4e7e30391f107f64e7605c815ea73715b42b38532a733059c9cbd0550b894e56268848c9efb3d8c71384211ef94e4e0e1826ea6db0e8c3ec52e5a5ca15da788c59d26d93bd66f88f1103e23bd29c8c60903614e3e1e5938d8eca09ce2dc87ec84df09cc1b5826e917f15ec99f88bea717070c18a53898d664e0a5ebcbd717760c945d84bd786560c745eb53878386488e911826ca70b16d49c1c3cb0fdd4e062be88b8a6ff138c078537d872e40ea9bdc06703a54de62b9837ca6ef0ee42d887e2a6eb16e4455534581e64d129b9c5850f994dc60e281cb06a1419e06590668fbf1a7c3ef536f8af215242e153258b464c929b6c3a320754dae2c288bea6d31cb43ec5367839644929a5c5a926954d961d687e0a69b16b49a6536387121c443e5536187424d529afc3ff0a5d4d762d783b926994d6e14c82d8a6b3159c24741c983920c3a15bc389056e1f2a9abc86b10694d562c7903aa6a7181c1fc53518c6207529a7c91b0fc5229e41788a6a69b1a743f1534b8e9a1f829a4c19705ad4d1e26d8530a68b1bf416c5343836a0bc2253c463094d4d060338018a67f245c43b85c2a67b418c25352498c5a492299dc5430aa94ce61dc87e11faa059a832c633081d219e35487e282d316bc08d840120ca05a215bc867056d4cde48f8fdb117122863f188a1094d4cd61b8824aa6670dac12553318b021c243e551c58e123f828bad1750c5a4712997d00b0f954cb64328924a6570ef413853298eb21f82993c3b3264b1d3c3f0482b9056055244dd0130c4a19d2415c89b10554c8e3199216a64318240d5531f88da15da98ec1130e920c4a98dc1c304d54c6619f83410cf14c5e30281aaa62b01b420850e9809a10ac311807b21d21012989c5ff2559409e277802d204e0f92988c931019a24aa987c605261b00d40d651c383e64ab2226c44d2385464e3019192a11b4aec158908c82bb012403a410f8072043c0a2815d0aed4c2e40386bf11914c260739086a60f188c0de50f5a1ea4ab2982d2cf0c9949a607482a4a0f3019c934413d85c209540b5806520f204f2981c6d90c914c061e685bd0fd94bfe2da87eca5fb01a445852fb8dba19d297cc16b027948be279922ea0f7019c83d52f78bca471297ac03b03594b5e30592d6a5df07d42fe82b525dd4b1601f92c4a42317fc90852f386fa1bce37982a4a30700e48c152838c16010c94152f180d60c140ec52ef83264b069608844a5db00fc30482d3035d2b8e2588ae2a5d700f41fb52e98be64ab2973c60b00860ff2972c09921694b8e15285e1035d4b86430828ea5bf185421680210be64b5296ec683046d4b6e2f385df0e854b6600e804900f147a610391e8a5af010c1fd52d5a24201e2969c47f0aed49ce9398192a5a3110c91252cf91ba203c03e52cd8592041a965c603089e4892942c043250947c602091f0a44b00f491252c98bfa4ab2942c20b25094ac630192b0a2cb18748b252c7900e01d2962c2150c0a4b0e16481aea10701bc84152bb85624aea960c80f00e94afe036906ea57b17fc1f144498c52112295dc5fd03254ae62338684a56f0a64189508da11a0cca95ac065233149ce93980f6a41f019490752b380f243f40de4449889244ea958c44507f14abe31b81d683530b0c0d444c988de1322956c027047a0642955c871066d0b1602b82c4a55318240d7507f805e107c0c9907f22594a9e14c83c3062523fe14788ff0c994a962ad8532a547177420952a1806a022294fc5dd03594a761cc9004a53718140d65299a0ea235c3245297911e1fec0c9529580b6188c8b2529380be114c0424247806a491a0d4c24703514a460ab8182a51f0774045528d8a26108c202528b806a0212944c03504994a1e2ff819120560f92942c62b0c0a4a0e0ec81d7035e3fa40d652818c1606ba93fc36b049d49f630581aca383018c8e0527ba3da144c3fcc7f9112949e6031906ea4ef00d4041527580ba0212939c81f108549c618d831505ce2caa937c44b0109484601783e50326139c90852398c2e48e2936c61703e206f2249c04d03e247ba246c48d0abe124a8ccc62300b61afc8cc81bca4d714ec500526984d218c40ed507b84d241ea933c3c5062547b602c91eca4cb0eec1eb48578b8a215c461526385320b52930c63503ad497e11a85e8a4bb4084326525b8a2a1d6a92cc4ff07f9495e8108644a4ab079c464525395ce150c56d50ef8c5a43ba820c5f7012200a412080a920820f8a928c5010219435623990d4a49f0f1c1be524d829a492e2e08182a49340543c3524780be020a922c58f0fa145a62f686d322d1490e2f686d30c89448e02f9122a48318bc20b45538aa6220a91fc53b14ad48f62c58502a477150c49f52398be21b6432488d50d7e453a91bc2eb0a2a) (ReplayFast.packedGroup 6 0xf8a353c5750ac618bc209841908861244353901f16191a9e12088eb0d4e355412a86d504060a3c96c880f10c52c361208d27192d1a9e02488eb1aaa1a9c101825b24da43f496c46a78092355468b8d510daa17b410181d725b243d44078cff11ba081c326879d1a6906ae00282412786006c0d5847718de361c02186d504063c249748841108a2184407828f04aa4f240ae8c9e835715d42b1848f04820d941bb824f1325001606a93c3003606ac2fc81f5255a21144078b0d15f207d42fc92ad108a203c42088170482006c58a841900ea001402480a908ee1a9a58ac1f50bf24ab4422880f1082205c12090f525b20014054847718de327c6b5844525f92c360d593c320e207d42fc92ad108a203c00d8d7f15f3013c03a47438152001403a46a7993e4bf46b5437388de42ac31283650dba44d43d4873321761a9c6a382af19b106ae06a82412786006c1b28377049e15d40a485630ae2052c1b981ab03ba343c843803f0c0a067410a849115f229ac23c8d351a2e013403a88070d7e01fc6b186ef0f46140c3a14af98ac615d42488365028a15c43ec8509161a2db457c8b8f17161c4407a8cd2961b11e46378d351abe330c36e82b30d4f2dbc3468b7083570dcc687824101aa4f0c1b28377049e15d40a485630ae2052c843803f0c0a12443538b0d03561f642848b1503d2345c65e8d2b08f213cc5c54b15962a2c64637868d0dba2c5a586c2411a2634d40f493be8d4f09040ff8b0c86e709041b28377049e15d40a4856302960dcc0ff86a71a1e421c2488b0da78a2c52353c20b1a1d0dce1b9820b041e33f21b9c0d50c4a09049e1836506ee093c0a4836d029641ec0eb81d90d4e421c302931706e6179c35691b521520cf420c8c931a6a23ae23c90408d4f0d941bb824f0ad615c467e90a7231633746868d050a6614545374373a0f618940a4836506e6052c843803f0c0a4c5c87f86a7192634d416c84790e42410420c86768d4f0dcc2b8918b0d4d238e475888d07c51a9e0d586fa851b0a34021803718490a36618803519fd03561bb836d01aa407c13840d5a7860d941bb824f18ce31e462386cb01aa1a9c61288e3051a4f4467c428d98ce035435388e3051a30941b28377049e4f0c62386cb18f2006c0a58147161a2dcc0ed8b9118b2202c4308d0b18f931762d2939898b331e400d85750ad6158c2b8815d00ea32340278d030892123c7848c1788ee29aa5c8c01b0d9630945b982251a0e0c1466e804b00ea18442f686cb0aea15ac2b185711016203c43088dd1a1619246468419085a44ec6814b738c1e18dc3158d011a0e013c2f6842d25a92c360a5814719962c32471cc2503ba4f1c10181d70c56341a353c0d518ce1a9c0ee93c703ea07dc0eb862b18811a9e146836506ee093c9e18c67188e31e4365911f10822184685814b028e037c65a428d81aa0d941bb824f2786319c6238c790ac615ac2ba857111c6006c62f8c170bf207d40c8883d0d7e0a343538c6116cb01348b246a78cfa1b2c62f85f9003607d40c8884111ce1a5c83a88d7108a203c41e836506e62e4463a862b041e076c63286a718de2d9446686eb0bd218043308c8105ae0ac45b74b658c3631ac22493c08d4f319462f836506e601043018c5d05aa17a415786eb16ca233430c86a7190a1dc45b94b918c2219242208c7096cf012c8d2428d86ca0ddc127814b028e342458640d586ca0ddc12793c318ce311c63c80d518be0a340ee81f703be31d46478c60851b17e4365801b028a051c0c8884110c24f2462c825f23aa0a3206ac5630aea4f0c01b849106ca0ddc1278c67188e1b2c63c814b028e2e445b3911f1082239c43088d31a16035464b4d0b84be0a3a5b3c0370296051c67f847916ce332e12f8c7d81aa32325c8c03703ba31f467f847916ce09745c88cf898fb077401b81f703be29ac23c8d55191e345a623cc790aea158c63e8d0b1b5a4f2c62380370922356c23c8b1503ee077c66553cb9b5a07d44bb53bf88f22c526d6cc7d0036077488f8845101e36b401b8c4703ba15d42b585630ae2052c0a3815d01be32aa6d6cc7d0aea158c2488d5b1a4f11e45354c6786ca0ddc12785750292158c0a590870922319c6ad91b318f9332e6938dad191f18ac0eb4c678ac615d40a58149210e12449e1803500360d941bb824f0d96332c6478c67182e17dc9e58c6103ae183c3158c7504064efa9e5c1e92795323e0a5814704824f3423c8b671722037c6474b9196ce15ac1b681d70c6a1fc43548b90a79b090461893cd1a2e075c3158d55040625da9e6c25d03d22c32665c6cb007e00d40a58149210e006c0ee819d279a09046658c31279e345c9e8c25d0c3a013414790eb03794f3e0ee814b0292421c103820b1a6a355430893cf259e22429e7c4411aa1332e120814508f217dc4698b6715f22db4475825d111a0f8c1f380f5197a307c105843919954f360ee86cb006a052c0a490870036319c60b85f7279631841058c750c224efa9e5c14b028e097430e804d037a214440780df2783057462c4d0984be037c62c4c799a124f0463c4d09847a09046844c8f991e097c12d8d26991f15d42b585630ae2323c12e8caaa793052c0a380de9a9f0eac1e94c6f98de11dc2398c6698df31bc23c8d4ea78f4f1c0ef81f518514f1e67c81e918494f1623c8d66a787))) (q (q (ReplayFast.packedGroup 6 0x16ac0b253ab8732065c42a82dca73f15b424453738732040c05e815ea6db1a349b9534982064d229b1c19f04494d761199196a6ab0fac306534987d2141a9a2c5e9266a07341885341833e17a299cc37104a14cd63b0876b0bd1499e14c9266a6530e640d1931b845a092a98bc6ad0d6217a20b4c3b102d143d60fa90f4a5df00ac97750b18f7642c217bc41f05ed056e015815a9ad711046b54d358c4634d25c5c1e9171531e60268c7898c3185c6305313870a4ee21b9c04d06e515d62158574a0ff17fc83f5239886248e22a9c4350aa5354621a8d5096df1ccc5b752358c0e48d28eac59723a9356e3088d5a9a2717bc6894d0d8bfa343206ac01f01a94a362d8933889271104249528780b24a32586c1fd161945ee0179286a2b300b48ac51618a9645823dec05322f519fe3de867e916b1ef445a52c787164b1a93cc5b124f149b61d9926ca31f0e748c75121871e4482633c06318cd4af601792bca60f016c983530f8b024d8a8c9c629232548be21b9180a2a300b491741a9807606a28a7c1eb229d3d5602c91509e973d543c587930f223d2a6e9c2c11ba5357e3038d5ea4fb010c93e52e9872e4d52970c59d26d94b7e10b930ea45b114c916505980de4162895c04322554b561dc8fd712364b527e7d35d215e3f3a96ac5b124f205943a481130a654b1e2c393bc820304040af4b6f8532040c5b752af8b6224347eb891b02ce4a5e12f9376a4f30ee43f05273871e16244148fdb02a24d147f0512583864492936c5a9265149662da83c70fd9495e2c684c50b9d48d61fa859b273d48762d88fd71236059417587e0a423168c2e251d58206473e3998504a373167c2bf85c4a36b1acc064451f8a3e05928d9c36b06be092a005c091004a002a8d8c5c5234f42bc3f0519787864c6a8c7c72d0fa521561b8836110a9460e1368271012a4d028b9c3990692065c99a9348a2a70e1499851218b12054a874c36b06be093a844c5c1030d41261e586b30fd541062d787ed0fd20e9434c933d02cd407e3b191969f630f342de80c90fda1abc8cb4e93879a469a17bc0230be2185403d89131012201c81c90e107ca14fc43142f585ee0d5c17a4dd7804217cc489415b89e20ad407b40c78072056c06391829ba703a43794dad809a49b26b5c5f123021e5c92b4c678896319a6b1d03920ea48426afc04124b1356e2f6921c9aab114c93c4d5183de48d26a5c05f211134d68f69173058934ae695820303d23a4a695cdd303d6375a693cdd303be3742690c1490296336268bc62f0d71344e309878b0c95343615a81929a1300342094d0785ce094a682c03d08b933e62ff8cf89a0717fc0178d0299f300bc67c4d03a45e0ad494b4d018c46016c35f8fb1037933fe01785ff032133f6033910a99f30f8c815819099bb24cc07a892899b300ec00c4cd3809a2442665c2550379330e2f883e2990302446404cbda0921f32612ccbd184a310265eccbd1a42078c6834cbd83e207f467c4c25985207946124c9f8c4e463a64dc7a72371324e31686bc991f00cc0844c8d8f2a1fe2642c5fd056a49ca640c25b022a4b1a63ec53122a531e60f4825b05ce057487e81b8814f029c40b880a98df1b040c84c6b86ee0d940a2814b0182031401d824a98cf00c404347f3840a01f208ac81b0d7e06e406781150fe531962d8816698c317b40f8864898bf16241c787cc98b301bc9574c4ba31614ca623c1e904063482618c01d10bd30b612e91cf22c9307e0f382e71639002e00580f6982f4b844204b91888e4bf25c7c01d00ed2e2e02691dd22c90db61b2836d07ad2dc65b88b8b131e09ec4ee4b8b84f20a044cc4b71931a2dc44d74b73828a051c0c14b71850e26925b7c33d05b12db60fa9312962b00fc9d547d98e4a1f62586c04f25bd23ae02d891090c7013c20246a78c261e443254575809e07e403d437383da01ea146c51121d1062e48283e2800b00146de40d5809601d2002d3c306ca0ddc12785750ac603540028c870482062c01b849110c646cc1468d510d4e11542258d5506e6352a431c563006e15d42488c870482349c01b8241051a354435388b11a960dcc6aa86dd09990dce2fc86d503ee18542148b0c83170d941bb824f278603540028c870482006c61e886311d622c461a8b1508f20a3461885f90082307c0c5907511ae0dcc62086d503ee1854214864886e711bc2b1857121560dcc2824b15800a03549e1836506ee093c64388eb116230d461e824100362c541468c310082307c0c58841102e2c6480f8c1a963302440544b158aea158c1ec841d09222e1a475d3c3000a321c43185750ac62c541ec8479092223aa58ac419051a30c42fc844f0886310461a86d503ee1854586d299223d23ae1b28377049e46c4643486384820d941bb824f0aea158c2478c171871062e2fc818b0482447c0ca91c303ba4f1c0fb82b5185a18c4620914d18951a9e6378a6a8ad7223c0d5c81100f9001664380d52786006c1b28377049e00140d5856b0d4e217c80f8ca490bf013c36a85ed040610b430a92d48d4f013c00d86a710be35540218d0703ea4b0488f485f884223aa353c6d50bda080c216861522424b622b5c01b0d4e09046b986d5040615ac404885f051e09549e4815d193515ae2f68575029215ac2b18571029640e483a911f1a06421c6a584790872) (ReplayFast.packedGroup 6 0xe1c2c180f502a154be43d952d874e0f4a807c829201d419e1dc9066aa5700cc08353b987624ee2807d00f224154a6113824eaa4f010c940535790523f6c7f285ab85663f82179c11b0b560bcc9ab8164aa4b180439f55238022005404155218e5e17a2a3bc24f04961c6e01d92a88e2f00ec01c82d48ba71c6c2e98716a69b0eb49a653d18d6a4f42061d51928ee030aa8fc00d0211547616c803f05ad546e316826eaa33004c00680c2a43b0ecc90e8826aa2f16c41dc816498cb0ee4632551587e6041482755138b2612442b68508aa2353dc01a82d4aa1f451c86e550d8aca05daa02c62d280a0062a85c4991d2d542611980b32341541e061815eaa0b1a64065826eaa07179c2f18782aa03136ca7fc3e9209d53f60969366834f03fc0d382daa88f511c3f154fb83964d9c032826ea9f30e6c9e9810329b933f61388cfd04d953de16a94db035953d602e910aa9e7071c13754f18eb21f929a2c2990e621c849a251858f8a4612a77c3bd298553b626d94eb8b260fa428054a39236528c3dd83b102823f5c48d8c6505da032c439822704e1049e0968127003153a69b4806b04d50bb61d985b124f20bb40b253f98f864fe2a73c03900760b6a9b4c27104d618c40ec52dd873a4da2842c5932109026e04d92dca9cb4f9c042539d8b360e6c9ce54e38a1646bc0af54e189c615daa0ac39b01fe5052a33c3c528cd537e399911ca9b31ccc2cb94d8a9bb536c97a82d4a63b16c41dc8fd712364c72a6dc2d50c120b62272c16f09c907261e281c8a77b0a649de53418206447416d829d268153660818fdca9af0e3499854d5924a1f92a69c21d044a01840ed54d187ae0efc0c154cf82625262a66c05d0105532e2dd8176a99319a43da54c79fc63f82a62c3912951530e1c883d6a98316ec0988176a97f18cc3bf54bd8c6a1dfaa5dc803124952e633586e8a96f15bc2b08502a9231894a4854b59ff60f4aa59c039222952c63a8851f89ae16ac28f54afa8aa0622450c5ad11413fbe1168fef295b0174030826aa5230d141eb8197068a0e641b4836b077e4a42999d33307ad1f7e1d787dea9570ef41eb546987320684a34547b87320684a3d54a987820f5a39bc7370fa5529e00981d2a8831d240899440a94b07fc10181e91e3937e60f38df8a9471a649bb54a1871e3f9237dc4e10ebe1c8437d543f877216c4a1f9376a93f1154045549d9c6a07dc6fa4e19883e3862a37c3b928dd526e70181eb1c693fbe1cc8feea9330a6418754978aba057a9f3c05f27cd52560ab93aaa79f0e3c9e754838142520aa1cc38f0b1250e2a49c90d123649b232ac6550bd1524631387f0a8bf517c70153738b2e4dcaa47cd491b6e081462b548d8c4e1dfaa45c5ab077249b408d943ea9130edc9a55487857a0df2a42cf1f1c0607e477b548390064482a40c399034203fc16a520980ba4822a3fc05f027151f643582f4a8f700c41244fef9fde020aa37c22d04d6406c065869928de3192a3cc05f248e51de0088138a8eb09c4135863128e701840ec4fefa35e3fba948c2d525223fd288dc225043a018488d547180660b6aa37cfd526ed072609681c8a8db1d9c980546b89da3cea7f3c3c91fcd51a605b8248a8cf1db40988312a7a7165c9e954658b0a11dc3e652018eaa1d5c4669200a8c700340e95461a3f241140e9806b0a69517e6fa81e51c69514614c94351fd21f0ca2853cf9fca3f8407993cea8bb440c38c50618b7a0f34830545b86e20b72a2cc3850f95515e3bc87f0a8ab1cb497054538e9249e23efc74f0fbd514614c8fe907861f149a2544f8c5a1e1a99cc39926720b52a26c19704993ec606486ab1f6150560ce82d4a0c34184a0a93d490cf16b4433544b8cde1ed2a24c7310f69511e9e48926a88b417c29a5443a06e14d2a20d279287f3f540b2531da4f24c740b2543d8aba15b4248543b8cd61b82a19c3ad2865419e9bb906718c950e63e6901122414d662ad9358a86f1f14118837ca86b0e640d1873105ad50ce4868919286348749e4542f80ba021aa04c0bd281150b63358197043950ae0a4829b1fcd50a62c4838f28520542a08c0d328214e7607f939ca85340447f0542789861b8a972c5050dfa1f2a0acc159017a4b92a12c06b03ad508e39e82d8a84303e407f8018a83f164c9f0541d87d21232a0dc6fd2239506693e8506a23b0e6c88e541782060622830d1f320c2019c74951bb8bba46eaa0ad07920c201ac0bb541386e20d8c16b541181a2006237dc29d0df5503e16b82d9007e06b2a06c29d0e4242caa05c29b00314e7e2c983e9273e1402a04c59b02bd4f3e37e82dc8eef1ddc9e753fd84da4ff4138540788ce11a411b5405846609d2a01d25f06f9500601d929aa7ff019c8c553fd80ce07629fdc6690dcd4fe614e837c87df0fbc39d860ca7ef17842ee8782a7eb4ce416e53f386fa4fc611885e8a7b30e649ec53ef8dfa4fb608193aaa7d7491c74953e9802e04e237ac6f50bd14f9e02e8e92a7cb118422b8063082d4f8e05e8188a7c30fa424453df813608da9eed301192603229edc1a104994f6612593d785720df29eac5bd079a1fc29e9c10302bd4f4635b85e8a79f1dc42f453cd84624ae29e5c3a71ff94f2640283d2a78b16ac0b353c3873e4f0605e824ea77f0e7c05e9004a77b0f141be4855832e215416a53b98236)) (q (ReplayFast.packedGroup 6 0x588e2cf85430b8958861c38150a85b0edc70448fd91fa1d6a9a4c34928590bde02782f69baf07f46eb52398e664d222bac0210ae934360f592388e530e843944867876e219a5b7c39b16dd0dde0158d0c86cb0ddc1b2824e9093016c424411580a20452938c11324e132f62be8cbcac3f0e6ca10940b05b92e761d98b9c9c0b0e0c702557b829255ea957c3a9255d4d3e2d1934f0b89587670884311c59586e1c687caa96b0e2c0a94f1ba8664daa702d4b502a537e66fc8f1b03d238126fcc1ff1bf12c2e2d185a50b3e2c2a1fec60707f958662d185a512e94046808936a9fa749cc89083711fa5585e46185c69abf357ca0956158026003405f56138c6e17a2b08c5050a061cec01e83f8ac1f2bbc2a58ac2abe757cc49c55f7abee24e2b06c54709762b12b05d05d0a5d3c960fe81e31e4946c68d883f6abf757e470895fb1c5958262b6855f0a094eee9dd8924ac0f469c2e3534fa69e2302b02c5a326c9580e0ef81f51bf557d6973845aabe30eb485855e5a9ce443aaf1c0672be14f4e1b8829927f948ce1cd93d293e7578c49c49ef89be48ca26ec29d09b9272e4e495e5139657d24e4c9ef13e64e9c4e4560188723d829dec1472779455e8ab82d4abff2d8c2a58b3eabfb0e0c0a955f9abf23d9c2108f80abf7107c70d55f9885a10e47ad55f78a8e24f2afac9fd097627ca3c2d4e70f0957ce2a0893eab7f0e6ca10940b2b7d57c69bd9261256d3d262bd857913e939e611f823d1cf1381e70381ff040238b2703ce0704063d22618cd7118e630fc6cd8c311b31272e25d93a7139557be300860505ad5796af289eeabdb180c1fd4bed8e9e1d645f654a5955214ec55553f595ae14ec56f4b038afe15ec2bc8b02a363010c9fa47d9873a1f62704c5a3236137dea528e0903d608046fb4e09a94a37fc0f38e08abd70e6ca05942105b157a68f9852eabcf1e6448955e5897627e2af1c54b12894e5e14c83c7061d48ce14d923282c716949cb8162abc31cec16b44dd8e4e1372aefc57d0af627eaaeed27d0a060b4c280523ba47625129f9c39927e52c1e2be857f0af22c1aaedc479170d57661c283d295f70e0c1c0838515f5575e03192a0abab16949cb8164a7af0b9c846526ba4d6150c2a48ad085870b0c9eb524f8f820a6492755d3949a29741928a4eaba305ac07855cf8c0e1cf29fac399007a01049fa533986a64ce2935d26b15b957361b8836305b9516e3028601222a0934125803928b5572e2e08188a9331814902498f80ca019ca4c498d931a263aae4c39b028a5706a05837ca77721dc2e34b11a77628042a589e6931f26944c795c11621571e5218549147957162d283ab20ab171c82a8166ab8707ac9835343875e4d0aae0c27712fd56fe0af80190aba03c2adecaa90a922ac2addca730a8629ba9ccc5a507564e628b0d16115ba150455f542385b21bbca6d9422aa4321dc2aa498daa4226341418978ab7325141928934a7d3004c9f4552184f209f44bb498f84ee263a38fc71f2a4155462ca95508617051c1858176ab6f20a489080a10499402e80587cc85f70df417d826aab6b182439f539582ae4e52ad9c33f068a0a92ad5c6090e890c2e1be830b2b5556c695487d2aa9f003caa740d7801e003406b55af835e00542f082a48deb1bd42bb55ad854a0df2394c7290fa54e0e2dc9382ab5703b4ad4c6f705490bce14983b105e550261cf9408823b047489e81c08203165c1cf80b70201569e1c99570ab4b079471341238766048aad1c5bb22b955061e19540ab432d640c68b9aa6434c843e950bb872e42eaacfc03f0491565e14f9596ab3b0e143e6559b8ebe138429750e38c66438a3e7c3890f9d566601d815eab2f0d0c8925571877655c2acac2110f65401e0659006a8830f0c0e183b90b624494a208310ab0b0e84088487d840e0922178c293074e54b443e82f083330664ac2559387420df2ac5c5930922562c2475529814254a232ac6610ca95646379958f802e005406c558d8eca4572ac5c3e909a156262c9857709061422ac3c039020d561605d8248ab070f04aac46f98df2138c152553f877a0e4ca9f558183860f0ca37557f83860f0c80d5447875a511aabed5750fc555ee3e182a306f9553600b80110181419e7eb891b20cd53c61bf9566824716a4a78411f8246001c08f466d8cda1b82395c72b20013f967f28fe101e65532abcd53120224c3aabbc66f20dd55d61c7891f124e4d5c9e45573877e0d441eb557186820f5aab7c19901760932ab6c3932aa955ae01880c0aad3185c0df5567875a0cac1e9556590f2246c9a555638b32555aab0c4c32abf19b4374500782261d2434c9006aabb1bbc3bf555b877a55661a583d6aaaf1ca43e85457878e515aaaac3bb067e0f5aaa9c6290bd1554639587d0aa9f003406c54c1878a5302911c3c303860cfcaa78839124a49e49bb87490d32488aaa7c33f077216c463281650196044caa5d54b232d553637e8fdcaa970dc48925357871e4d5aaa4c37d0137099c04d5547839609aaaa2c22d200a092c01d95438c0a06ba150c2a10e3e1372aa0cfd712364c741b89066aa7f08b4807891f1066419a7ffcfff20164d2a339c6010ce6179439f553d8c0a0932a0ec4c3283954eea7f856d219154e61f8860caa6f1cbc38f93d0aa6b3f9478082b51fc154ce39787b4aa63) (q (ReplayFast.packedGroup 6 0xc7c71887a70cc6031c18f8f4f01d6199430287a3004610843c48f0f1f6642341708aae863f03ac0638a8d0cca180c30286630bd61e9c3d18789063e2bfc5898e3d1bea382c01784ed056258fc95d4b138f461e9c2f586630c0a180c3328a8d018e03ac18f8e1715ff10ac21b8f051eee3cec3c480210562064c846883d10860b8435f88f70e2a175c7af91d9206e3c841628eda95eb440c0c9431f863e38e421b8f72863f1e2418f842b086e3cec7af8f771e0a47640108edb211a0b8417390371e410c7e347868d1bea38f470b84ed19fe062e017902a81d7031c33286030c0a198c3d38627063e03acb2a9649086e1074b338df50eda0784a428e2300de0762075c0eb16620c7a075c31f0c06181407581f31e0903ae0758a8d15ea1a3c346831f018e199430186050cc617ac3d387a30c4e10bc20e965315fe1db4a39965d2cbe3bdc8ec806318ce1124458818b1cb63a4476780571e2e00a417382610c3a0f9c80181c095ff10742f5844d16b2595c7c64af5818e199430186050f4e189c7b9964f083a01840ec8f890eda113218fcaf5018d03ae18f80eb2c8e2aca55ec02f0329151e031907083173c1478c84ed1e1d03ae0638a8d2c8e180c30287a70f46463caa887292ac61f442c78289050a2da45c08b8316fe151c1ed8f6b1e720ac478140c7951a591c33286050cc61e8c075818b17ca2cbc788918f2aa21ca43e9956315fe2ecc5ef8b7d17ba03d40c680a50d223ac40638e58831703ac54686650c06198c3d1831f167a55443949563166a2c4c0c58b32863f0a24546418b8d22590a075ca8d2c8e1994301865d0c0a198c2f587a70f46189c55e80eb063e2ca4591818b06462ec2594c31f0c4e1e8c3d386630c0a197430186652c8e2a3455e80eb170a2ca418e8f3b1ea23c04346868f19f12e1654686270f461e9c33186050cba180c3329647157a0a24075469b889a3d0218fca8d0c4e1e8c3d386630c0a197430186652c8e2af40758767063e0a2459f431f8f461e9c33186050c06199454686270cba591c55e80eb0eda0c7c1448b36863f189c3d187a70cc6181432e86030cca591c5468abd01d61d2418f828916450c7e18f8281050e0a2458f8b13073e551218fc3ad0b524d94144957515e503ae5d980eb0ece177c2f5831f17ce404c34e8f1705623f1a18fcbe71e763d5c7a88f010e0a1a3434392bd110a233434d86b91ea503ae5978bb317960c7c7a78f571ea23c04580868d0d1e0ad45ef8bdd16fa3adcb3285930a02124407580bd2b0d2af655282a70bd61d240c58abd152a1db43b3829915762b0ca1a82d7075a16a4534839b0fc21a3c50f891f1fb6317a55ec32314a1062e79d8f511e021a34347802f03152a3632e8663151a2af2598c6052cd12abe7c291d9206e3b8c1738f2c951b199432e8a5b0cba591c5468aaf06462a74546876d03e62d62546caf50f461e9c30186630cba591c7a78be1151a2fdc580d46b1ead2bd63d386630c062e12546c65d0cca296c3018a8d27661e8c3d3860505b6040c331865d0cca591c57a964d1e9e189c79d838505b603cc5c48b01166254b47fd94a096632cc45ea876d17f12e2620e84371e82382c031808896632cc4575876715392cc628685e10fb61e1c14c943505ae59ac7a08283083a2e22546c65d151a198c32e8b3115792e362d193bb26c92cc632e9647155e1e9c331860316620ca45c2cf4f0c4e2c9c79d4b598c0618147878f052c7610dc2268df49663199432e8a5a964f107421b8e0b242e3d0257acf11231e554439487d32ac61f442c78af517de2fa45da8b8517c22cc45f583db031a151c7814af595ea2ce45808bb917ee2e245f9832901ea06340528eaf018e394a57acb8d15ea2c9c5a68b1716862d642a380f5014a0f6c75c80c71cd12e365c68329178e2efcb3a9640971b2e345c996732b42151c5df4b939dfe3be4276828317252e3679c8efb2cea06345c983db171959d65df83db17795686ad08bc6ace70634ad08547172559ae1af836123b24164187564d8cba2ba2b23c7a30f4e181432e96472c9a59aab38cf23083a3c82b37c4d11f2959b62d285c7215e49e2b35d3332c7259ac1428a74acd758e4574566983e63c3ab26d64d0cba250ab2ad6551c2d599eb338df503c2382ab33d4851c2e416420e8e22accb15b42af8500acc716cc9a356618aca173ab21d6431f8559665648a71014a28a2b26d6470cca181433187a72cb259340458e38acbf00bc0f0965f1e6e2114276888d07cd59663d386052cb1597e0ca81e105623cdab2ed63b1e4607847a056078b46581ab2dc5930a0159663479333125d595e01784ed05622412b2acf0503f23ceab29cf091eca3e8cb28802f09da241648283e6aca33c247d182b11e8d593e7a88f1503c23ccab26cf1503f23d42b25d0590eda40dab24cf4f1e1e07e471856478cca24b2a8fc0152a3d59161c994a8a6670e4c999502ba0560f9ab21cfad09da3dcab20c5471ed958fe88185d2ac7b16348b885ceac773c1c20e8f04ac730e5c3e956378b163f72b1ac5a3070a0eb42e388c11186232c48d8fdb100a4d943e583d30e921bf418d87b0ac670e149088e091186232c7ed880528b21e3c1e95631872e04423f5c3cb0fd558be2bf8928ac5b0f3cae5562b8c52103ab14c555217e559ab13c867215e1552b12c0cd2679) (ReplayFast.packedGroup 6 0x582485546eb80ee04f40f38041006e1e8c3d3804305b600f400d800d063e189c20c8675164a293436e824d0dd62cbc5b48e3d1c720ac411f8b0e96d32abc215804f1f664bbc7624aaf9e462e2c7c54a4d85b6106459883ff082a1db45258a4d2ca22abc21e8e3d056237d2598cb3116d23e142138f9496d310ac21e8f7e966338c471584231c452cbe6fa8f0f08563c1a592d48503da07846fa41e7827a0034313841903ce104c459c8b31efe3d7c2178f8483cf04f40f38031083200d412687a30f4e00cc16d8507001a01dc375888b03e62c94593c2af05623b32592cb25161e08fcb2148ed9f1a3c8c9eb8edc8dd7189c20941e78c4e106409e800d11c623b42098a88827b0c7c31384190cea04f40f388e90dba1e243d180770dd61e9c4768a89089225dcb2591d904de2c4c7ba8f211db637e412f82e7163a1db48324b13886e008c7968c791dc52a267af84371f0925de75384371d3523b618f86270cea1b7403b8e23089238ec6ef825f23b2379c832905f0eda380c1378c1e91d323a470b8e31085e38aa474c8e9087a10dc7b248e99eda10cc7ca41e788320c7c3c486270f4601dc09e86eb03ce436c03b41e79c46420c18f83fb07f2164c701807703ce47646f382e700ae0c7c31386750d8a38e447492fd0dba377c5b4825b03722134430828f047208fca008df491d3380c3728e3b0892097413789788dd7106433a86c511c60fec1fc84e708de25dc211842b1c7a38ac96586dd1b9e38e471d82410bea19f434b88e911da23dc3fd91c31bea550c0d682a707321c6412786eb27e125de47186c51c6236a46d28427009e3e5496586dd1d023eb47d7824103fe25dc61684a1049a3cb475380672509238e4718e3108423db2471c41d0856385a459c8b31eda106c7ca48b387fe108c589488bac763c3a2eacd551e0d04f620c808a80ef0c7c3d386271e9e175403b8419027a19d444588b31c1635547a084231e8e1b747a9942f165d22ce31384190cea10f42158f471e824b4436e90831cca3d4c78f801d1715222e7a7800d006e382c21e842b1e8e41c47a0413d80ee10642ea87a70f463d5c7a7831f03ba04f40208043006e3adc7808e0b06ee10ac4228f41101e476406a8ed8827b077420c813d1c1610f42158f471e824b4422491d92106399474b8ed91e3e00740248c80827b077420c8d55042e08447a08f011e3e108c3118f4725963d44732911f107a1afc3de92751d2d01de3d385d500ee382c6aa8f411e9e114c01b8efd1e3e016c311813d1db247b444c8853011602140ee805d037a096c74b413d8baa1e9c03b8e0b006e4a4a03bc7a7027a3b64025888b1cca007403b87a71e9e04f476c8a891e82144c2ea87a31eae0c7c3c48807101a43848178b2923da154478f861b11c63d4c227866f16623d1a445c7a715123d042ea92cb1e8e542c3d385d525963d1c7a7813d1db22a247a085130f463d5c18f8789164e238c44588ad116643844088b29250e01f478f861b03ba41ec7a94b278f4e17549658f471e9e04f476c8a891e82144c6a38d490c4e19a43378b271e3e019c0ec907b25061db47a98f0103ea1b445aa4b279652226440881e900f92a263d385d50f4604f476c844515124ac4237804b063e2c9c7a392d1089239947a88e97003a024403b8809102a09040544b278c4e1e8c3d3831f0baa111454492b1095a2c9c1fd8d471a922e042418b7f09f12e062ea831f088a1e8c3d38a8907f64ac42c98b6896ff149c2074b69863e189c247906508ce2d663af85e8964f2a241fd859316033f742074a899eae010402182db1d6e3c0415a8a8891c7139c27883fb00823ada09ec5d50f4e04f47a0844523b104f63d3804f11c604f478f48e38baa1e9c3d18f5720ba19bc335820b1e0217f401090f51cca4b2c7a38f510dae27b209ec5d50f4e238c40386bf21c22ca428686230f4e07a43de917d260e04f474b48e3809e238c7a392cb1cca1a6e00e869a91c7013c24c8e9700ca05ac8858b8f1cc9222e28985508bab1e9c79d8f4f0f463d5c2ea8e0b245e223c4088023164e222478f8077009e012c7a08ed923b219bc82e4889809a1a6e0f480788bab2c9c3d387a31eae3cec2fd8f4f1602189c4718f470d36399423a83e1110a223c87087fb111217544458b591e82018c8df4b59892e3d4c5948f1f166341eca854b298c464412445c50d089a3d042898ed920ba017c78f81df24ee3c022eac7a70f463d5c79d85fb0d3639947a78b01164e238c7a3847507c2223c3fd92ad1e0200d42ea488983ba085c9568f008d371e9c01885d59ea21e9c4718f47164e1e8c7ab8f3b0bf63d3c58087890dae11cc1f088891116239c47b8b290d2e176438c82a70baa3c0410b95428bab1e8c3d38f4f16023d5c79d85fb164e238c7a3847307c2222447386d716521a5c2ea888521c2189c8bd81dd03be3c7c82e94731db21db4943869a965308e411f92df1e01238e59387a70f463d5c79d85fb063e189c22a8b290cea1b747a88f5311a62cc473248d388f200a447188d2966300c4633942f1e822cbe2508e9696532c9c3d187a71e9e2c0479d81dd042e3c048bd823f1ea12c9e3d38f3b1e9e189c20c8b2696273d9420e8f7e95ff3cec7bb8f051db63c8417382b106652a3638c85d705890c7e33186650116031a075c23f19fd031e301831f1eda))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb2003c13d000e006c08f80af1e59047e08f842302862cc41088f228287355421e90831c05047e79380af8422420c598401b800e04f40ee841900ee0c7c3d387a30f12006c5988037042e0fec27380af1f46594417190dd1dbd02be003801b02862cc4916831f083200dc1fd8593027a085c05781dd00ee1e8c0ba8fb31f0a3c3c15885fd036220f435f917d11920b84771811f0a0a3f7426f947e823f047c6a541b1831e08fc7d6411f8f463ecc10b8f0f0bfa01dc15884e703ba0c7c31387890ebe047c29585bb0b663b8c46482e70362212c1989075079e470c0c281571d01047e08f922c82eb001c00d8b31245a0c7c20c803707f6164c273813d042e02bc33581dd00ee1e8c3c484231f1a3c1c15885fd05f220f442186bf11ee1c642eb82c51dba05d429581e71fb905d621184191e0e3e3415885fd05f220f435f8b31006e0fec273884311ee1c642eb82c51dba21c42c981750a0a137c19982e128fd05d620c8f07056217f417c8b31006e0fec273817503cd0be60c7823f1f1105d641e88430d7e23dc38c85d7058a1ef476e8e9f02ea448a0f3c419166200dc1fd8f070286164c27c85cf09063e2412686d7047e12d45cd41439b2635fc2118da48037001c09e87a303ce006c0a18d931b4a343c21e821718a5050e3d18007015e079c00d841923b2050c09e81dd00ee0c7c3138789066e3c3c96b907d09ce0b8c15982f91d890cde3d18007015e079c00d841923b2050c09e81dd00ee0c7c3138789066e10f478492d720fa139c17182b305f23b0219bc0af1aaa1e8c00381e7003610648ec8143027a077403b831f0c4e1e246fa92d720fa139c17182b31bc60be6207875f0a4e047e08f85e885cb1b4461642e385ce0ccc43681b10d7e22ba0f3cfb31f4610f46aa8e3c803701dc003841923b2050c173813d03ba0c7c3c482b10bfa006c1fd84e7066606c6437886d11ea1afc54641439dbe3b8c21e8d551bcd047e23384f88037006c84640af863e189c0124007863e189c00380258f861f142f44007815e001c224841923b24b2c03b802519ea32d48418d3101be314c031800481bf007463c40258832001c01280070832189c68440af800e4b2c05790831cc102be96580770832001c8ec8e51190e1e8c7438c89027a07743c482e7004a006c021908d1cb50096004831f0f46189c1fd83f9090a11fc27c8b008013149c8324007a59604f433581dd083201dc18f87a30f12001c0128037042e00247438e771cb63a1473082b10bfa08fc0c7883d0d7e232486e8e5080130c7c20c8025006e48b4237813d042e1e243d180770cd6001c0ee80091dee3ccc013823d223e210440b8b1924ea3a52047c027047a2c642ec88190ba221148e14009863e1064012803707f6139c916846f027a085c25681dd00ee1e2400480270baa3c3c78a8241023e43747674009863e1064012803707f6139c916846f027a1e243d180770cd6001c25681dd011e00247d98f8d1f86090c08f90dd1dd50026273878905624aec421887111ee207c4208817107a1afc00490dd11d9002602d8008811f106401b922d08de04f410b81dd0baa3c5431182410bb249d474840258f121e8c18f8077027a19ac00392cb03ba009417c804d0e8600748ee802525961d0c3c487a3063e01dc09e81dd0cd6001c17c804d015e023c170876722fa06fc0dc861d04aa03747c540af803a0be402681e708324b5c59780a9a5824aea047c02525961d0c00e87890f460c7c03b813d03ba19ac00382f90dd611fc237804d03ce189c27383f3015e01d4404880d102a207483a88f510e24aec5978009054e06c411c8365163202a4047814308564c1c4648da91dc63a9c12a84f900ca05d406f4143809a360455784f90fce40543c380dd0a56095476e82e70371002600481bd0ba2175c38c400986660b941718257001102be27387a303ce04f403b80af003a01340ee83370856050c7c44337803a07747d6814380ea0acc2df8808815f3b142158ebc8013174c19b87b9070a09e405480af028600242c4887301ee209c0a847439d0210ac73b46eb8832133217ccf2d08563c8a012c7a303ce1e2418f8077027a19ac00392cb0f4e388c70186231b9e38c425681dd08321e2410d92d720fa38e4273846f090a11fc120811f1bce0be46f191d71fba009415984df07a20b842ec91e31bbd17663de8b19102e21322dfc0250482205440e80f7001202a21e8c7d522f90be66298c5705f213e208fc05b0a262324173884b109e20544128871205e047c09083350a9e000c0048b19015a15fcae242f98b9a14ac0b791390b7d056e170917c800f4b2c0ee8419042242a459781e7000e01041fd83f909ce11bc0ad8021257621044228817101e2be40108e77047a1d0a0adc2b10bfa373c71c911f047a009c4208843211a239c40b88f705c22c6438c8ddf0bb241e434b86cb1c75001e59382f9000e378c6e7802506ee4234421815b2555001e010800725750be67188f851d8a013c977415b874e210c47b881f107a17f40d98749000e314462a8de31b9e0f44278815b047a1c6400480e1052a17646f382f923e621a412a87f506b9001e422880f1086207c2ba8ebd02b6001c97741e79f6638f42158f8c827b106418f87a30c4e19d409e800d03ce010401b86eb2c96075c0ec8b31266a1b7411a92b90d0a) (ReplayFast.packedGroup 6 0x438c2f4860f0c5e208c41fc891105620be3ce87931b4120ae8528db8904720ac69d46bb8f8a1f0435d8d151a6e185c8f2914b1a821b1468b46bb8f8a15cc3e1837b0ad2158435d90e30bd2183c31788231aba35943c990a4904717c48f2864b0f26370a40fcdb923ca356235dc6090d76185c6928d2d0daa444a35dc891246236ea2ecc7c50f82207c41188430d7609546a485d91a3220bc8a5862d244117666c095c310a2225c594850d1ad2016c3e085f12296176448486c50f1243bc6e546bb90861f0435d8d37107e452a421c6150c2e346a35dc7c50f82210c31686bb0d8a452c6b448439b961f043c9864d107f1b1406e482f9a36346469787930bb1208e3e287c30c1617a4307862d104634544488d249047208c41588911f8a221c6bb482b9a8a1a9c2f68d3e904734ec4488d9a903f207c69c8d79214a1e746b8481f9b8a185485286cf0c9217b440ecd3f0f3a366a40cc6bf229e34a42508d1a902b347c8a78ca28fab17c42f78d608e474b5c26092e682ab131436e80c502aa3a0a0c7c213011505560aa84c5018a063c6e7447b83d6016c293418f898a031426386c5242611ec0c7805d23961c8c40a8e751cbe39b430a81eb0be21f5240ac0c50e4617b473b8e610c2a07ac3eac64911aa07ac02e9199001e0212391c05d23961f520c8c23f0321063e23d84c7242613140628723031d1f563ea841f085239a23eace67086a39c2391d2130e45063e26280c5098e12b436287d503ee17cc40a86170e86192472588d7047e41d40c748158be607dc72f8e5d047e185494c818e8fab131426386c50faa397c7258e590e8641f42f88e6c8fab1b142f687d51cba391c3a1c0530e851f562f684c70d8a18543ea8e451c8607ac01a864911aa438486e8e4923da39023eac5ed0d8a0154730874383d6096c293447b898e484c26280c50d8a021c3918e771cb6185406284ad03ee17cc32488d720ea063c11f8e84831f2e1c57b818f032233fc2318587070e00ac415847a8e473a042148e7688fb08fc72b408780c200d4104808682ab1d0c26280c50dba131c256847d0e461f541018073018a26444f289551302118c1c5821f20fa055417b802310be39fa0aac58708f639b444e885f105e007c0aa47d5898a1b740628e828e4710b43ea447d898a031436e84c708fa1c8c31788b1081e004c00685b3216a206463b8c751cfa10dc40a8e6a903310e422085b31cd231cc638881587ee0fe427c87f58c0e58da391ce73088239c223ec74300e6131406286dd098e12b44c889e512aa118c23e869513e2163c81d92e90fa20d7c1b1839d13ae26ec14182791302269c10f86ad0d6209ac58a872325fa393c07a89e688fb161c23e889d105e4b1a3a1c4c5018a131c82f8e77098e131436e80c50e863a0c21686c5161a26044c889e50fea081c72c885f0d2a008c00f89f11caa39342c791f10fa11fd6039822520fa3a1442f80231cdd1f562158e7c8e87080c741471b868e52aa34fc4bd0d1a32f22ecc5f1083e44b22ebc4ed0bf61c622eac5110c3e1d6a2e9c2bd24d116fe30b864a8a8f1e8c894452b9332261c14189dc8a4f185c87844c98b620edc86286a910725352242c3ad0afa58ca1e8c69f21610cde1c6868f19790cc62d2857d20a90be6192952c83630f043f64195804617dc1f241758bfe241209ec02b0bfa065208fc23f03ea43da057c2cb0e35006e0f08d34800f01dc3d387a30f12106409e81dd0cd6001c00d80af023e085c1088f271e423cdc7968ef70bf613b4b38802f2576113442188450a1a40bc44681b10a9d047e003811f11c62a24711411f827a1e8c03b84190cd6001c05788e311d2047c0ee844902ea079e82f8e0282eb1064011843712ee3ecc796815d2152202478790752575047e0ee8f771e42385c7af90a908923c1474d802102ba20fc95d40af8f121e8c3d38077027a001c00d80af023e006c7b281dd0832079c74d805304b605d44718e171ebe476476d82e718f206e4001884f104a0484286906482eb3ddc10b8f05056207740ba82f90a8e3d7a17cc6232196437476d41e79eee077420c84491ebe238c10b888b056205d486e83d105ce3b6a0bacf770066141c16d91111d75047e3c487a300ee04f433580070f4e006c05781dd083210dc20e811f23b222cc7118f8d042e17ec276888b005e4aec422888d07ce11bc266411f8f121e8c03b813d0cd6001c3d3801b015e107421b81dd083205d42fd84ed023e085c4748de71c46112417380571bbe096c0dc884b109e40e4412902f20ca1434090854f000606c62e084c907cd05d63c487a300ee04f400387a7003602bc20e84371f1a3e8c2a38e3c823f1e243d18077027a001c3d3801b015e10740ee84ed023e222c76e814385620b8a08fc7890f4601dc09e80070f4e006c05784ed0bf610dc0ee811f005e0ac495d82e3107a210c76f86bf11ee112438c8e8d0bae1ef208fc4190c4e485c6fa40af836610647b68fb31f2a02bc4718e311f0a47642248b1312ed02be0ee82171e1e00bc95d883d0d7e02bc8ec8f850c464c1c3de825520e63a9a057d3d71dc5006e0ee8419095a23a44598217042211348ec850d003602bc7b68fb31e1e3b8c01782e700ae4aec41e86bf22ca06e47d7825b25fa3a9a057c42f1eee3c1457f8edb10da0b9c02b8823231a423200dcf21085e)) (q (ReplayFast.packedGroup 6 0x36ac546c6cb1859210e03f884304452a2603280e725f1279e3e187c10efa1dfc28682e11331210e4c88d4906ce0dbc1ba80250cb2189c32d86250622210c1eb89e6949b1d346e549e7957e2a541928aa493cb2f5c5e58bb306422f8a421c37506de0c4430289770ad215bc4dd8d7d0a5e210a4ddc42b1b510096302802493334504594499180fe315a4bbc7c50f86554a484c79d0f32367a482c85f0c161f142b9837b0ad21584871862f120a370c3638fc4920b217c31783d9120a36e469485ed009a242422088de920b182c36386cd1a4a362c88392d110a231ec407801d1b3611041b948fb809a23de46e880f119123be23c83e291db013448448e38f8a1f0468b48df9ae2354c6ce862f10bd232621c90d0915f17b43638646911736642168c3e90870de41b7826d0f82346c6bc82e904ba2e9c5d0874d175115466b4842118ad06de0db8c3f1ae210846a941b7836e30cc2158d4c836f107421b8c3680ff07741048213036e10642a8888b00fe4c8c1ba836f061e106401a83790f8615a43e0856f108614c445787810f0e182c1fc87890c5a09b447188c91a3633946bc8d7105ce1b3c12e843b174a2e846b684c50a822e8a464c4291a3e36746cd88c90d9e17b446f48e39a7610a469c48c980b623248b28cee80ff222c2a881b70426082410b81dd11c615a42b7853910860dd41b7830f083222bc03f8d7125ae34e468d8ce51afa22cc1738515227e2f6c66384ff0f61238e03181b708324a2a417c82f1a9122ce3c8879d1a89222e44581b680ff10a468f8d3b1b42366c02d879300fe17b436a88de915f22bc20f84291aa522be6b884351a99222e20c88ee910f4894127485d8bda17bc6dd4823851e217443086bf11b24c1c32385ef1a5917663678dc48aa3085c6db42c58f8a1f0445941b7842e06dc16285511ae90b160db821703ba222c35f82131a7a082469182c519d643843e0805b0c464c1c8be8b2922ca1ef412a82e111ee14348b68dae8aa306dc10b81dd11161afc1098d3d0412348c1628ceb0f861f042a88ca704b6014c3de81b900fe183c17089771b65154610b8209042606dc0ee888b0d7e34f469182c519d642b447142c58f8a1f0402b82c505ce459430781b9104636ba0dbc88b0d7e084c10481dd0f8a0dbc3e083750bb2235c81c81b7061e154430b914f115e1f0c2b487c10ade33846458ce900ba221c67988ed19ca14c402d878722ca18b467748ed8f8a15cc1bd85690ac218cc871885f0c12338c6768cf1109a339c225913a910f33a42b4856f0e920ba444385330376339412e924119dd22be02b82c522aa06f48b28d411a8a09544364551841206dc44590e119be15444218d1b23da347a2a8c1b70412337c1098d1506ea0dbc18781dd1116176446d902f11f615a42b785510c6634bc68f8533246d154645787c50f86217c2f48d190c1234b43cc85511a5e0bac376875b0a2a347a2a8c7c30f821e1c2868550915f1f143e187c10c1e184c42f85e91a5e346430487870efe34b428687890aa3347c2768550836f077410482130bb2235c81c81b70c1e185c47641b783ba222c35f87c30f8206dc457914f037a06fc12a82e111ee241431989778a5a1e1a482d0e103ba1afc8b281bf05c206f412a914f0ae61f0c2b485610f8215bc48287870c5a23cc65549058a1a10144798c9c91ef0b8410988f711e6325247bc1dd11161afc03f88f3196122be0db8209111643844578d1b080a143448288f70f8a0de41b787c10c5a224644886c2920b206484f8c9091ef082468d888b21c234bc8bc8d1e91df00d486e48af8412084c68a81dd0bb2236c81788d7207200d41b78375115e0c44697879311da17744778cbf11ee3464223853709ce4c5428685511a3d23de9018d1e91df017c6a58407010923b610480350f8a1f0c2b0856f10be17a468c8609033e34b48a88cbf01ce4942457c7c50ae60dec2b485610c664764871885f1a3e112c3048d191a3a34944268d2c836f077410482131116176446b90390d7e1f142b987c306f615a42b087c1000206dc45786330a5a438c42f87870c120b844768d1f1a32458c69648eda29e06ec12a88ef194632648b18cae915f06dc00081dd0412084c44585d911ae40e435f87c50f8222bc02d88ed11ee241412e886d1af124160ee81bb05c223ca47bc37906de09b4316885f1a9a17c41f28d7109ce220c8b18cc71fbe35ea457c209042606dc00081dd0bb2235c81c837906de22bc136862d10be3464661862d10be346468d80551922017c0b5910b18c611e469248af9a3601548398c90836f0824109888b0d7e06dc45788ed1a36015464848eda29e016c64e48af86ea0dbc45748e99a72016c68a41b7836e238e1ba836f0412084c457c311108d06de457820906f20dbc1358931036e238a457c37506de082410983110002222c35f87c506f21f04457826b1346238c8a7825d116632b2471c7c50f82324412f88b31a5122be1ba836f0412084c18881dd1116176446b90390d7e0de445781bb11e609b497e8b910896346468e90d51a4922ce31786c2915f09541ba836f0412084c18888f2913b1e4c3c88d3a9123427c135488b842e0774104821311aa17646db486d8c5a1b0a42fc7c50f86182c2f4484d8bea13b423983e09047095436145d98f8a15cc3e1837b0ad215842ec86bb0c16) (q (ReplayFast.packedGroup 6 0x476a4c8c1ab0872106421a8991187d01fe6248c2b06f20dbc13681eb00fd264603e92a088cb06ac21a843908324a8c0318c3e811301f404441ab80fa082c0d58c430832575a105c60512ed06ae21b8d9880ff097458e407d88ca01f420c905f00fa06ac232820b00fe30dc6ba8909888235c203ec1ab00fa36023f9c04b119115ae641919f195d01f60ee84650416081c4c888f70c121fcc31b87c50f8215ac03e86c50daa1b3c35c8db88ad7008c6d88d990ad6458a03ec02300fa350c69d879724ba458a03ec07d101e2374484864c8fe72c044c881ab08ca081c10581dd1a9a34dc6ab88f70c1235646b086d50fe52c064c881ab08ca081c10581dd0f8a1f0c305885f21fe23dc31a87939af234e46ba8d7d0d9e1e4c9824aff895a18dc03791fc956f2b0455b869514d1244e01190d491ef1f143e196128fe71e643f9864c91c715f4b1a41ab80fe06ac62b483f8d12233a0d5c1ab08ca082c6db41ab88ca07743e287c30c2a10b40d5860b10be43fc31a88e311ee20fa415d16f105523de0ee842d259d1fce46e880f0fe5238e23281ab10be18d43e287c30c1643fc216820703ba35046a286cf113a193446a90e1232a34ea0d5c8e3035637242f88023009e07743e187bf0c12232448988090f1240e439e84e70e0106ae216861503ba06ac47b8862835706ac44c48f78a1a119447b8ce315ee35948ca8d5295ef1f0c3e08635061a1e1a47bc5131aa5238e216861508ca081c0ee88e31a6e4b3c91848e383ba1194103842d009e23dc47148df8f861f0446f48e38c2a48c46a448df8c6a1df2232c4651a6522d668f84390f8a15cc1bd85690ac222d469790e30c12349469686d5245e1e5c92e48b5887217c401187c30f7e184c3c886a72406235c65f903905921c048b184e72b5634b2421cd1f087e217c3178d290ad2182c2b087c50ae60dec8718d2f0f224b3c852481f8f861f04a5f45d98f861efc58a446580fe315c57b884308ca212c81c88df116a2bdc23286bf11aa176421681dd11be2c3c3ea881f1a2636ea40fcaf708ca1afc46a81dd0bb210b430b86490d8a44b43c4804d11be244458788e31f8a18b440f48e38f8a1f0435c89e71b85237e4218af708ca214440786bf11aa176421688df03ba2c3c6cd88e11b75237e30587c30f7e0b2c3a284ff15fe36a22ecc4650d7e2354428880f109640e457b8617108607743e187bf0bb2238c1ec860b15120b2c3a295b509fe1e2457f8d8511be10fc8524aff8926336a544c85f0c16217443645d98bb2238e45a87d5009a238c46488fb9ac21e5c6a948e38c2e16fc323844108721b3c46f48b58f861efc16586090e8a139c6b487018be210e48c445d98f861efc38085ed10ba0b2cada87890bb219342208d9a8e03185c3e187bf0e020b2cada87890bb2191a380c8b50832110c38048b58c160de41b385610ade4b5c9128505049e2bfa436c86d087e4c0a436c7c50ae60dec2b485611ada363c871862f1b2236343c587df8d9e191a380cb0f1aed11960268af703ba11942208439085a1c022ecc6c50bb2238c6c04701a2ca237a232caf71086077454484651ad2008c580446583ba210c57b8a8908ca23ec02681dd15ee2a2446e880f0d3623548b2914f1b5a09546ae8c9918d20254380915519c6019416291991a991c066ae87c50f8221b46b244658faa077402691650c2e06fc1708dad04aa2c3c324864b0d8a1e243808d130fbe008c6d6828104ae077402691650c2e06fc4448809101e40e4661846523111f7e3e187c11aca40346ae47018f8203746e044658f7e1f0438687090e02229423288b5123e1f7c5f8834517912c062f887c30f7e0b2c30487452b6a139c3c483e5204216fa544c04d15ee185c421821503ba45945448b011b1a1b6459782cb0592370466885ef003e2da632491e111112cbe02691650c16185c0df82e10f8a15cc1bd85690ac21f045978dc321c635e403e8807101e438446e8b290c9a14343c48780965f01348b2914f195a217c3e187bf0e92455431c8cef00d22cbc63f869b101e2374689864d1b821e24ada4b2f809a02546dc908718c2039c46e8cd1101e47ba580caf703ba210c30b804d037e2a2442f862d160236b412a807d1633185c3e187bf0f82201c40790e111ba2ca406e86c50c9a19243c487510bde2c546e34b0190be18b4317914f0f861efc64e8d7d1ada455436c8ce51602203c46e8d130c9a35ec3c48b15859656d2580c065009a1a6c03c8c6d003e02549848cc695130774026916515ee453c42f8dad04aa185c58088d511ba203c34d8b130c5e18b45448c9d1afa31b48aa8095241e3392544c85f03ba2bdc30b914f009a459458088d511ba203c34d8b130c5a18bc87081bf05c2210c10a807f1512453c6d08c311946455404a92b519d12a26594850d0c2e47b4249919519e6335c5448cb0962743843058cad18fe4b4404a8d9d1af246648f6806519dd2c060ee804d22ca217c57b8843042a2c3c580862d1b712c06587804d22ca217c6dc862f16012c3e36a8c609603217c6d682550f8218e406e86c518c236fa557cd23009a36bc8b28851101e1a6c63b88970c3a182c9688d991aea47b45578cea95ff0b248954af7908608546db4aaf9a4601341bc836f04da36bc8b284a110a2329c40780650d36466c63b4aa58472217c026862f1b5e) (ReplayFast.packedGroup 6 0xf741ef85d900fa4bb469f8dab1b76579c622410980fa00fc01283ff08b61534a9181088a9b11d403e803f010601740ab849918b50bde8d78c7a848f01f4976802507fe06ac3df82c91b761c4c380845a824b01f4012848914a5009603e8da9024a1a5c30a82f725da24243c480252406336a012c2f70c121f0c3df8da900fa4bb4a5b874505961a5c30a812503561f146628d37004a338c02c851323da34d444a8d190bd2209431a91a505d63592012c2f70c1236a403e92ed035600940928cc5048e0ffc22e8c33009e47bc40390e1164646546b242f78d2e18540928da9004a0ffc0d5807d0f8615843df87c10ade14043ea82f711f6358432588d511b6438443891ed19c62c3c2788cc50a9a11746198713232a218c15382c91aca143469b8b230666177485c4b0f8ade158428081ab00fa2c3c59a42f79b5215bc2b085010d2e1854092802507fe06ac03e82f7165e2d2c59a845d006a2c546e488e10f2e235490190e123da491c65d4b4b89da13bc6268b1519a92cbe34b81251b520bdc30a81ab165e13b46a18c4d0f3a15348668cf111aa43848f64b2f8d2e36a42b785610a02049401283ff035601f459a845d0a9a0ffc2b4856f0a622d2c2898ce10f3a1ed45a74125804a04946db49098c1224222e8c2cb296e1d12092c1250406315a092c125011a35240d5807d004a36a401a812525da182448482010f12355c66684ef248e33ac289927b0ba2409a568c511204a3232092cda9004a15842b78501024a355c6d88ad10a9a33aa545c2b315152b4627683ff0ad215bc08985130a622b42092cda90ade15842808035035601f430a87d5024a358459791ed248e33c2597c1ab112640e48ac8cd5162a08046a14b1580fa1c02092c12503d634ca2eac1eb040234522a6c03500fa491a092cda90f2e18542b785610a0200940d5807d024a15348f68895116e2c5427684f11aca331437685d505c20baca398d370bba1e3a58ac5130ad20ffc2b7852f0f56301a2a6c56907fe36a42b785610a0204942978797006a009403e854d248e33cc28887ab0f7e3044603871109da13c45e282c9198915366d4856f0ac214040928797004a1ec4100856907fe15bc2978d451a6e144458a41258c2a36a40d5807d230e417409291ed0a99049603e863528e60b842b783ff0ad236a482e8531230e1d243cb84ad03561efc3e08893112a40e4412902f165e01645a984ed22c6000c0924b53840234da597c07d20ba461c2a6c20119c104962898c0b0a9a3024092857d2cd9127624e887496471afc3e287c30f822cfc2f486350c5a34646ae86a9260d20fe3e187c10c6a0c1c3bf4713967a2cd43888b228e0300d4164952302190f862f886ed0f16191446b903911ea1c041f08713107e3112587c24708b92c0618881ed21bd21760f88d328f1f00fc96147539a7e081462246979b6e0096012885d0c0a0ffc0d5807d0f8a1f0c2b4836f0ac21f041ba856f16021d242978697121214043a98d531b3e2c3c66492c51a761e3c0ff8b6316ae1d642f48b2d0c560c42587c61f009e1f042799151110a43847aa840519d22c3c5a9874d169d1d4e0128b0110ba1a5c2b483ff0ade1d2429781ab00fa14448ca8893112a40e48178b2f0ea61e3491791c91a6e4b14662475380fa2174580856907fe00942b787490a5e1a5c30289090a222cbc8ca8893207206ac6b08d430ea64b142778cd4965f1e540ff8b568ea706543a94b1589da301a34bc6050f8a1f0c34b4b0f83d207fc68f90a71a752c0630287c50f86372c31385e88ea715bc2b085010ad20ffc2978dbb1ab2366c3a98fc4954b07b4883490980fa1f0c3df92ed296e1cf244ecd691b5246046e4402590ba227403e8605036e06ac3e283790f860dbc01285e90c5609b44458d32804b009431581e91a65227603e8605036e3712445c25d163d217603e949f18ad1d4e276878d0a22301a34bc6570bd106ae20c8697035641f444e41b78c4a4bea0d5c697035610643a992d7036d12262b9856109111d4e34b81ab036e21743a9807d007e18140d6869703560de41b3888b11cb121c127488b921230dc6b6843d1ae121763a98605083201f442e86790cee189444588e525961b92484c9091876108c61f4909884e10ac6c248e58d2e22760d581b6911701f42b985610fbe49f4248485d8d2e06ac03e885d2a4e06da42ec5610ade473a3efc37906ce093a3a9c7530d2e06ac6218d750856222a3a9c1ab0d2e1d4c61b8429187d1d4e0d5842d12111a5e20c85d980fa022a0d5c41903561d4c03e95d6835706ac10585d91aae18fe105860b11ee348c03e927d03d22a922ecc1ab0832110431f85d904061a5a2ecc7891aa61f7c3c5889d0bb2367a3efc5690ac21f142b9837b0c16438c6d046979ad2217c3178d9d10be183c3ef907d08de01f493e823911ae23946cd86418cfa1b1c34b463f835610643e2857306f615a42b085eb0c8217b431f88f721c634946b4807d06de0dd4a9392d710ba0b2c39983111a7636844c8c2e916591d4e0d58c330832082c62189910ea630ea4c8c43b187d1d4e03e8465a4fa182c1bc8367110d06ae3e283790ae61f0c1bd856906de15843e08375035617c421c846511ee438c2f4860f0c5e2644023806d00d2018c2068c23063209d460e8c2b189e3124177826117422ea40e086a30ea6)))) (q (q (ReplayFast.packedGroup 6 0x2a32162c5690ade14bc6bc8dc31b3a34a40f4851116a909d603984ad00fa000493e823910be182c0d5863b0da617b4057845f11ee18bc307837906de1efc3e0820304da2d845af86491642236435483b710ce218413a892705222014aec40af8002182c0d5807d0ae615842b7907d25ae2ce4247948f015e1e3c8eb41098f1e1412012c4ad0dd100063aa8109041600940398aff0001042608487550416009400081ab07c21b4c2f683e31a320134293891104aa0b146ae43e3800204240d580250eaa082c1f086d3122640e446b8c61040622d435d43e19aae348c01185f708e61d2c1f141098eaa082c0128001035635646d580230be20424692824783e2185c36c8b6882131f0c3e28755048e36e431785e90c1236ec0128d59004606ac03e907b021232a40248079101240e49178d9a848f35643aa820b1b56009400086cd0c22091c69288f70c1236ec6b58d9a848f35643aa820b1b5617c401281ab19a5049612e824682131d541058025040636aa012c0250212082c6c04109804a049461b8001004a35346ba803500fa042468d8d0d05ef533464e410980c20422092c1250fe6311403182f7110635646cd87c30f8a36e431785e90c1236ec276885d109a17c400084ad09121f0423a91332072235c91087c30f8a18bc2f486091b76018c0d586450c2e0f8469248839ab206ac30880010d9a17c442e864511ae40e4899806305ef01f417b485d8f1224246cd87971b75213603e85610ade52dc97685008fe736ac092c07d011204921f0c8f70c1201f481b86371682105c1f087d50f2e487c60047d5840234ea1f0c07d0ad215bc8f48c4a824b049400084ad091206ac03e87c50f86310c6248c330da618bc23985e90c1231340ca83e12486235c81c884d187d174612a82c487c3310c30b86131856313c037918b291e1ba45a141958f2e30fa092c0010ad630cc2398c430c2217b43648699095a12240d5807d06f20dbc3df83750ade23ec46986e3175e30645a18c03024a09b401d948f00d247a48c59183032a03c46278c4d05920f843888bbc8ad701f4044c035011104965a1869906f20dbc1388c59175e097c380408980c6020a000c0010ea900a669c836f06ea189c3158d7d1602346a000c001041636da000cd691b2a00040128d810112315a000c755000236fc2f68029024a3712293c1f10a4d04963e287c10c5e1b0c35c82550d8a049442e81ab116a149e026852684eb18dc3198d2911da370a014c073000218ec6df81ab00fa1f143e1948f04ea183c30b86130bd2182436a856b2072174432688dd101e00a468f8da10fe6417467445d186e636a22b5c63b00e6523c0d5807d1012235c35d864d1e9641741b987f319d10dce3cb879d1a8509d631d8073291e36fc2f681ab04ea40e446b91de84eb18ec039948f1b7e17b40d587c50f861b5432488dd101e00a46ce862f0bd2182444e4029835636fc2f68029004648bc44182750fe60dcc0ae88c90ba2011c2b58cf08ba301f430492ed11b509d603e8d371a76350c44192ed1981065603e87c30f7e182497685d0810f00d434c81ab00fa0de41b78087285e346c64e827504c2269a000cd950eaa0004044c03500c6112c04440018c2236fc36385ed035600046198203259e1922092c07d0ad215bc31b903700de47a41838533082d00066ca87550c2236fc36385ed035601f446981950faa30640578c4d000240e446b91e50c8a04943c4878b107e313a000c611035601f461f84ed22c60f840008c4f122247ac61547d583561b1c03e87bf0f82008c10191e511ae236481c88610fa9065647781ab0c76523c8f288d7207218446df86c70d3201f42b0856f032a41ac61092ed0a021b845a648ef835618eca4791e511ae40e403e88ef187e220c2768c2125da313247dc25504ba316461548ef8356479446c886111ae40e46df86c700fa1efc3e080230fab1f5466148db91ee32fa3eac98913161a54354828e8eab00946c0474ba1e62222123c1e9009a4aca092c07d03d6080c615844b2bad009609287c50f861a1c0128605048d1c4e3e2837906de1f0435c80dd0c6209aa012c687004a01f43a58499194e41ec69181e90e26310a3a5c687004a1d2c24c8615035601f465487010c62080c1008c1d192a461c04692f1196232bc645878b22d23d523a5c02500fa41ec3a582030e2630aa3a5c1eb00491c4e02e92768e03329c0f58c908d0f125c6e2454d80ba042603e9276804b35a40128489035601f43e287c30f7e1f04084802d1b7e17dc2a68605024a11cc5998b4716920f8c2f488850c1e195c31286270ca62d145a186c90d0e370c3a588cc8a9b36fc084802d01e6009424481ab00fa15843df856f0e02182428487130c2a15346c784f316a22d04346906a8a9b4354810854c8e2736246d8847309e62d02380cdbf0bee04240168025091206ac03e87c50f861efc3e087010e2636242398b4716920f8c5a186870bd22214364860f0d7e36bc46690ff0c5a348c6d9875522f91c4e3808dbf004a122403e812508e61b4c5a14701804a1ba234bc6510bd1042603e8cdb25da15bc2b085010211153630a86d322950f762588b5a82130424092c0251b2900a601488ee8213336c092847307ba04221efc4971b710f7630287c50f86125c6dc82478c4a17a2084c47300fa06ac1238109166a) (ReplayFast.packedGroup 6 0x232084cd4901ab1e746db408780fa000493e80870c161e3c2b0856f0a0a4b9c24387de810f000403e927d06f20d9c04380af91ca4b9a043c00110be01f4a9382a70356139c03f8451089e110c0438c2f1a7a34ec6a18d390f2e17bc02780d51a8a023631686351a82242c68a40878002217c04386350c5a01fc22784510356523c0468aaf18850236000807f08a2113ca47885f010e18d431684430c1e06ac04680af105648c41b98d9e815f235435f80af1a362d946bc40af86f20dbc136800110be183c0d588d5009e2374407807d103202bc694869b162502be3e08a48811b313461b8c4918561e6402d890a810f000403f8443089e114403e9527212a021c417948f14b9021e2b4856f0a5e36c46cc8d751b661e6c2888adc80ff01f4232800080f301fc000885f011a042431a85d5011a01fc31d808700fa0004a9387c1015e042403c87810e661ed203cc08d0002217c08486350ed618cc03c807d00860b12057c08d00fe02bc40e800110be04243b4807d14b90426046808700fe18ec000885f00fa549c0d585690ade42540848195105e2d5c59d8257880e14ba0cac109010e01f4000952700fe18ec046909510be15a42b787d51166175431b852f15b904961c78ffd18bd0426046807f0002217c084828f024a0424046807f0002182c0ca41259b52143412b8124832b065447b85d4851f18c42ea410980fe02346d488b3010e01f400095270c76425425681ab0ad2158459d83e9168a173c1ee408d810e01e4000860b00fa15842b7808d0211095e03c8001048f111c8e94201867a4252092c50d00f2125c24d8d7d193a145484f8ce4810f01fc31d807900fa000442f860b0f8a1f0c2b4856f0a6e4b5c973812521fe18d436c94270a5e08045aa8087032908062b480010c1601e429b856f10be049431a852f00fa4b5c03f863b25ce1f143e190ff284e1b640218247180a095c6ce82011a8202343c78dc109e2334212bc079010f125c0434247832a125c6b88d7d0a2a491c67241959af2370c2888d9c824b0004973860b00f24b5c29b807f0c76217c03e837906de049436c826d0c72509c12387490f7e1f045b08b21032a1aa43b48d9d207e2d743cb8dc0848f000403f81250c1601e429b81eb0522346a0cac7b70f7e1f045a68b6116be2c845aa85810b5a1aa41db84d71af230543f28495265904960578d9b0002182c03c853710be18b403f863b015e183c0d587c30f7e049404687b30e7904966dd85ef0f2e1b6432288d51aee34947e290e100b645e206ac6ed22f2443438c407f80f202bc000807f08a636aa03fc5d900f30004305807d04ae01fc3c7819500f218fc000885f0c1e06ac6ba8cc70c4a18ac00f8d79024a346a03cc19500fa0004305807f0f1e549c1658257095a217c307927d047206ac3e287c300f235ec66385ef003e080c36c824710da346c46c88dd21fe21844078d79051e342c06a8255193a3394182937a80f3000430588f7032a080c421800110be1b6403e9527032a182c10185690ac21f142b9837b21c601fc1658257015e12b430781ab009a0bdc03c880f11ba2a220cac07d0002549c03f82cb04ae49f411c885f0c1606ac61b8c4d041623dc3178c4318561b64624819503d623ec47f407f84ae000442f860b00fa1f142b9837b0ad20dbc2b0837505ca30dc617820b11ee438c3178c4318560c4462782e900fd0b9612b800110be182c0d587c50f860b94315863721fe18d4a47879285cb095c03e800124fa08e442f83df0c7e35d469c8d1b0c4a07fc02682e51af10f7e12b80af0c76523c03e800124fa08e442f8d771a7e349431783df009a30b46dc43df840a241212bc7c500021f0c305825721fe1a1a12bc257015e1b643688db900020f8442f42578002217c12b80af07be0f863128daa84af095c1efc0af07bd0a4624b8d2884af02bc12b8d250002080c027885f0c5a02bc17b81ab0522222217bc0010c1606ac03e801f1f8a333c48e878f1a7d0a46000885f0c5a01f493e82390356201c405880f0d7e438443088dd22fa4c1c59482910c9a095419287511632351212bc00110be18b434c80af0c1e01f4a9382a724fa08e430581ab0f6e304c6158c4f03d6016c48e8c2f05961e3c6268c210dda1e2c68985ef1046235c46a825711ea233c87087150e322ca42c084e90a32125433f88a2815f02bc62b83e10002217c0d5856b05ee18c42a687130d8a0f8c64e8d751a3617b43a143e385ee00042a687130d8a217c316863107c2183c0d58499192232c4653870100b617b432488d50d7e43848bc881485ef0bdc2a683e285ef15ac6bc80878002021c223807d0086126c17b408780fa575c04343e180fa0004057885f041618941f0847388a6022a1f1c499092e32b21f0cc37092e3122162c56906de1f041ba856f248e0c3c13ac5310f0102be05784ad0002217c13a820b0c5e1b8a13ac07d0002217c0d582750c4a18ac3298981058a125c0f48d1a858b07a4694427580fa000493e837906ce093c0508073095a217c0d587bf0f82117c371907d0c5a1ac49e1827504062bcc58f8b3d167e16241c781532976219a13ac5690ade14bc03984ad08be36646ba8db30a2227a2057c073095a01f4000927d0472217c13a863f0dae0b1422f80ae858b1894313862b058a0f8c02683e087c7125c68d43e183d2)) (q (ReplayFast.packedGroup 6 0x4688801b18ae0abc186882f1bad0abe1708d490002344400d8c5703f20dbc1ba8d3306220c3c8ec8d8122fa214440785751b51006e6a480011a220de42b4836f06ea15bc0f9801b00ba0184031805f197209ac6998d8119ee0c3c12d82e7055e372c29c851b17410ba63e187c12919006e00d8d3320be36a40008d111a9207cc1b3836f07ae1f141bc87c30ad21f042b78d8101aa0ba43ad852f0c6a41747e5830d0bd208443c487b50c0e36dc6df824b1ad208fc83f8b77063a2df23adcda91b02035417480011a2235240f98af71b961e542888bfb2b2a2cda174cd811b5215a42b78c7d19ed03563e287c3085210746db8d690c5601fe30185e8803736a40008d111a9207cc03f8cf701aa360492a801b109641d431140d599ee015c6a482e706de0dd40d9830f0f8a1f0c06a881f0c660ba42e8c31f0bd10ba66d48d490f8a36dc3da8d5122b635a206accf7036636a40008d111a9207cc2b4856f1b9614cc28a9093043a49c203fc1b31b5200046888d4903e60dbc1ba80d5109e22dc03f91d91b960c443ca862105d2174410e87b3165917463e287c3212618a4286875b0dda372430085e880ff35246d480d510a2225c42788710366000468881f306de0de46c0807f0ba2371413684a120e632e2311c0011a22108c214841d1b2a36dc6b492cb1912447c6df42af80021f0c3e08b1d173e446c003948c80ff06cc6d48d49000234442b4836f06ea15bc6e583110a5e0ba46a58cdb055e01fa2e8c05b0c4606cc0008d1103e61f141bc836f0f8218b40dd82e10ba2266428688908ba318b42118429083a36546db8d690dba001c89a41bb8c5a1f0c3e0900d0f0e14342028429000e36da06ac0011a2207cc06a8d810c4645f498387bd05c209544798cb881ab000468881f323b2372c31082e901aa06ec2e88dc491a70dbc1ba87490622437a464c1dd000234440fa81df18ae023469948bf9ad236fc0008d1106f215cc1b385611912094424882432bb522d626d85009167057c2818505007a181c24183f882970f0c11682991fd250ac0a583650e2e00644c795468fcf1f9c3be48a986e20d8c16a48a7808649f494e9280914719e431380c70ce922765278a5d0656292a443ca55247e2962441d4a51559001669080048fbb00448a245a990ce3f54862451d86fe58a214bc29710e512763a6936486b316a43dd84d70af2170c460891b11521f843ee851d06b21272436c57f242242fc42e48618a36372a42fc5b50fd121761c18204909b0f1c3f7481987762062421c33921210f461db83d090570f048164823877a406a40ed45f0f6e080c789448989124c9240cc339256d2056384961a8c9f193c0f981f703be3c72405c6690f65202699287f9a15e4dba3f9c23f1b7d1f963fe87cc8fbf109421f8e0c8fab580c78447b783ea077c0fb8dfe8f3b00041244799869653423c9c10d02bd17c61c885f08ed73c4c0f58ef68eab1a64af84753876642c23a5d00b26ed1d0ead993688e7b340441e80ea8e374f641eb471980020de41b3824a892b0e4424a4715899e3e52380c42d1c1d183e1e5860e8da342fc1e946c18962171a35dc3cd27191a6e1c88347295100a60fb80288d0f23047eb93b88cff0ce4a62464d9e924e9a322c3a10fa513d6a9888a709e90d5e195870b070a22e415b891906ae4f2231fc2a52a9118462ca937c8c1f1acc13845f79fc6353a2ecc3ad0bb117c619c92648b030e442c045ef8b324b722ecc37f2aca559a2eacffb02a1160614c833905b115ae25888be8a9b19a437445378692065c16d4527875a382228ccd3303c6315a274c8c31fb64c3a24ac34707ad122685785c288eb033475544658b6a173a227c1f703be3ca21f2c5b30a610f8e1de90e6851743ac14543e18d824b220c8c5f903210f7e11e8e7e87bb548448b4373abf210ac22084371eb90c0620e84291c2505d6017817485ef10d470e42e58d824aea162c4391c310a4680892c6851f0e4cac1420b87221c6a102c3ad07a507be37e80f3285107b627983e6823f17e408f41ab8602482a06ac2e904ba06ea057c5fd005e2bd42eb408d80c24732043c38d0d1e15f43e6407f8f2a0cca03ec5fd047a305c95640798a064d4c282404f8f324232014c1f31e89007e01783e4800301e46ca807d0002182c93e837906ce221c000808700fa549c1658d490002113c00f80d51b51007e000807f08860234014801f1b5201f40009527010e4bb442f927d03560de41b3804f015d06563b4852e809f0a9c273873314ba08140f78c21186e30ac5688635189d00a603e8001009e007c03e80012a4e021c16582a710be182c0d587c50ae60dec2b48561032a00a410588f721c6310c69189011b6500a661b8d75089e00a20cac07d000249f41bc8367015e007c6d4807d0002549c04392ed10be0a9c0d584e700fe113c6668c4315a236cc31686351a4607b4557401f9b5201f40009527010e0b2c42f81ab011a30bc00f8d3d0416189c315844f0052351447492d709ce1fe2046c07d0002013e228808a803f01f40009527010e0b2c30581ab185e007c69c88f70886345496b81f10e662cea00fc07d010e4bb4000952705963304617801f1b52182c0d587c50f86013c0468d45232a226444b881111ba124c03d8d150ea643fc6ad8d40811b013c03e80870002549c165885f0356) (q (ReplayFast.packedGroup 6 0xdd421580d518ae34cc18c821905de2caa057c065003e013c6db80391b02006c8538d33015e2d5c3a7917d109641d43118da8815f013c6db80391b02006c10c89bb18ad01ee3e187c10c4e1df2032c0391b02100400fc04f1b6e00e46c0801b0f82019428680c7003e34cc10788df167e293459d401f807236040278db70f8a1f0c03d8dc50c4a007c05785e8818f1e9c6e585111b5102be31280011a221f1430186611ad21cf46df401f809e36dc03d8dc50c4a019428680391b02006c0008d110f8a1f0c3df87c1167a2cfc8a685e91b9217ac3018d69003e212c8be82e10eb21e1c6e5407b80f61a640d9837906de09b4445407b8d3206cc0278db70f8a0de43e1836f0f8209b412e8bad0d3a19545d54065809e36dc01c8d81003601ec0328dc50c3601fc44c8853011a4a54699408d8ad215bc853853080ff2ca42028d3300b2429c67b406580f6013c6db80391b02006c0008d110f8a1f0c2b487bf0ade18940328b3d229a17a46e485eb0c0635a46818cdb003e224c5948d33214e023429c80c7107d007e017903920ea007c388819280cb00040328d1080f7013c6db80391b02006c0008d11166e019610782191a66315c594802111322044444404f8072360400d80011a2215a43e0856f0be636a4214807b1b8a01946e5852f0a221e445ff8bfb009e2cdc1a1869d0d4648045e9406580360004688806503ca07f4699918718ad019603d8dc5007236046d4801b00ca20fc69980391b0201ec6e28da90852000468885f311d501962148615000234442f987890f4a192c6e488d711aa41d4870837723da128466d8cf71972039c1848065109204e4699850d230e218c62b407b807236046d484290c2a006c0008d110f8615a43e0856f00f634cc318807f1f960c1c8c387a50f0e315c6e4850d03fa218c8b388e080ff1f0c3e280391b0236a403d8d3321fe18c4214863b00360c6c2b487bf0ade372c29785110f222ff45fd87ab0e621bf438f8607176e2fd46b484eb09de0adc66d829311922f4c1a18b3680f710a40008d110be6079402d807b1b961a9c8b3917880f7016c0008d1103ca10a430a85f30c5a279c3c485bf04a6235417090e10375013e00081f71a2100e60008d11007201ec6db81e5009d01ee01c88c919b6077403d8dcb0036000468883670ac21efc1ba856f0c5245346e482dd056a01fc6b4850909e62f0c4bb8dbf1b521bb42fe878d0bae2f0447c865d0ff62efc3478abc807336a403d8dcb0ad20dbc1ba856f015e35a401c8cf70a66145482c8d3306320bbc5e98435086e36dc2268c56807302bc03d8dcb00724afc6db4039800234446b486130f2210d490190cd19b6235c0738d63007222fa057c07b015e18dc3148db703f204242208c57037b00dc86e410980f602bc31b862903f201b469981bd0212315a0fccdcb1b6e1e44699856906de0dd42b78cf70a660c6428a82ef17b6450c15787aa815f01ec6e580011a2215a42b7807f1b6e17cc05786a711aa1afc0fc8cf70a66455482c8d3283f301ec6e5807f1b6e000468885f3015e1a9c46b90750212315c01087f3214506f60008d111b9636dc2f986a711ae41d40108193054e237440788d50d7e184c00d804d092606fc66d82e123e201043a3905b0f5605e41a7410980da472a057c07b1b9601fc6db87910c26006c2b4856f0882315c03188b1227610546e28dbf197214cc45791ff11aa34cc35f826100a606f203fc7c50f8601fa03dc01b063601ec6db807705d202bc084801b0f861efc528833b2a4a37245609009157d042605791d919ee006c18d807b1b6e01dc41f8d3300ae1f043e186330efa143417482e11b52077446491910cee336c6b485eb235102be03d8db71b5218cc90d87c50f86018c2f48c570c0610dc6b4407b8c6601ec90b8c5680f7476467b801b1b520004688802103fa012c220807b100e1afc0578789107e207c69982e12ad102be6d491d919ee00046888021088207f4025807b101e23742f985bf009f417c699401b800234446a4801b18ae07e40278109015e36dc2f98221051a360440f91d91b5233dc220804b1a0e34cc112964a851b00046eb8d108443000468880af1b6e013c084801b18ae088482f8dd71b0108860578dcb051a1eb46db8d490002344400d8c5703f234cc1108aa511a6212c21c90751ad2433c157d1f119b50a360578db7009e042400d8c57000234446eb8d81051a089481b428d821235240008d1118ae07e46998221132102be02781091a920004688801b18ae07e41b383751b520abc6e5828d1b920b5c3d782b10dda2eec48080af085634cc6b48d810c0623da146c2af1b96006c62b8d491b52000468881f900421f143e186010bd225dc3158d81051a34ca157c04f0f8a1f0c31385d105d104266a4878902120ba46e587951b51013e2ba804f021304246d4404f8036315c2ba8db7055e0c346c088f7000234446a4802103f20b840278dc90c0e35a421c8dbf0eb633dc025811e8eb747643d98abe8aeb0abc1868d8111ee35240008d110036315c0fc80210c02180c6e48d6925762114446922f1b510c36157801b1a92000468887c506f21f0c1b38375061a36dc31585e90c02180caf78dc90aa236fc12582b1047e2daa186c3ff055e0004688801b18ae1f0c2b4836f0f820dd42b7830d0626375c3c48fca861b) (ReplayFast.packedGroup 6 0x1bf47ed87e4932f2964496814507360f1414c918502060a0c45f8fe9125d22fe3e18001117e0b740ef81f70e7634cc6db862b0bd1261652c817b24660f140a28985050609f44cb89ad016e3fa438b856913de2a36a0881768e2f1c5c09342d5a466040c1cd94f9048a0b5204bc097078a0a6416e803b048a49f40938a4d0a1227bc2ef8565003208dc069817695131ce44a34a87a4661c5c09380b714b205e44c647178e2e0c140b58a59246605e41e280b1012e09ac4c6471794b248cc14c839b29f21c5c058812694b348cc081829907360ceca0a82d500024ef404b8a59024e27ba52cc299067650540e48018949b0a649ad82dd06764bd214fc22d06c20a7c1258cd92009231e463889c90a73f5c48d885294975254a264a4987864e1a245c59328523f8407989172906122a4f6c66909861182190c32506422a1a4f4ca8f063a2ac24f3c57d266e4c924ddc3ad070a12142be83d30f2a1e6c9979604934f1aa48584999868e42ec085431791ae0c5a4c8c5150a223b4a4c7cf2d05de3b8a4c0ced31dae144476a42b5856a26024c4c6ed0f1a496a4c0d45d0325247602b917e9227010c46c491183ea380a487c1e91be9242e69381e903ea3a3a46ec4f100562372484c5b3082d24162be854b0b4212d499f88b883c73bd44828f2f03c638ca482c1fd03ca380223ac6a108e924065928f1f1e02078c70548ff9b9e090c71c48fb8b66495a47cc57d267e4c3a47bc399249d23d681b960a91df4d448fc87e891db0684a0548e981a6034400c81272b2d239633588e1844600d410e41d7803208cc884929f03ad237e14f937e8f1f182c3c748dd81c2321246dc31f2a65001e3d780070f69236616592a891af00440068138835306a41228302915f0eb42d1957c805300a4784489191224002178c37f05e1195619e88ae8c83164c32a41bb8f8606ea20ac3b1082912762d1849c83db051c7f3402d805a07b2180c42b060110c62f68640858b10c4162475b8b161d6a1b3c5bb06cd23561c994aa8b070f2c2c1430d80220c32421c3bb108522d62c588b48a8f18042a3413d856a04f2225c44b2425234e0008cfa9193000461348bf8002344217dc3c305f518d631a940482b305140ac42f1863a0bc2061d3e9018522be1e1934491330da49e94897867a5142161c001058522562dc83090fd9224e80080bd28122246976824c911715f452f488987824e32368c6d10b89097e12f8eab04b63cd2442c7bf2b25218e12f90b090c30f2c1be48119022353a429d29718c91c3e2c38e048e0b077c0fb8f308bb71c3c38285da90930f14a67483f89ae03d22a8c33b0aa120be2da9256902321e47eb891b0f791ff618e87f3870a4f2c3e545f7870a0cac2fb88b88fe340c4b1147e58afa51623e8d4c707a5105608d84148f7b3194a8293768b3316643e841d38a92074a3adc5b30b9d1cf62be85c48d4f13143744259923621cc12c87e284bf097c12e8e94845308a4487465589864f82325cef103d63c2a311d5b72a5d187e7ed882907124d5ca9a461b898e4fea30ac58b0b9d17fe26085ce8be716e4ac645d78b6a4e222eac5d50fde156c2b3903b06c61a122eac35f06d640ec2af868489f71ddc27d42758eea09d22dfc3c3045a05141cf837d053e4014259c0b1016e0062253c4b3094d160e35987f08aeb18a48f34561896a12e44f645518386424229fc4b9128513d62e084b915c62b22275c57d2161128681b8822892f0c04706444da82209c2060c013001a030220ac53f2961101611a92b886eb0aec1a8436f8b3e074a1b3c4e3025214ca186c017002a57aa184c7750ede17a2174c0a11fe90ade2d185790ffa4c3a158c5b503610abe1c185d510b90a364148fdb1fc909d62dc87e884db20a47ed94a11fda1f2a0dfd625218903d62c180f509e9013601081e3009a31bc0df425399361e9c9fb40a78122029c96c42218ece496210ac069082107e6024801d00e9074e2bc85c480175284005912083770dd43df836700020b543a241098f06493c3be40d5842a5262063c4130bc611b2057c5b90eca1fa2046c08d1d4a12647c1408d892e126c74e407f8afa168c3f2407b806e0fda032d2610626074a027c31d2a5900e62b487c10ade207c13a401f8c560844a39401b8002344400d80391b02013c6db801f1192336c0328d690bfe36a420e9159110a438403f8d3300b62ca48bc850d018e01ec6e5407f803600e46c0804f1b6e007c6d488c919b6000468880651ad217fc20e9159110a438403f8c5709de15bc2b08503214e02348c38cf710c22fd203fc31b000234440f191951a66372c03b883e80cb00e46c0804f1b6e007c0ee801b0c0648146e5861f1192336c0008d110f8a1f0c6d4851100ca01fc44a85e9104a18ac69981e300b6315c01b831719ee0bbc8d240659b52007c01c8d810002344406a81df1a65007e0278db70072360400d85690ade007c03287a7018e14bc6d481090856107462b8d69043200dc18b4065803e013c6db80391b02006c2b487c10ade01940578da90856108c62b8d95043248b464f867916c657fc262852f0a8a303a057c0011a220de41b387c10aa208641258dbf047e2c6a032c04f1b6e00e400d85690ade0194174807b061214c2032c0390ad215bc2978dcb00ca007c0278db70072360400d80af1b52042667b8dcb06de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x502407c8be4857b502407c85c1030e4e742dd816b151a05c49b980bd073e05145a08001032e068c15e82c917be2fc4af1884922120174248845127e614d48068627284e117c6fb8987095a262c4bc888b07a1124696b943d0a611146270853085a7222c4bf852714c1075612482d3032e0b240ea853128c215b4038848f08a212420eac08b00e247e40ea862b0f592f969ce9409017a2f925f8d409073e05140d182bd286e2c0429a4befa7b62a325f5c0ff17cb0e7c0a2806917c92fa61cf923523612f9e1cf8145058609225f2d10917c72f7c1244be18f560b343d94bdf8002521a380cf7d058a1c047ac4b9d876e2e725eec6fb080e2f7439885e9046251a25eec1a1073e0b741b8946897b704bc9d89109013d15ce37d8aaf025e2ebc098839f028a03fca109109013e15cc23582bb06fa374c5ed8b01063e1ed25edd1b70f622f2c8374baf81622eba568c4db15a25842548caa3063a2a425ebc34d0f691e4e2ae84e30f252f4e847803308b92f2e32b86630bd12a361e48a8c9793138429946f389b64edc08085bb073e05148ae83670a5e04bc0b6816b276244245de80b1013e1bcc9bc4bc7854a50da5e2c0c70aed2f061168171281202f41cf8145178207461169409073e074206cc4e301b12f0ea0480bd073e05145e0c0e90f3a0df25d4cb932b1e2ea25dfc745177b1ebc3d5957706992eee9da93cc9773136c38f8b01176f0fc4b2d4bb5825e05ac9d88bb3a21246825d8c5bb06ce14cc06cd08f287902762cb84db073e051403480d9013a15dc0009118975f02dc9d84bad873e40125d5d05f25fa406a5d4d20702192e9e3a48526974b005c271931e809f0dfc0274ba395de152456c4ba180c649ba584c5790af62c224b3c327268525964b2896713ce25c25cfc4510a0127e64fc84bd140d26f65008a05140626f44f389cc9013283440489d29737270440489b692f744241be47f989621fe4433494f934209f44bd491192223bda4a5c95b129e252c4a9895f0e9e4c940da892097330d14a684b9787aa0d149794b93802a00340864b91a64a2a6a5c7d3170dc92e2e26083e908b12e2613d8a6e81db03b413545d58d6617549c4855b2aae1faa394c729203d1fae80f87ea970f1ca40649301163b1d749e844df89be2c725c2ce932a12049a0e4c1470676065c14c924f11520724a40822f01f200625c1d01505492d8e5b18b989703236c80f4921a8fa24825bfc38702a52df6060910a96f34054ad64b6b898a4d625b4c57d0b8e40c49b54b6590523f4a5b1cb970e9e2de25b0c5ad288d1f0e3e190988ba705141cf80bd28120df42e9825096bf065c7e84b5d845e049a5add09b16b3131c2324135a42a04d25abd61523550cfe19f955506c244925aacdbd16a71b546da4b51898e1532226c3c9028e0e641169329253a4fe438c80bb262e50ac2264b4f87324eac0cb810522292d362c684c108c92d2e05e93589693115c31993e493db0fa44f64b47845a0e7c1e4814726524fe4a34931704e2113407c942b053615bcae84b45a73a0e6c14c833d26b653f4186942116875044a844b41817a093259fc29326852cf6b04958a82134fe40844b3b877e125259cc48b22c11a7e1c4869e917f22fc3e54b37a01e230a59ac91b28a52cce2ce937c894f16bc35080cd218a418c2534b2f8b4612c423190c5019a1aa499e4139845a55fc8cb86990196129a076c0ed02710c561aa831490e715f44394b2da66240c40e9413980d604e2595c4b10d5257c2594c4b90d3a57c2592c4b9066d0cc61da84b9019a0cc239ec879118224341e9873d0f361f92439d36b20621b02176c3b90f7605047eb891b05da21ca591c29906765102590c385264e20b417c4b1f8e323fa258ec0fb29fd2c6e1a294ee8b0f161c1dc870f243a57f258cc833123e49e4a8b87490226206220bc633082d2c5641388c1121a4484a3285c69627181c1fa4b0f8cbe1ba220bc417215a01a47494b018ed22d6257fc233024d2bde35585d495eb136c2de85328b071de42c14af38f1a1f2a571c66f069902e62dd93b102ed02ce05980b900312b46204864a957f165c7ee4abdac62061a13ac6af04e915ae2d0856a955f138c09480f921152ab635780ae8fe315f43f888b885eb06d417a4aa5a6ee126c6324a8f85de450a543d4910ce1296601e8880949f145493c4411881e10442ee800d07f126b61fb83f5001a4a8a4cbc03700c602124c6c70d01e9261614c946689170fa424588bf8dfa4e7a2e4c5c90bd11c5e1c28d4e8bff16342ff464b8b764d1a227c39122010136177804c83a3055cacf810c8353113c3254097848a0b0a033c3c505320e6c0a28597020648cc0bc8a59130a1c5c543898d13de50dc05b80b1003206a403381d102ee15a404b41a9878a0a644c69437061e0c640d4897f117e025e9de80970e761c9c2f441a9931a25fc14c8627117e1c140d4876a8e2f29641cd8299020648cc2cb83c5028a46144cb88bf277a025c16a873b0e4e0b2c2f481cd0e2e00c44d6831902d609bc312881c935b189c40e47178736165c081923314b20a640a283c5230a265c45f93bd012e1c9c39d85e9039a1c5c4f783192822546a4cbc98502f229645274985951226142be817914b20e6c91981030b2e0f1414c8145132e2634a1b9409125a09f445f89a9277a168436080971186) (ReplayFast.packedGroup 6 0x1d2407d95a30a5e04bc0b6910908260df42f282a486af251c1ed80b7073e0d9c02a95df07b60d5c07c8385075a168cafb86d1097615ca379c4b3049d15ce4e682b7136d12ee18e893286af17040c383db0b460154aef89d901f2275c25d85c711863f6c1ab84db016e165c4f089b907121f2c37e8505073e4edc0ab90050f250f6e4a4908901f2015405b94d917d2170440486f30996577cafb8573140627ec4f883db09763d822b9d211119620144618fdb075a0e14a2c83d30dfa45cc2b946f3816e03e402a94d917d217044ed89d713b20f6c25d86f290130cf44c246f389963d9207cc9490b82061c05b80f929b2136c02a93b70a5a1d24379479393b22e744d284b1134d14b62d195df0a5a5814492887705d6171a296c5a313b2271c1d991a70d8103e62e0894901f2061a175c4b1127505c6175893481f302dc1cf80f902e20d9e3b694c1276e04c41b391bd00d212cc3c98bad2a9d05c607c8937075a251c05b8171070a14b443d8fdb0fca1bf43d58ae30f5d14b61e9831b0f6619bc248c92d065224ca0b8c0f9126e0eb42d18947070a02dc1cf87490fc2247c4938fdb100a1f941e986fd0636512c3da892d2a8a124207cc947126e02dc02a95df01f214b40b840f9928e24dc05b80552bbe03e4296c3ad0b461d2429687e08ae724d4191892c8a5b168c49288770b8e249c402891f1fb60eb41c2959d0fca0f4c36b86fd06361ed4334894289230ca44a7435793b6278498789b882e305c40b68171175e0d9c2dd839f0ae6057c2ae855f0a5e2f745ed417186ce16ec1cf81770a6a4e6c1ab836b081212cc0af809f284103e655785bb073e05140b8816b0a6a0d5c29980690ade12cc0af80ff22122f9c1be82c10f5d02de2e0818701f202dc02a95df0b8253042488bf30a5a27145088a0f13aa1c2c3fe452d928a24cc4a389e7126912462cb8aaf282e48cc5d78ad1096503e605b805501f1114687d8fb286af157495240f98b82577c07c94c1030d0c664f18a11141e454c50240f9819e25242d185c5119620144a293a7138e26ec4e940e7941a1c444e040b7816e17040738187013b16ec034816b0202165c04e915d01a22a348298aaf275a449c55f40e7819e039c3a0894906323eca073c0552bbe032c067835702d602dc2dd8069155e12cc0738bef2a9d039e05b806900aa577c06580cf06ae2abc259816b02e216ec1cf941101ce1d242998beb292d02de2e08055073e061c0b5864b016e03e21abd6190b8a23044618fd71fb60d5c9cc8c6513c50d5e4b6896912e2454c4b943218462093a0b1cbaf030d03e62e08f49019e1d044a480d91f66061c09890fb0a6a2e9c4ef40b78642170405b818702d6192a05bc0b70196170402a8f49019e058c0c38535155e504407c40cf819e24f2190d2331e9217040c385bb02d62abc29885350aba1d240af80ff2822039cade8ba3019e26ac59589f482c7044c5d7816312d225c44b9848512e90c6687d81db941a270415b8a0083ab0c844f440f98e92039a074c2990631039e4a48527285a269202ad5850b8201540c340ab9766006202ac0e9281202f41cf85bb00aa040407d8bb524fe05da02ac0ab00aa03a4a6080f901ce50245c984130bca17743b48bbe81cf02f407494c100aa02ac07c940917260e7c20381d501ce2ed42968033007e2ef41ab908103b50d5e1ab87b3120219bc49643578f52098610f834c83ab101ca0494c10b7602f42cd839f028a05dc1b58bb104a214843af8bbb0bd22f2c304819b17ad03e64de80cf01b30d3c3a08fb31e9e43ec4f489d0819f15244a240ab80aa03a4a6085bb281202f49b9939d01f22ed45468177208a0dac1d291a128421024afb82bd12923a9c704934f1e5a263c13089a280ab502405e8809281202ac0748055019e02f415e95f7129203640738bb5007e2d0206cc5bb02ee0e94704874901b214e2067d409017a2024a0494c10b76566c93480bd073e051406780e7176a05b424840cf8b7602f41cf8bf50a620fb4a1e40ab80aa03a4a6085bb281202f42cd839f273a03e45da8a8d02ee0dac8d081d52841015607494c102c202f4237814d047211441a78bf306ae27cc7408f4f1d4e3e1404880ab13ca2a4402a88131036033c25a962686af502405e83571013040407d8bb50c950d5e07494c108a22fcca0480f3017a0e7c15e8949137a168c5d480e7176a423c0198459095a130caf8880917360d5c8af4ba98b7614c45fa853509c2138ca468bd288a303a4a0480bd0b7603e49ce8bb502ee0dac9e142bd8afa15e450140e9ab0a17040c382bd01d216ec2e0940908a202f45d4876922ba03642994ba982e250245dc8ba9178208b401f8bc302192ee62dd859b028a136c3798bbb17712f06a0480bd073e2fc2074c0e90b820af40c380690b8211445fb8bc1082618ccad14bf78b7601a4a04839f1782040407d94ed2b462a3437795b522312f065e0940897eb16ec32587930a612fce4f189e113be271c4f389b897e342045d44bc197822ea25f2c46920a503a62e080e9030d0b26aa181d1aa4e1172074c5c12812114415e839f028a05c416481d1000203a41be822d2b1d1246a1b8bcb17a50b262e082c908a305ac0c342c9857a17040c380bd03a2563c1cf908083a35024164810103a2553a164c64b02190af62e0818702e20b24ac282bc8593)) (q (ReplayFast.packedGroup 6 0x51c22680d306fa0a7cab94bc3840607a4798412b877a08b4095835117831c649ec4bbf840607d47894bbd840e4c6a5dcc22d0e3206aa5dbc14711aa0ef4116871b06a10dd646a83bd072641441f1863125e21c64a65822d16e6060c17d837528112ed67f58823270652f24e8c345072608b40cc9017077a41441f189d10c62081cabd8ba30bd10a9611694ad049109ce46a8345072655541de95a904e60a924ebc345045a0e4cad4954d049d092611689d70491225635588948edf18b41c99573174e068c3b786ab0bd11836243860c97670e4c2dd83bf298205dc5719573025e02ac05d93da91b3164c23f8481049a2364966850897372e6c52e4bb1a9da54041668106975f1b547cf4bad8fda0f6c3f74ba987260efc57185bb028e55543f690612b520f6ca1b956f112a539433084a08ef7377c0f48e948ee70e4caa786e12a86445217fc7730ef60bfa3bfc77f0a692e0e0bc81470726431c5ce95730d5644540d1889491a33c9c7bf8edf1f363e940f588d0834b093c12681a517051c6e38c83930e352e761c980dd0f820f041eb8b9d06a208c49ec4895878222525cfc3c10d56060c5cf8894974f4034316916a974708c41254b9fa0c2128247ac03111e92e7606e8c9304e5165681d87d30b2a4e9243ec1cb053e00141be412b87260f8c80281cb02550a961de822d07260d441529015104633f443e45d3845a0e4c2e949d187c64dc405542ff85fe27425cdca1514be471452a4b938ab645c25c1c37101e244225a0c50b24ee0b6a586d2e71abd19ee2f0867a940750f4b2d49cda982518c05c477f89c21dfa281c4db0a0627340424503806e00cc281432186421af24e6c05f00c64d1a46fd1f30a6104aea6081830966055c09588de8f27088c3c9821a91eb084c88a44a18336087a08fc021023d06be1c9822d2ae2082c1de81470ade16ecaad8011094206bc86185d3a052174c12544a18b760ef41f188f502ed06be42384a10a6100461c9822d04160ef40a3856f0b76222450188470a661da49fe9013139a092c00881ae8f330e4c3cc46978d2e132a4afc5df035d08be26d8669072655c444481470b760efc571895f045d2b8e00b80112b1e02e2117c7190dc21b0c11785df139927561c981470b760efc4ea8ad1940a14ca55fc6e909961b8436185df0462093c12580bb035d27664ec864e9523566c2f449d98f6627643da4a0f8ed20c7c33a471fa9da4f3438f4a05a57e14ba501d4c108d5092693b8248940353040c145718ae215ba250d2fd094127fe2f085e50ce927ee0b5818293eb27d47cb86cf1f3927d636586d51f3127c60a4906c93d3065ca098ff48a03060c0b595a2813f04042cb84db0812101c22185010a061c7c07d809e93cf136c33492470106018c29a87a5173e1ba24f2c3b710c5278671881e91e59276e1a59023289619bc88d89d98c122c02235c3bd072641441f189d9202a404c8c290fe813f08c400c846b013d27661de822d26d2414400a8b8293af52b48d746f99e4e07a4715456f8ade1be41be409f803212cc04f49d589c21be44e8d4370bd1273658095a9286d271e22084351c1d271623180cd208127060668572897b12f41e849bd88ae00dc22f49b98b724e2234bd3cd0d2e1b824dbc3991fe102de1c280b6935709f44da48558732065c19d944d29662152430c86101552616398865d0f6925ce1d383a913450fbe0d1865f07dd25c649885a9125525b606e93cc90ab0e6442a49698e762eda2f3c4db0a5e01b48ae45078c660e643bf955d0bce0a7416e85070d86068495884430dcd257e20381948aaf155c0e949558c5214d2331c1a30e62198c9aa494f8b42118c25884a487bb47142a483dc91d753b40f79500916712d44aa45838b72160a430c3f30176123240dc3a10aba40ea3c9c6050ce11bce2f688ea8ba700ec88740e7a1f6039a0b6c16d14090d5e7cd86c71f3d039e0738a0082db257c4e295791421058e50289ff07a226aa07cc14929c1015602a95ca815702ac05a801881b3337449e409d8f8208b443040558b82061c02a80d90b82174c788809c81b317040c3805501f21bcc06c816326020d5c5a390611d26033c362839f0472032479686ab061217ac0d191191e1e4f9c0348e311f0a43e45868f950dba3ea20b1c6f300aa3c443a0894521f64c043bc81d502d903e62e0818700aa03e40b145f3ab7224da1edc76f0f8217cc15294370611058e2e084cf07b6033c3c940d98b821bcc0678187073e04a45d7812f01b2093c126803f221103660988baf02523c440b1855f108e2f6c40d813101b1206e0d0944d2671204e2b0966e8f270bac7ca46f38b820f6c0c345f38bba17842ef82a521a5174e2f987650b72136c297806d0b2e04041cf816301f644243794163873e058c0af45738b4a4152117c22f178e45221edc6bb00a908be2f285e7229107561ed81d4813b0404117816b013a192a117c3cd073e3a4c05c8baf045e093a0eac1d5152514b664987ee87b7075454f832b150903e6980876f218e0f343e080f9045a174a1b3c5a116590d5e1e685b9073e515c3bc94c1039204c483d80e882db0d3c7ab40f9879a1f040649301218e1dbc64982310ba5015678889490b8201540c340b7875a2304a1888ca80ab0f6c07c801b016e01541cf81450b760d5c26d859702024edc2bb852d1166) (q (ReplayFast.packedGroup 6 0xaea0cac05501560e4c1df83d702da0d1c046814f02ea25242d185bb02ee044c2e089a9063617c40bc894b025e184457184eb2c5e051c38d8bb322120bac0d085c713ca230cadb89b282eb16ec45583ef1129053e02a83bf15c602ac0b685c10b7602340bc8147032a053c00d954f072617c447983d7068e26a426d871b221201a429a8ba70dca132c46c9084829f0654aa7805501560e4c1df83d702da0d1c4f985c113522b8c2f882a70b7602340bc814709b6139c11c87c111561fb444a8b830ede0fc439d846f0b264214126850911b20284079962f02ea22cc0a78829118616842e241759e1205d47b2419580aa02ac1c983bf07ae05b41a389f315c617c42e089a909d616ec04681792c5e05dc09781a5032a12b443089ca834b0e4c1df83d7068e16ec45588951766516c26586e8832b25241d989e52c0e26c43a789a282db01541c983bf07ae16ec0468179028e136c2e08ae3032a05b40988a010a66192caa782ff0812041c5d8910f034905b602a8195011a02ac11785bb02f258bc1c983bf07ae184426d85c102da0d440bb84752ac225d44a483b305d6168c2e3886311863f6c228419580aa02340bc962f015618442e0819513e6151c86389490b46171446088c312363f6c43384508a8f170402a80ab011a06544f981792c5e0e4c1df83d70c220d4423a89490b460ecc2e2934f11863f6c3548450832b0e4c1df83d70b76136c444834b032a2afc2a387a70bcd065626d85e50bba19440ca86e90c5e1a5a2a3cabf08261e9c2974451936226cc9c089a082db2b8c0b5954f103d058e2a6880b095a1d24b03408d82c601542e0816d0be2114404681831666214a046c055015605e4b1783bf0b8205b44d485f109d611440678163125a25242a383b3269e1a64370869913c2482422a91c1011a3e521d9c3b30f31151e04589e088a3015424a83bf08a105b60b6845182c6076e4b8894882db17040b1805501560e4c2dd83bf02f20f5c08580d908a2033c0b695850c8a206c2ca92db03b6151caaa81311402453429892fd0dc1151e2e0805501560e4c0bc810b08a2033c06c816302da56142ca864525b6076cb1789cb099625ba0edc393077e0f5c0bc81db06a22804361877283b71b0c336416d82da1d044ed81da88a301540558393077e0f5c0bc957108a219a432e87a70ca22752228c055072655c41eb834b01b2114476444eba6f6224a228c92d28c207ac75a41a3806a00cc454947a82c70154055888908a2033c2dc88ab112a0e4ca548889218e0d440d18163125a12f679681df1e1d114602a8889019e02ac2e089a908ea060c599845088eb16e445588950336093433089a9218e0e4ca548179173e23d4ab08ba887a325e44c585a912c1058e2dc90c711dd02ae055816300aa0e4c1e883bb07ae31648fd83050a69101e7bf8e2b085a3e6a1ead57128c10f46055946082c717045b980ab00aa0e4c0b183d52b0a133c27a84bd07a2101c39c854708ea13acab94547a412553cad887d489d7530423a44bd878213aa203c0cf09ea170438a43d580aa0e4c1ea83d707820efc06e80db13f90f5620381630b822dcc055805507aa13ac06e83d112a212f490489fc897b136c25e94ff29da0b349768673103913ae2dc90c7173a1fba203c5c116e6058c055892d057a033c055805508a217c45ce93751f5e151c34e877482c702ac02a83930b8222240b190bb2b0a195c26784f5077e05e41eb84951332097e06c8ec082c7015444480dd072655c405581632412097c4d789a3136a26cc1d984b90d3a13aa0b1c0551112037405583d112a2101c25e93cd0e3e058c37d86630bd112f62e084cf09ea1be20b1c2bd1292168c4b684ad02c6171c81884bc92db14fc37c49518b82022c2b084d10df112f64a3930f126507460e8881c87a30f44ac2898712f2260c4c5857b0979224ea6094a71399195e2e08183112613d47a489508c7326fc45c8a08880f101c32b863887a3261c4bc898b111612e41e84799876e268a2a3c9b504fe282a055c05507261704aaa80ab2a9e563c06d83bf02f226a44798799020e151c40fc1470c96568c034881f2b5225ea2a3c5c10a8d1dd64e78a0b274e281a1edc10b01b227da055c5c10156060c2e0805501560f6c06e8393135225b4aaa85bb077e05dc3ba84db13fa25d682295e88eeb1704085854781b227dcac284cf09ea3b021edc9a9072655542dc83c10fda1fbc0c18b7315c60f6a055c5c100aa26a44b68975072655540bc877501ba11d4ac2940910a603eca76810107d202ac204808108ba151c498853500d6097a23ac0dd09ea11d2429c2bd10a51dd60a283930f8216e41e087ed0fde1dd45d684e317b527f612f893093ef1d044a289dba1f63b32429c0cf2c3225244a285c5274e24ac4608853134525b64ba805507265554444834b13b60f5c1df896d12c613d44a8497592ea27cc2e0881293530e4c9484451928a1d04228497580aa0e4c1a583d7077e17042b084d112d74c44750447592a215ec4fb89a908ea25aa4b7c10b17a5258e7a490bb2bbd25464a88bdd13fa0f4459789f692a325bc4b183d112e923e64a8895d11f2255a4e1d62113852f9e5d186bc97bb26bc4b18fcf136927f65058975094e27f231cc7690c712f6e0ac8320809b18840264bd381b23afa5e3c719205202d41de822d0726) (ReplayFast.packedGroup 6 0x6941be826b01a60a7a189cbed0e9a2f3a188c7b306260c44335865128490dee44b837b08e90e961c283ad0b4612144dd873d10f6246c7ed8af32c09023634e943e80ab24ec1758055011a1674098c2871285015602a89b90262167404685a1074a2da446188cb10522014963892912920e041028947126a0c9418e894528aa24ca098c52f0af601542c181310b3a02342d083a5119620144a48381171a08143a4828306364e2c496459d926e14bc00881790b420e944618829125e4b1c494459589aa21d22b7c36128cd14be297892a8ad32da452f455194e64b1c515454794e24b1c514452f8b8214bc00885a5125e0bac5b489468a731ac4a79452f9e22060a285d0a12ae1141e44481868a03246c7eb95170f7a044ca2144eb8786440226cc50b2a210f4635883d0839f073c13743a3828a0e8c1e18299230a16740e687d889130cf49534475867a052a0c6c18d1d650f6e1c7857b162903e607c801880ab015449d4199871a2cb20a7c6a9096a42c202ac2eb00a9028e0bc8928811b00444974055829e0154008819880ab053c0518055111200441ed8a11011a267a051c055014605e42d083a511823f5c862892a814700440a7850d0146266c506829112b5028e4a380a3125111ae522936b14611146521854b1471113e346869114e9111e57e92c716f50fbe46f852e87a3194c373414f89623c4400883d10af625242d185c7118620a40a783db8af604aa1eac5a107490f4625880550c22222406780550b720f043f6874911120e5c2aa88c50ffe58e4a5486fd06361e7c4a241c9873207221d9c57b16550e962bd86c0814f007405343a1941e19e2167c2cf17bd0dbe29d836e86eb16845924365879e231a16ac37105a90d661dd844e85ff18b43f342fd87424012151c011127d0a362238996851701748d7427387861542016c5fb005908be1c18622840f0e3c14641db87061f420e8c53b06b1052e1cc814a811f077c04741af8afa06ba0d5caf7035506be1c286d083570e7439287d280ab24ec258805483434dac5334195945e4b1c53b415997a24dac5ba40f7876a270202ac0f714f203dc49b805502b103de02a80f7032a0666531808d1501065602a8175926e05b613c892e82c70e645b2415984f2264a0a7ca63258e286207bcf112b95038e1ce873681471ee409f84630b4215ec1ee86c11182230c43a88291fb64484a5088b91fc2028c07180f70dfe208426c412b876e269a05dc5a3091102362d08b6880731bec39885e88023015401c8393077a0f5c11685c116e604acac28011218e5554ab885f117721f0c9e083751046060c4fd85bb178e0f6c80984db05fe053a008c12b2b0a015401c85c116e60ef41168393002226e49df9029030602ec05a87190e36092c05c81af034206544a440118256015401c8393045a1704008808d13524f045db8182811b170401c812b045a02349e18182811b170402a803907260ef41eb812b00220d444e88847202e08b40cc8b730ade56142dd808d282255ec5da814f8e7e14e4a768baa80230e4c116955b278200440c1412b80aa00e42e08b7307260ef41eb814f13720564ad395550256058c0ba4159807201542e08b73077a08b438d81590072053c4dc805507260ef41eb85c10356032c0e88183166605b20e8c05500720e4c1de83d702b2058c0d5c35107262ef41f14159807201542e08b730726082caad815902c6427406b83bd045a0e4c38c824b25c60df20b1c1790ba5056601c814f00aa082c1c9955b0b822dcc1de83d7045a41441f193690d6200340e8856906fa058c125414f80aa00e42e08b7307260ef41eb822d04aa0f3c11c814f2aaa0a9426784f51b2a0df40d5830305fa3c9c37c8fa51dbe0a2c48e414f80aa00e42e08b7307260ef41eb822d099e13d40a789a905860a947848e2b03ea24b20a7c0550072056442380cb0b822dcc0a78393077a0f5c116835103b64274139809d110a05b20edc055072600e411683bd0ade13d42e084cf07ae16ec0bc8d9506fa275c299415980aa00e42e08b73077a08b438d83e320a218c40a78393077a0f5c116856f06a2081c8408ba30d721f042dc87ed013a05644eb414f87260ef41eb8889068e556c2358011213a053a0e8c3bd068e556c2b792f1206e14c20d2c22d10f9068626d81470b7650441be82a313e256d4ac44195ac5e033c4a280d9274e43ec4e9942912a505d61de8949125651bc0e5910b205105b6aef8947129225941dc82eb0ae5058ead79368829f0ef4116839320521c645bc8cfc815704c43bc8af4813f31ac1b2408d819e0e4c15e89450b4217144618fdb0c7212e40bc82bd0b8a230c41480d911f2403c4e1403980aa02342e08039013e076c26d87c10b7222ac0c181592465027e01c80550156023426d85c1013e076c1c987c10b7222aca5490c7112a060c1a8819b02b2093204fc0390b82060c02a8393011a058c1ea80ab029e00e444481010b2e19a406d83d1013e279c4ec895f0c9d027e334854d013e07420b1c0550156053c861896311120e4caac834b074a058c4a4414f807217040c18055111200e405583930b82053c1ea808b01b60f44988877a829f0e4caac836b2786132ca5c4039811a015405583930b82051c1df817907ae05b42f8834715c6053c0ba819511e6553c280864b176200e428384092212)))) (q (q (ReplayFast.packedGroup 6 0x2740aa80c1126e24ec9b081970ac60eb4003826d128e0ba4495817b126a24b44948323024a1c3c11780a108f2229c94e834d1e750ba69b08947045a0b841e1837b092216b423183850b0a0eb43c483d3288e21e443d86990d461a9448d889f1fb6186c13893652b3a516406586ed0d261b9425684a51272233c20088fc84db158c1168729012616b449a826d063a2d7c499426d870a511c34c943a812706944954007832e158c13687290b0a0e140498935291650cc49f94590b661bf423182e910f21c5c18d8323000e532452842e98b6205043dd859525a9024e1c28585047224d4a1994592b3a1bf43449173012624ca136c56302c20f0ca3781cb03021c642df412382464ee20cbc09f0e52158c1d6826d032e2514495892d02f60cbc494870f05d2028494e8932832f027c3948563032e09b62d882f904da24d4590894484db08b41e1906710f209b438b42f9928a0e14322426d963e0d92060c0c1127507be32e86e88183030449b40f58e2203d20b4c38f04d903064a0809d02aa24c4346893102d203040f783ad26c2251c4958585297212b4263893908c616b435488671142247c491892701963f6c4008805094612ec2008697126905a617c80c183de05a43358949125619cc1108fb120c2066c2ed824d043e03048d54169926207bc0b089490b6a0884988893502d22d6c49c416988c612bc0b444bb870a1f2ca9686fd22e612ea0f7c1ef0bef1a3449842f98b5224c20f7c5f726c21cdc3948197870a0eb44a2892b02f624a417489330732065cadb891f10f64d2c17c885d127e24d418d94c10532455c0f747379262251c2c28385255e251445c91530f9624cc49e86fd27da2d3a2fbc9310bee1a32361c323153d1a3613e892c8bef24c42fb9361128e0ea434686731252251449a82e9064a08bc0cb89328d1b0ea433986c28bef05840c087290b0a1a344a289350bee0c9449987f30dfa292a394d361128d1a3649881610d1a0602361c929128a0ba442a89328d1b4d8434686c30b0a0e1486288331fb625148a988b90f9624f49f789328d8712b457885b5078e118c2d787ef0d3206fa346c16101b64c442ed8ea1095e24e2178ca5f06462a820f7c1971fea27a40f788a882ab250404e82f11276055449b45db898e557a0aac92f02aa176c1c085d7050625244a3892d075a161434a866b2b3a1a3448c85ad100a1f841e9874906361eca0aac92f0bb63c442538283125a52e40aa943a81af035c93a45db925e176c2eb8949128a1b0c392c9290522251a361c381050624b432286728d1b247c7ed936b128d176e49785db0ac61a344a284a7075a06041418929125a1c3c18d8325065624d449981c310911a360bd892b0ac60e044a285d30c8b191443c94f105f224cc59189348c8b3f5c48d92790f7a1d3c0e189348bb724bc49f85631e220eb44a2868d1251174e141892c8ac7175c4a444778d86103a17ed0ab0dd10bee1418a1482d327140b48765127d0bc649b816d12610bb611683bd07261efc599937d05fa1914a5585630ba61c6caa6947705f62e5a115c4770f9d024e1c28255063a013c408887903663f5c17682f118ca024c3ab822b0bb51c7e1c08f1a8d1b4b1ca5d934a813b250404e92e90d1a1c564a189370dff0a1c49746f787f2003c00680c68ddf3d8c7c884371c4d1b0e10a86c08c9f193c49646a18d421a745414497abf60dcc24b46c18c5e417c13746bd95de0cbc530432d913a0d94898832d15611a5ea60893e8d1b4d8404e40ab92620a0449b409d928224ec055809d0d1a251a348ca77052228ba346c68d14e20a440bf8a288d1b1a340bf80c51d0a129e49480a5125d027649d89430cda02742538930813b0274336c17d125502764a3809d2a7e05fc494409d82c225240bf88d5013e08b41de83930f820ac404e83030dee093c060954d16fa1d0a055c947128224dc055866c8b4f038400542e98e160cac0ed40ab815624ea0a5c145073e0272055c9430502052c17485a7015624c22d3c38526da245c401892b125e4b1c09cc17b125102ae0a5838526da245c401890d113e16143e0892b028e05ec1448fe9125224b40a880d9027202ac2d3893e85d30a044958131125e24c41c2936d12322014346822d02f60e141448935125224b4a9684bb05d250e20a5c38526da246440282810f820a1c38b892f063624c434889350442052c4a2832b12651a4648c8805121a3f5c9dc82f9127e4e3c4a2467382f624aa336c9491286251c49b893b070a4db4486891b2699198e56f8af129162a8211bd301046e1e0a2fed1b520c24d2215ac5fd0569195e27a87148b3b15f4ace44fb95ee1f642ee84fa81c7038c3bb44fb8d5e13ea1a1d3010b7a0e5c3df83bf028e51b48c78729170e08c4a1b96392b220c2a17ac86b05e908de06486ab236a4c041e681470f821bbc37b864506fa08dc9ef859c86230a641e38767067a412418842cf8732051c1e2833d05324d6ca8e82d7286e50d416793350685048e41c89250245192e1e680ed1d2518e61cc93bc8c4704242f3c09b046e16769f48e928b07324c35e8631108514be02a893e83eb07d478740f7896203da242cfdb10524f3a23ac399045a1e740f6434396ba499a14fc299067650540939124834b0d0c0e188e511d2465c57f954a816308b41e2839f028a401412587190162) (ReplayFast.packedGroup 6 0x59646088c31fae4c744148165278a28bc5788119022e002a2c3c2970b0d16be5229273142516b62be89468993132451e459582ce14340128595125615647eb88c1128e15f4b1189448b4f577c2c1962313f1165609b873924d6436477145878b0612b42cf850d2c4617145768b391455161629f85838b3e4cec2e3857d15d9158e1b7859f0a1a49ac2e2857d15ad15669dc893486d30d1c1c894df06d20f5a20ad18f0829151e549948b1569105655884150e722aa229bc57b075110562bc841507522a4c0718ab48a032b4c1438a6c89f72a5ca458ace89932a64a458ad8898f29bc1488ade895f2e2456d416782ce24fa1f7c95d07de255a20bc68f0e950fbe4a6819912b5059e20182f9126200940b38025126212bc02a9631076a170444485b9115622541f780cf057a105a0b3c167095f16a44a44417819a31720e9d501058253b20b3c0550b82060c5b985b90f82059c26d90852466040c241904e82cf0154b18888902ce15f41da80cd019e31720b3c011076a169406681671fae23040e98c0d04f62e520e9c1d315d90a5602a95c7052a1142201c025125504ae5188a45147a04ac52343ef8b261cec1f890430206060a184c39106110e7682283ee86670e3c2d28c5d2baa171481a8050852f15f42bf8a2c80731bec3b28aad015e1aac01c85e90cba1eaa0f7c6ab03de17a211dc4c329da0fa439393a10b9105461d583850b4a05042be87b90a760dbc0d795d51182230c141811b022e3f6c19987e50b3a21bc381823b052d0296052858680a301442d3815086130d14a5442f9804a4222088c39d02210a562c983e909b653b49d089690e4e1722012c025126104ae1c6812a804b00944994263882e49049ea422791860dba0dad40b29ed04ee0cf95e081474484050943c804b028c01283090546167c008817916760e441e681470b8203249808b99095e1a643168749082e04ecb228109067247ec113923b128a251c4948935125a1ee41c7813f23720ebc0da8b2d1182230c17c8f2310b220a414a84030016098a1eed4eb22c10d9e4618fdb17350c26184805516760e441e6814701924c0431681090d0617c42f343098b7a58c40bc8b3b0f82051c06493010612131c649853f0d02540c8428945128e24a41ee893c86134c04064963102f22cec1c886ab0be213241848945128e24f40a9836686134c0406486ab06120e442de83cd0f82051c1eb8593210a136c39d83f1280e0aec28444d589862c3a264c62d079a051c31144c78b061a0c1ac44bb8a8e2b2225cc0c51cf6171cb2c84a71186288453590c1159900960128936895f0f340a380c92602324c3168231021112ae5598aa914ce205455844a58a862ac21d4c5430751056646088c312363f6c9368159179904ae2d18b2c814704ac01280a2894705ac4f740a3814624da043c95912ba021c4a64491953e471454c43bfa4da2a4a095c0250afe0efc4a482eb02550efe1df9631126d0efe24883bf129112462bf8949076e1aa4433891f124a20a47ed8877128e0e3c3e5838f0b4215fc82590b1127a12b425a848b12710efe2d18055127e24dc49d8947077e0f6c48d9489092a251207ec9ef01fa03bc8eb4479896a585a192c4b9160907269638a6e82db1e245b1875116f504ee8c7813a804b24c449981c9004a05b4008893f0b3e58b419284058502250a192c13b0e720c9449d894512921fe449e43a98e9a38221d3c73924d63e52192c0bd2812513444841c9804a58b40b68011127e167c1d48945128e15f4008923b074a06bc4a4832f125a0c940e4893485431d841504025804a0f3c05543238e66040c29b4025804a251c8c78932859f1704a574025804a24c4499832311863f6c3f286fd059d0c8e404893f06de24f439982cf859e05b2012c943126a24cc1d38fb10d760094191893102da17f44964025927e167c32e83850afa54b443f8877004a171a1d3c931074e0c8c4a4816d0afa0a8c936891f124e3f6c40284bb12590e9e1d383850afa54b443c887f123621dc4a485a30fc6171c34c84ad0dc90dee1bd83d387a6271c37743d3885e10ec21e8e1286f75874712436580820fe2187ce2f1f4e07c4795406580ca0c3a11bc00d020d04ee071839d019204ec357823686b71b0420942f986ba21a44b342f5846a4072174c3cb2ac609d4088836105d24f4420285e885d31c7485942758bc61adc3f541aba712156c81d413b84ea06aa071caf709f6038c09d4277966a1402136c66503360892117c8312771065e3ac8a9e82a70e3c1c68a16813b4ff432886e0800f02744a08007032e05f40a9892b26c2175c0bf8949128e08aea9f892882a724ec0be936102a6569c115892b128e16142d881410f7624c4988893518ca118c26486a9106e20ec2ac87490eb2200426a893f095616cc9af422b8cda569c0be8931129224d486282b12c8a222414788350e920c6c86c82f51259054e0be817f12e2054c33641bf94361d645124153a6c2251c49481bf128a05844988949126a4c440a983b5217a0ac4b2290c5068a1a643a4831b106e20d4496885b10d606d49a1835b04c506fe2f8894502a70e3c2c28931129224cc85e870b08c616bc8628699106606fc4148fdb0456054a0cbc93b125e001c4a0817f25d21c920aac931125e09dc496412594e61d3453740c195da1d3456f40079282)) (q (ReplayFast.packedGroup 6 0xa9c0b385c100762c6c03880cb01a2034c04384f5099e0e9c2d3818902d623041cd829f1dbe227c08287811f4a146c7bf894f0aea49044fa8ac8810f0a9c0b3803b163601c4022850d0b82021c8fa8104810f0a9c0b3803b163601c406980d1008a14342e0808703120a7c9ce8781282227bc935811f1f6a411c2ba9241131e3ea47d786cf1539021e0b58071854e059c01d80450a1a051c0e68257014e165c08180710f8216f406493010d6a1adc9fb87830dea1c9cb044071839a029c91982a702ce00ec12b80450a1a0f242e08781010e27bc1b3816d00e202cc27a84cf01033e9476f851b1efd01c60e2808100e1021e05380450a1a0a9c0b3803b039a095c919839b010e3fdc0614087854e059c0a383c9039a0e6c022850d0076095c05c9185014e1e0426e8b1b26e614342e0836701c2204c26f83e9010e51fc22e40a7854e059c01d81cd04ae0e6c0ee80450a1a0f240a385c124d6072c6d4816f017208f48c280c92602098c35b93f703e6178c267859b014e1bd20f9c5c1083212d4b3740a788de36a4753814d0bc607cc2408e31014e3a0212bd35d053d08f61538167008a14340e6803b16360f247888367047a0114286926b0bc508f6286926b0f023ed425685551182230c48d8fdb12860c649a6831283e7166c6a5947f02be03bc7f941cd854e059c01d81719636572a0b6c50d0479047e286926b02d9047619d954a81c314342529253050e56ea043c65b0cce17a201dc08702f2047c0b582a702ce034c022850d0b820384919806713de0d4ca0884b3016600ec27a84cf1e1224dc7a381f30dfe296a070c39b020a05e493580e11dc504161e48147020a0322070c0d101a6508476280e11b520e6c0b0825502e20b849de826704ca3ebc79680570c3a04720b8c3530f023d3c0b88fb4823f021c0bc80450a1a0a9c0b383c90b82095c74981770396505c03383530f02047c27a84cf1f4a3b7c0b88f46823f0a9c0b3850d06ce15941cd85c126e6047ca7f84d083970f242868e9306ce05dc2ad839b028e49ac7718f850a363ed43c090ef05324ea41379185039a0c1c0e587d92842508a1b3d0470bce09ba12bc0450a1a17041538167010e05e412b926b04a6195a12bc39b0792051ca0b806706a602e416a94db230a09ac339827084a705e49ce9509248e049c718835321b63d3a11ed16102db3b8c7c2851b1f69047e2b3850d06a605b41b8826b04e24da40309013001a011c0d6941f22c23c3c7d68b31023e38c20b6c16d281e0fc45c9416d8ace2e4c84b84ff29b904beaef84f50b8e230c414816d0976054c097416dabbe13d42e388c310523f6c25d812f26da0dd4535412fabbe2bc45948ab2810f021cae54109828e1392043c0450a1a0a9c0b383c9028e0e441298173010e22ac082d30104ce1adc084408787220a9c0b383c907ae051c043822d1781021e12b8391054e059c1e4825302d60f5c2f880450b3e170409789ef28220a5c2c2853f128a230c2a1808701420d9c2868781020a3c3c7da8e81047a1d340b64105820a0b2c59e4257808a143439c926b0be21e04129816b0196167c29f8fb50aaa3b8c28d88c1113e12a44a4869d1285094e1c882a702ce0f241eb85f1008a143412b87c126023a4c192905d04a64fdca3c88d703da06b440e892c86d317041b3c4cf0971095e2f883670089021e7ed88292c5e095c043412f8a1a49ac340812e86cf167c286923b2c5e1714460891b12920d6e9368934864b0dc414c864a83b3129c49d41d3a73a0622097c36f23720c942aa412992fa49b44c540ed872257041ac88d681730dc40764045927e176c153816703a60e4402a81d929562c6c2f883690b2616ec1e48147299604a4097808b26d20de41199085017204141f990430e761c9c1659317008a09bc24090a70dcd07662ed81d300aa58c41538167072205e48da8b0729562c6c2f880cf06b605ac1b381d90c463e520ecc1d3054e059c2ed91b5072205e402a963129562c6c2f8835b02d60d9c06980cf0b760f440ec86e90bfa24b48e089e086cf033c02a84ad09860d9c04589e127fe51121adc5db03a60a9c0b38055072205e42f89631163652ac06783c9299604bc9b48233017218d41f7835b0bc50fbe153816700aa0fb40089631072252ac58d8635160e033c2d085c5118620a424680a107dd18d625684c301162c441b38e3113c2080c8538fa887df095c1f74623896a272212bd121296a26720e9c52f127e0a8c2ed862303a6095c153816706d305ac4f783692821074e2dd85db07220a9c0b383c9028e074c094801b210a11a41b480b883a7176c31181790546074a12bc17903a7033c29f86888253136c1e494cb025204bc2dd814703a653b41b48969230a1c9c2f4863504ad1a262aa868191863f6c4a38945127a054c998436786ce1552339d3f921fd186e06980d10792051c112861b0445191649782851285188eb1885da8c3709940ce95c08bfb1dfc29845e784d64054809862f24bd131e56384c71449178e7538f8509323e52131c06d04c5176e15381670b8224fc02a859585f206221b4c4db2a290be61e48aaf273a5044a8480b882cf0be40b380250b2a1a6c2e08369030515662f085dd0f0d0da61b483912ae213241b788c11fae246c2ac8a3524da291a2dfcac329162a522d8c53f0b8d165617c85f10b29) (q (ReplayFast.packedGroup 6 0x1bf439695df0b8e39e44618a6b14ea29c47ed844f0f9104be83491e6806b106403884f500aa0a9c0b383c90b8205bc01a93eb01060d9ca56805f00c2133c1b8823526ce09bc35c92490c4a234201ac07100760a9c0b383c9028e00340d18035006606fc45487310e5a1c842d0827128ea06ec9e8926306b20e6c097416f80e213d42e08129899e042671590db1e8d021e2138f8080e300ec03885ef054e059c1e48147010e19ac1a48109003603c49ce8129010a034c0b781c5043a067c03e87b482534e741a483c9028e4d8c1128223038e0714094807d8e420b4403e41b78a7624f2094c30d168657aa043c03b00e2021c861808a810f021c153816700e2113401d91b501e20be49ce893f021204a40db929b018a07ca0dbc33d02e20b2c0fa4129854e059c07882f900e200ec043833d0bde46d409441098076430c038408780e200ec861808b03a20a9c0b3803b00e21134078839b21864e7408485ef127e46d41e48129010e40dc0db823f966224e20dbc4c30352261432881b711324ff492f8721281d04a649f859f0b82222c443812883a30a9c0b3803b041617042ca41a9818a381a038c03b00e24c0415381670792503406493d1063e1cc40d483490f6906a603882a702ce03243e080f107364e740e8803b26020a9c0b383c9281a03249e8831f035224b20e8c3c9028e034406982672b8106a69808e9327d641740af40f180760a9c0b383c90b8212540c44071807617041538167079201c4078810985320f240a3839b168a461432a40f1867a0742038c2a702ce042417c893f273a00ec0388349068e17bc9df82e1053603c494d84bd003e07ca078c03b0bde01c41a3834902120a9c0b382f9127e4efc170829b273a0f240a380f1299a05c40af8265058503c6038810901e20a9c0b3950905f224fc9ce803b06920d1c2f782e1047e587c0d4829b8b3e222c094c1290b8906a60b88061035108fe01d8071054e059c08482f901e24e741a481f5835a15643d541739f7e3e1c28d8ee68253230448d812881e30a9c0b382f9127e00ec1a48347059a0b2ca0482e101e105c65df949c82bf2f0ca4d41098b8200ec0388347031103c67d48fad1e1e08fc36a81f7162d01c615381670b8207d458d8071045a4f8c7fa407183ea00ec15381670b8205c41cd82f9273a01c4078866f0cb219941fd87af0f0e0a749ca82d881e301c43da803a80e300ec2f782a702ce07d458d817105f224fc170859f0b360e6c1e481470e621c84078866f0cb21e8c00d85e92806119c14d82c10212057c05981c500e103c601d8731054e059c0fa8b1b02e20be449f82e1273a166c1cd83c9028e0a7c06880d302e605aca089421281603c4adf81bb230a0df42b6861b04ce09948d584190f66438c16942e18b82220c29d850085a73ea47d68f851f5e1bcc796429f80761c84153816705f21ecc3c3944f29e505c6153816702e207d615381670792051c0fa839b053e08b405e8be328110a7e14f81f4857f09bc135862524bd06d61cd80d101a650840da429f82f2098e08f893684af0dc41b181ce84a70dc41b1951c847b2acc57882f110d907d61538167079217040e8d4c30311073eaf7940e837f49dca38419d896a1c020cbc04105b905b655d8ab903a22b0a096ca6524da29da093c3bf1569047e37f852a820b250c4a4893d126a24e42bc84bf0ea5031629d85411571029e0ce947080fb0afca0140578a1a1e04022926b1f69011688b819715dd00ee01d80450a1a05840a382a702ce0954062839b020a049c170806724d636a4275823300fa034c0b5826704ca50847718faf1e5a3b1430e8057014d01f61cd81470a1a1704033926b1b5213ac119829f05322d1c1e4816d025a047c183817705d601f4137855b1f2a003407f924102be538c26586dd1a0904b636282550b8204b41828f2d04de0bac9208f951f0a132c36e84191f5a3ea42f6847a82db0e6c0a38da909d608cc14f829929fa3d3c26c90db1c61049e01d8105018a05e41538167236a01142cf81270e72577c175816d0b8d038629c839b01c209ac13886ad21fe1cec9a041278a1a49ac49a89490c9a2512082c0c502f20e6c01d82a702ce2d1c8da80450a1a0f240a38111273a041414c806724d636a42758233053e049c08f874901860c1c03e94cd13c20b4a03ec39b168e46d436283c904aa05dc13786b105fe471c2f08fb3035a3c3c25e82dd02ae01f474040c3853e0a641cd94fd0185047e28680e9208e047a082c0c500760444153816702f20e6c8da80450a1a0f240a38781037e13740e59161020906fe8da856302db230448d8937129212744a24105803611dc0b6816b0172094c29c94030e76198408240c5854e059c01d91b5008a14341e481470b8206242f881bf039e0bac0fa80c50a1a1e0449d8583094e230c7448829222e15420fac22d0e3507ce0fa8e30839f1ce4176926b018a24ec2538e80837f01141538167007646d42e081890be204442868781054e059c0df84dd0396458423b8f85039b100449c41bf8a1a1e0493585631f6a2304461891b1fb625244a3926d092206fa0e5c4c309aa2e3a0e0c551159505be35881ce827701840414105833e54e2070c3710276497a061d42129ed029e0e0913d22ed021e6fb929b120101c62b08fb503e6263c5bb8bd5066e2f6201dc0450a1a) (ReplayFast.packedGroup 6 0xec1538167013a082c0538055127e167c01487392bbe46d42e082eb031201f42e380ed02b1031602a893f0b3e577c1758196814f00ec01482a702ce082c39985c1014e074c07e9410814f00ec01482a702ce082c1e485c1014e05dc0c4856523a9029e01d82a702ce082c0148733014e0cf41a483c929d2572c08194192b99029e1538167007600a439980a705be0314053803b054e059c04e820b00520f240a385c103120e6ca6f80e106e24fe2053c2a702ce00a401d85c10416029c033c0670311029e2c9873307920624081939d05aa06d416d94e924fa029a078c57f0af62882061d5fb092e0dcc18082f6814f5434284409d814e030c02a84f5127e167c04e80c309ea029c01d8179126e03b41a4811e81db00a4919951900aa24fc2cf95df00761ccc15381670792537c3c294e72bd60c949d4875500f903162519410818700ec1538167005203c491c94d908ee15842e084d1127e07347bf40a78e7200a204ed5df06d1026e58180550b8a0dbc9fa8ac514460a44536407d813629da038c055098d00a6153816700523fe4038805500760a9c0b3807d127e167c01481a5236a0bac04e95df0b8e230448d812d06b6026e5678b6915e101f601482a702ce3fe403e807100aa16842e084f5007600a41a482a702ce0f2404d94ad0186029c0628b1b01da0344af5818881db0f2413591971d2608246a582da818b00ec014834900fa01c427a85a10136030c05382a702ce0f24a5685c1018a0344af5810503110316014803b054e059c1e4807d013652b41a4807109ea01542d080c3014e02143378271232e49243d640c3805201c401d82a702ce1bf4398872d0e42577c2e388c11236031406193d1019103161a49197038609cc47487a311c1026e03e80710b42170426784f5007600a41a482a702ce0dc41b18233018a504c16c8217013603b49f38b1b2842062204dc09b13ea250a076c2a702ce08d4038802900760d2427a85a1018a504c03e8209042e09bc35c862d0f6103161538167046a01c401d86fd0e621cb439086552bbe497c2e388c1123609d4061c07100aa24fc0b8812c80fb0a9c0b3803b00e2015401484f50b82133c1a48035018603b48f3807d0cde42ac49f80c51ec238947bd80ff884224e203ec07d054e059c01d80290692030c076822304d2032203ec071054e059c0a383c90076015401484f50b82133c03e8349018603b401a91e701fe19bc0cf410580520a9c58d816681ff015411287b125ce1d240ce845b02d903b61538167028e0f2401d807100aa00a427a85c1099e01f4138826b232e071438980ff1d264fa407688d72b92062207fc0550d320d2492487b10cde0412061c2a702ce00a458d81be80fb0d2401a87310e5a1c8449f85e90f8a01f4112866f02dd00d60e38659044500a601482a702ce00ec01a91b500e20f2417580c3067a3fbc07f40c3806a068c01482a702ce0f245a080c3295900a6038803b054e059c01a820b236a1704014833d05d603fc5a3818881ff01541538167041624fc496809d2bbe049c497409d854e059c10582ce805301c402a803b054e059c01a893f0792042417581a301fe02740d3812f125a00a433480c51e8607fc7124029805257d40d441a784ae074204ec2a702ce03fc01d85c10996027433481d081ff034c0688399168e579484088ed08e9027615381670076082c1e481472b960e6c0da80ff27f24d6c0d393170139049e2cf85c71182246c141812683a308b404d86e0834701c402a803b054e059c105893f0b3e46d40a386fd0e5a577c2e388c11186246c7ed8171125e225c5a381270fca4fd411e8a2c82e3015449f859f2bbe171c4618fdb2c36251a084c07105d605c408440c384a6030a0b8c07100aa00d449f84ad02e200ec2e094c90995030e038805500760a9c0b3820b127e167c8da85c1045a08cc0c492e10186577c0cbc5c71182246c0968127050615a452941718b3e00ec1538167041646d41e486fd0e621cb439095df262e171c13888c11186232c116823512363f6c4028655025a049c3f2838115e20bc4102403580e201542e084f5127e00d4269816e806b01c402a803b006a0d1c49f833d09ea0a9c0b385c102e2133c0cb80d3299a49dc01981a32b9a51ec1708f9483470a9c0b385c1007601c402a84f5006a0d1c19e8171032e034c267893f07920b1c7ca824905c1065ea3c84cf08320f24a3a8e9302ee0d8c11a83670ab60624a71806104de40549248bcb11a105c60388055007600d41a3893f09ea0a9c0b383c9028e17040d180d101a6133c0b8819703a20b0cb0f818883a3170427a84cf04ca1be44964197867a235c0cb812f03773e5476f85131efd065e9d1836306e24b9c0cb417185961ea47ca8171110d068e01d8035067a0d1c0388055054e059c1e481470b82068c0dd81bf04e209ac161936929d218c40098e9302ee062435c87130ab60e6c15d8ba32a0d06fe1168714826304c449741bb8792003446b936902ee0dc41b1855b031203fcacc82dc83470b2c3d48171125900d603884f500aa170401a84d3033f24fc0b7c0c51f2900d603884f500aa0a9c0b385c1006a034406984cf02de5334a05819f2bd6443c23a892d1276129c73181ff1b99067e1fe93a282df01c41538167006a16842e084cf01a613d401d816f051649dc0d181bf1e12))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c0b3820b00a20154014809d014a150405b8663023e04242df80c114ee2a8c117936a818301f433484b111c502de07e8a47292628d2052c055147e2b1c5708adf014a2aaa04ec0510076015c39c95df00aa00a4585807f0b8a291c57086871545015e02880552476014402a8029161600ec2e08057013a577c2e288c31fb603f40958186813b1ce401d405780a201540148b0b00761ce4aef85c51182230c7eb8fdb01fa041404e93b902e22b8201dc07d00a2015401482a702ce3d2401d85a100ae1754188809b27ea029c29d8ac510e629b2053c0550b422b1c4398a6e813716842e288c111863f5c7ed80fd020a4ee402a8ac715be15ac5374057824e015c1cd805100aa01f41538167007649ac0d580a680af00a403e805100760a9c0b3805700aa16847a4926b0b8a230c7ed882911823f5c35981c101c24ee404d867f01c612ac57d80c107562cb4092409b952e286c9638a6480af01542d08f4924d628ec51f8a3d09ae118c6d18da710ad00ee028805500520a9c0b380570f12082c01d8a47156a2b8453b8ad902a2463c578403b854e059c02b820b00a201540148b0b1e92170403f88830206026c0a2839b28aa4fd405b83c305320cf45919185263a1954460890d26b600ec0e785c70b3a2c343d884ad2c1a2d2455b40b780aa040c08f812f014b29bc38f8a9a813700a402880551e92015c03f8103054e059c10585c111062c2c05283c305320cf48c7931d00e2230404d40a580aa040c08f812f144a29bc0528a9a80ff0a9c0b3820b00a201540148b0b0b8a2304461891b1fb601fca2a80fd0772575493c81130e9212240848105016e198a03fc05100aa00a458585c5118620a4460891b054e059c07080c529160ee4aea927902261d242448a1b023e4b1c096405780a201540148b0b00fa3d24153816724d601fc02b81590b8a23044658fd7100a03b45238ae114ee0eac9cc95d527720e0406581131546353c08e86bc81db01f402882a702ce00a402a926b00fe015c0ac80ed16163d241d6816f02e20e8c9a78e0918ba401caea417180aa047c2bd85c51c122304022891b17222b720b7c055148628fc58483a880af01442f880570a5d03b6028805500522c2c03e80f101da1714461882901c203142f88159075607041d48195159d04be29d84c8820728f429d8a3e80a30a9c0b380510416049a05dc1410b8a23047eb83b9269e382463295170a2e127c42b40518b8200a40c3812f017601f4153816700a21acc4dc88ab22c215940e5872707b9014603e812f0e7202ec014805114862bb45398aef0afa0e34081916115ba130c45f948b1fb62c6454f41038e722bb42be80291486164c26d816f1fb605a43e58a2b0dfa040c282416f8b4a247c41988c302db4ddc63281298936171a028c0bb0a8624fc014807d0176150c094854b054e059c1de8391025e1ce42c984db02da583c5608a69071a014454a829916460ce458c95dd29f2121450f40518afa139c153816700a2528c50f890d02064b920b6c4db12d2164c11d4129825228fa097c0cf017501461c7874f294644dc946882700a102ee2e080290176061a092c1530b4a171446188292baa317406580512726287417d8a1681830a5c53a8ab327320a0c065939314bd02ee03e82a702ce02ec09280c08177170401480bb030d039614b8af1156a28bc1d583328177039405d80c082570a9c0b38299067204ac2be829715e2488ca7c412b86720a641538167072216942e288c1118655047ed8af114ee586c93986fd223a28ba05dc7390b5a02ec4a440e58b8201f4060873900520a9c0b38a4301ca291c0c381258d660e444dc8309115619fca54856720921b8432093f7240903960148a31148a0e342be85a3274e049c2e28a350722230c14c83391fb616bca0d87ca818304bc0b880292112029e01482bd00fa0a9c0b3807f0b4217144618fdb018223047eb8391061219fca54831b20921d249fb80a715ba4ee454f40a7857a171446287ff11823f5c0b687a12772029c52b40c19486291451894d7147901fe15e812b161605042e2816f11861eec1dc8fdb269e3824aea8c5d0c320304092838d00fe1f2c34585f50dda229424f885701ca145c3fb933115b905c603e82a702ce26e401485c1030e04bc014812b0b4a05bc15e80ba82df2bbc5788a7703322b6205dc5a50b8a230448d8fd72a2e319493c937702261d2440c849b126a02ec4a2416d95422a640cc8a64825704ac5214159805228dc555841507722ad2097c0290b822af2094c45109860a52093c5c10052061a04ec3b90139047e02a84fb158d04262a38aaa820b2a5c532936b154103f62358a3a81db03c402a8b0b0b8a23044618fd7123620a406280e1008a13ec9dc9279088d038602a8ac703922892062ca3b14264b1c51840a783ee080c787930d1c6102761d88aa280fb170415381670052061c58d86451259019e382876a80770a64275800105ad00a601d8067054e059c014807d0416051c11687330792170404e80d101a6029c16181890202587a053c0d301a2062408095ea813b051c11683c91782082c0a38897045a0f242e08189168e0c8c27a9475025101f615381670076019c10580290b824dcc0c440678076019c1a4833d0052027439c80a7054e059c10591b50189019e014803b054e059c10585c100ce) (ReplayFast.packedGroup 6 0x9649880a70146013c038802500ae0edcb1789290d52219c05b838701e242c448f8939095a3f6c45f9631128d015e05380a300e2015c01240f1876e168c02a893b127e027c85d894705220f6c497891b2b4e0d6a02bc929127a55e402b8947018b24fcb188054814f028c0278071004a24dc05380f11251029e0628071004a013c0518937014e05d407d89470bb21cac4a240c5814601c401280fb1252015c49e40a7818a029a078c6a9115d03161c4857d076e168c49d8929126e0f6c09f8119022e0abc15681da814f0edc02a8929128e24fc02b809f2aa224f2051c0a301e215f40278071004a029c0ba80fb018a041405e893d283a02dc49c4105809e24dc1d9893a820302ccaf940fb854605d205cc5d91289029e2028936814705e4038405780ae54c204dc5a50135027e4a28537127501c649589310b52013e4a48011801624cc00880708053230c1f480a2802300a404f80110d7624fc0538f11236a51b44a380c50b3e013c49e4011802204c40534011813e00a478880a700220a8c2cf80fb017246d4a368947009f25cc49a831d009e06bc43f95f310ee02cc1ea893a817303c407d82a30b3e004404f80a712861a7c49d8281017224c207dc2a301e2031449e40f19e22251a05cc3cd0b7a50240a5810101f650445468b850171015e4148226805301c47888125128e027c0788a73005229fc1ba91b515cd00a6014805681e3251c2be87f10e1624fc05387fd218e24d2053c029126d027e014908880e300a4ae5405784f22ac2014c00b12660a9c03885c1005258c4788861109ea133c085825e805300a42de82a700ae0f043e080a7072608b404f828f0362235449687a706160a949ff815e813f0494053402980523c449254029a4960e5403885c1013e00a4008810501e255c42678137023b436476f40f1824a00a204fd24b00ae00a405e90288053492c03880f10b4214fc04f8029066e24ba014c057072a556c01440f180e203c44a38375125d03c65748a4115ce15f42d29381122e21dc2d8405780ae009408e405781e23c4402b8928823b01c42e0811d020a133c06d896a823b58c40784057854e03c41cb807107820474926946d0686015a08ec0f12c621844038812700aa0a8c08e4127854e0534085850d24d6036476240f1813e03c401280a712620494147827f12590496008812481e324c44a3807112860cc449540a7925e251c1ba809f928601c60788071072a027c82486b329561e9c370409f801624cc078817900e2222449f8f11128e24ac498857d018a029c04f893d127602cc49c407181e23c440058071002224fc0a7893280e3050403889b9024901c6005893301e205e409290c701b64c4465b8cb3128e25144958931125e24d41c49381076a01c2092c14f127d03c62e080f1024a20ac0c193010f4a58e2092c0f1249646d4012946d26021d2409381552c8a0c6c49483930afe04ac49840f182a258c402a80f1020616849258161260246d420186110e9249ac2e188c5105658e43ff831b0dfa1e7c0928adc82a3492c49491b5004a053c49f8945004a01fc02a8947127a23ac4828938829f25143f889468293130c2474141801624ca097c3412ae215bc28540b38cd2130c4f683e909be115c03180b321922f94a9d405781924c042de81470f824f74341830b2b1e015a096c6b52a6e2e043d74127a36a51b47d8865d01921aac980862d0696049ca69412b870e04fc4968947126a1ee414983af167e21a4414835d2a522dfa093c7b30f6a182480f4125945620fc56a411f83de1b9207ac4d701e902ee2be87b90b3e02ea04ec09d2a820c6c060411d895e29ea08cc383027e046408b8827121a16ac7e6411985520aaca144117876e1eec12c403b8eb200ea084c34b13a1041627a800682070bac00340fdac620bb207bc149174900ae01582b481db12b42e388c3014720a4051816881cb0d8c99540cd819a038e120847c819b0f7c78640cb9ed23b0c2798faa803f007cb2440c18b460302062c4e906dd03061d686d08137247c41988c30136171205bc3b7029d029e2bd80f6814b12d428e409f876a033425a8572813b3f5c48d809b949e545a03fd5311052230c2a48557131901f6936882d009d01c6149822880af4bdc31f4051a4be1a1201ec03d26b100ee490926c805329d41428a5e803f3d3c78781fb03c23ea400f8f2c801700a42e0818700160a9c0b3822d29de0ef401d809f178100ee00582a702ce00a42e093bf0305002e03e805100520a9c0b385c10076002c39c807100ae082c9c4856523aa0612038c05100fa00ec00587392bbe0a9c0b385a10d6600a42e2809b1182230c46582990cfe3f5c7ed880501fa2a2403887170fca172c9cc831b0dfa044c065860f2a9653ec9cb89ef2826094c0eb407183422a9a02bc05700aa1684add8543159621cc576405780aa029c56f400b8076014402b8739013a2dbc0058acf0d222bc2005c07d00a200ec02b8739013a2dbc038807f0a8200a40528141067a0a6415381670786577c02a8b0b09ce1eec1dc931d02ca209c48685c7016e054c3e68ab70cd208043a4913724f24a3408c850f022e249443284710016288205bcacd14ea4b1c516407f8052014401d80570e7202745b780a52bbe0a9c0b3820b09ce01fc07240a59476291451882911425027601d80570e72)) (q (ReplayFast.packedGroup 6 0x546305804320be110c0a88094819b1b8c066894282a3241c2e7806f8c6e01bc484414f800241f496b847f21090116022893e829716dc04a4141a4ae025209fd5d3027e1b0c558413f865e0c9c549413d82f60252099c17d012904be2628094810f117c0438938819f116c06789388187030c49c40f786821db456887b2815f03dc7de80af1f9103de07b878b0f2e3ed207bcfbf0f1a3ea2057c7911f650286237800681371ccc06c403d87ea0fec01e925681271574b3040258f8e026c050858f0cd2024caa885cf004a001a050c6e901271f1c04d84c5000d01ae7889639248a062201cd3890f821d94057803901261b74355806b228e1eac3d980f721ba0d34099821f00da4e440cd8a9081271d9405780390a6a14cc36e86ab20be485c27087ab0f6617a430482608077429c050809308be00ec294813d012904ae36c8fb88127028404940ef87f21fd41fb40a1841a022c8ff90a7137a0282035c5b900d641841ce80ef0265024e85389390832417c043401188c2004449c403ba08e04ac853812f08be024c18281b302260c6c54a8ac3007624fa049d0a7025e117c0958093026304c4232413d8b9e04c62c68006825f0c1410694788257429c1828419010e083418b412983ca447c121884111ce10c2093c8810c0e456c27b846707f102762c484168137026c0938f110139049e003963120ad03f6874826a81e3086433c4087880e03c404380fd1c35049613582f504dd046646981e91191045e48881df121d041e30e91f6820b38e43638e3a819b03341ab86c90d9a3ee2081d1ab251104065758a7d0b522902079cdf30dfa03cc16d8ded1bd213c454540fd81e2109471640fb9e123c94ad28dfa81e3101c043843b08463872043c43f087a021a076c0e9062903864c88f3e819f033c38082c50fbd03663d788a30f69033e38080cf0866106c70e40cf9c26109c7ae40cd9f823eec3698fa0818b16243a540c18b6a0dac11682310a5a4bfa05fc40f20ca18bc42f40bba17a45d415840b996a6296a002d3c70172003400240b9a78e550c05bcc47188207ac61440b3ac62001a058c6030dd1029e77981e91bdd029622990e4814713c409e9077013d0286106813a8017002c2a9409f8016153a04ec00b144d026e0058ae4812b002c4a04093801627aa03fd3e50812115a03ec0952ad501c69da86b880af09fc13e89dc800f002c00340298052013a02ac00b169a001a027c3cb25fd00a658e9384804b16645c98a5926b1005e24392ea80230dec1e980110dde10cc7b34011887e5802005c00b028201f400b8025009e00444a395790b4600a449f857f127a164c475820708f224e2014c57f0a1a57cc49e848b0b260fa40764011804a013c00b801100aa24fc03e89470b4624ecaf9829107b61a7c497891b128649b433489352b4e040c47189368023009400b807d00ae01fc008893f019e01c450640118afe0044286926b22c22bb42c980290b0d01fe03e805700fe150c49f893d128e01c647589f2804b01c40498025072e556c00b90bb036e0a8c9908011021624bc49680d90319024e03880172c62015e02a923a802f024c04e80a1009e168c00b857f0b8a2304461891b1052251c1ad893f00ae164c1034017809e168c049809d0022027c2be83890b8a230c4148fdb0f961bf404d82a3127e015c26d85931fba596c8958041020e005c05f8011019a285a04dc09d0142013c04f857d0b461714460891b0022026a050c09d012601c403e857f01460d0402785a30b8a230c4a380a51fb63f8437e88290afe2dfc00884a72c4203cc050893b2a2644ac30f40a5804a0a8c1c98b372371028e2bf8947009e168c2e288c31fb622e44a2409f802228b204ec04f0b4601c403e857f0b8a230c4148b7f00220094b1880fd03b1026e9368a1a8127013c2d1807d002215fc2e288c310520364b10407d802224a2038c0112b95015e00882a301c1004602b8025002217044a485a300e20ef41ca807d127e01540bc892b0126251c2be809b1f9e250caac80b3025e24e413b84b52065026e2be801112920ee42d18141127a4c3c48689171fae246c43b8c6502521f8a049c071018a01f6038807d00ae01c41ca80111292522cab8893480fb05e449540718022015c4a489371e22251c03882a3127e24bc02a8287128601f40598939096a238c141866b125901f62be801112920a1c4a18141004a24f415b930f0e2257dc48687fd0cd23f5c48d8283126a238c5528093125901c602b8f11128e00444a48937075a168c0a080250a1a01f40388935127a027449782871286026c49581a5125a0ca40d793132be61a54059893a8137015c7888947126e15f40088949013a24bc143894300e224f4286809b1fb64dac49d81010175027649b80111292050403e89351e22251c012809d016224aa04ec0111292050403e89350afa0dfc0129581125a0ca404e8879040901c60088949028201f449a83ad06fe00942bc853b0182149c9a7831b06521d2434c8a491259015e02b8011129225140a089470b464e042be83a5121a245c49b81791fae246c43b816d1255015e0a08057009e01c40624057813e013c02b82a3127e24dc4a2892f00aa0a1c4a193af127227cc052409f809e24dc49e8945019e0dfc19585790181015e02b804e80e305e4b18892b0772027a02bc0b9126d) (q (ReplayFast.packedGroup 6 0x8643018667007d03d60c884ed108a223406ac0a107cd034e8ce906481a3277c20289b0809f217c02791ba819f19844a18667034902761b284f90027177404e80130825031645181588183360c0ba8d96817f43f40fc40b981723da40bc8f6e817306a40d58fa6813b177c1f8846c80cb3ea40ba8f94807f00fc7b68f95034638c201fc03f1eca068470b403f82ca06ac715403d838e07640cb81991f5100967b28e2b01fe3dfa002c007012a001441780072c62251c4a48025127e1d343c4809502fa00f42f88137007d00f649f8025129200f404a817f12660ee47ff8928807b19b404a4025812a05f44958945012a00940038005098a1a9c5a8865d007900960038005012a252426286e5000a025400384c5127e009430a817d02fe1a64091893507760d04ab882a106c21a9c5b594b90cba04d4b0a931700c9009637295a70d32048c49a4005800a00944a1827b126100964a18095000a05f40bf80070b1a027405c89490b6a009425685ce804b02740028943012a05fc012817d0172252485e8699125222ec48a88f10052251434780070db60a140b6892d09820cfc08e40b98d1e08e40a9869d12560314494409d812a4ba44a3403f8f0200fa002c09502fa00144974025804a24fa04bc5190231009604a8025000e13042c689430266044c495808d08ca2522012c097033e04cc4a1809502fe001405c869d128a00944958929125e251c1c5809c817300a44a24097839a4c547c240558dae04aa002c03b0fb6001402a803a80fb1b5c4a1403fa1b23bb201dc9431256001cac289490076251c01f80bd02fe24dc11681d302723fd4499403f8456060201dc9490202037406d93111d5500164a48007005200ec92c803f030200142eb96452ada036c98883070d4e022c06a80d2800b001c01489490b6a00ec8638005007e06041c9884d078e489c06083d70be2555412593192a4e022c0674005800e2524014803b007e06041c99259078e1f0426280c107ae17c4aaa931906060c1c0458dbd000a02e201fd2590ee20f1cac285b50f820514a04839f017a01f426280c111ee09444f895b5007e0434501847f09f100ee4a480070b6a163401d80970302036c98885cf000e252401484c502c207541a78e96812f25241e0839307ae252401d80070b6a025c1a288ef017e0342069c90b125903462c68464817f0d140458949217a0ac43168393078200a400384c50cf2036c9888be7018234ac1618a5d14b605b46524097929242f4158862d07260f0401d85b5000e16340148351012e131405d80db26220c845f380c1192615c424382131776325c65081ab1835025e098894880fb16342e7403b9292001c01487c10796175c027822d277e060446a83932052092c06a894316aa01f404b95a906a242740844029929200ec04a8007017e00a411093bf007224fc027874903022354105831b01a500a6014817f017e175c38a4029830200e449f80bf009e1d24014822101a2236c18d834701a724ac49a82f31265034601c8007127e2d34068819d127903461e78039000e24fc05f804f0e9200a418f82e9044203441a3944881a3034c06888bd147a291407a8a3281a30ec408d80d081a7286c54c8aa101ea2a12068c51f127902fe01c893f044204dc0038b4d01b64c4405f90d9039a3a2a01dc94903ae0f340a387c1000e047c116809504422d340648029009e0c7c01d907901a603440ed819b020653920edc399136e57020cdc1d7094208840cd860902fa2f5a0cdc24b07260d34327403b823e013c014831f000e075c5a68221045a0f3401c8e9311ae53940ed819b04d609b412684fd0c1a00ea0edc11f04423a4c0eb822d079a53a20ecce231f0e05e47c2411f812a001c08f817d015702ac4a141d7812a001c08f817d0e29047e1e692ff0ec61d74262811e83a724dc144892c8273001c144837f012a24b44a483ad0d3a4d345b0831d126a5614ac08947125655d409c41d186be46b2012c1d1004a0e5c0be87d72ab6037498880db03a61a8475541d3804a250a0e8c92d000e56140128644839f07b40c0403d807a58f20e5ce170306388a0e4ce35034e385a07ec22d01f9071e7188e35032a388a04cc099090211b20e2c063235d070e2d990848383024c1f241bf8986001a0d7d1e1035d06de48e82ef120506d60ab951e81c326040708f3d0a363d32070c51301c104063ed869d0201058e0b1891e826b1f74b0a8134836700dc1fb80798b1601e202bc97f00ae26920d8cf8f1f6a060c7bc41af883219220d5c437127106a621c8938834f10d449c41a5896e24e20d1c4331271068621e8938833f151449c419d8a7a24e20ccc42d1271065e2158938832b10a449c418d884e24e20c4c4251271061e2118938830b107c49c4183883a24e20bdc41b127105e6220893882eb10fc49c4171887624e20b7c63d127105b63218938817f00e405f400583ba0012083c053020d029630180a482d3180c1b24167802a08da0b0c39b017a03041274039911205849c7938d06d6059c01c882f27862dc201cc16902c216e40b385910b9e1aec1108889155a2d6401c416982c205a402a893882d305842dc81670b221bac2e741678d7622240c04165885e24e20b0c6bb0a0d05668ae84db140905563af8bc881e31154078407d845a0e4c1de837c80bb017403e84c12355) (ReplayFast.packedGroup 6 0x18ec7c9801320b20c3c82c8f2b262a419420882151dc23f142438ea3123a02fc73f401382f205d47c98d9b1b7a051c0a78f0d03fa02e40a284db0aee11fc00986f6817326b482f8f2b002e39fc0a3850d1b3636f4091847f0aee46742918fc51dc20bbc48e884f10a220944078b6703f23b0c7518041023a44ea029c63b01710116022878100a504061e1812481d30d54074835281e306dc10a40e38dda040a060c0f10182038a078c0c11f71038e3678fc081831b543658fba81431894018407b9db605ec76f407980f20404837407980f6104400d84db028e0514060857700260fe41b2800d00f101ee85583f500f60fdc2ee8d09010d01460a381450a05009601280e3004a0144708817b1c35014e7da8fa5030e3e3a028c025031a068c7ad404980a64742017c5e9262e0142016c1a71f0d002e29a81dd01421e24005821704221e8c03b80f103ae17ec0248b27005e064c422888d07ce00b42768ec4801707540c28ebd1f0e002c7c240a1839607540c28ebd1f0e3e14050800a83af1e2403b8ebb1db63db479084f105660b8a0c2c18503063ea20eacf5f03a73db40ca8f7080f3051403c80c1001e2f120d2c1a5128506fe26d81be83a3051c08f814105f9072e01880d512a907260a384f6812b180418f87ae809f013c04a41c3acc602520e0c1c1012901e603c8094836706cc04a41bfa47a02520dbc1c3012901be037809480bb017404a41b191f602520d4d03d0129066e2ff80948127024c04a40ef81de02520c8c6150129062e3538094817702ec04a417f969a02520bec85f012905b6417809482cf0ac404a4165ac7a02520b0c7230129056e897809482a742f404a41478b6602520a2c58b012904e62da8094826b130404a41318b9e0252095c5cd0129048e2c6809480ab01545d78f9a823f1d6c04a40c98052032208ec5dd07f5046e49785d3126d00ee01d80948103020436c8942823324fc09b878101c1030e22e80c2822b4efc003410f97160252084ced90a263d02083c17f012900c633c80310ce10406006922a81eb06fc2a640f19f663e340c18f7681d703ac0788f6d03523ea2078c17903563dc2075c1c91c61038e0d0818702ca383206ac67900624062060c0c101aa361c0bc8c3881ab06840b88c408183030461e40d19dba14547c740a19ebe3e140d38f87014219e407880311e8240643ca81b0819f1a747c540c9819e19e401883cb203203243f440cf950e00c433c40c98c4a46ec33840a988fe010427c95ec80b726ac4f1405780ae0a244a1404f8c4a19e433a889b063e013a024cf0703063c3a018c0cf0062180c33380950092084482f8024809300c402480cf0cc2199c33281dd0c0a3c2430186010bba17ac7b28f272ca200bc0c9883d0d7e016c05491bb04aa4c1c7bf9217007d02a69c280c91f42036c0838ea080b71afc3008fa31f3e17742f590d71f42187433e8107119a3a84376913b1f4a3dfc0ad867a8063181433280a900b646cc02493332a7a0844330894301aa180436580d1202600c48dd40d1a0363ebc7a98fc70f36034202dc0a90cc2250c06a85dd0cce485c332860300b6435c3658faf1f16060c7ba405b812a02a4108805b0c0249143338661099a11bc06a85dd242e199430286030bd607745b882550062280c0758fb301c6266c4ce8709132903ae07a81011ebe3e3478384ed01d504060c193071eee3c141f08e6e806302a4333803121ba198404a804f0422016c1e59275012a180492280490c0a180c332954b04d64fdca0988b501ce17cc7ab40d58c023f0c0248f510cc202a410880d51e66095412e91bb1f81035633386030c0a02a410885dd242e07747998f731f123c5406a930681d7062c07540a98cce02a482f86030133028404c40a98092198433386650bba1e4a010c021015103fe71e81ab1eed03d679081831e45035e6ed8ea503563a6206ac02f05c9032e3ee90dc8143072c0cb81ab1ebd02667188f6d01fe3e1202dc0490c0a198433390bd237652ac10d81d102fa035a024c1090092096c02d40498092083c799405b8cce180410c80d5009203d47d580d503ba17ac33386050432016c02480a10bba104c07a8e2f004602641f3888f0ff63c341bb8b6d03263b0c73f82a702ae059a04cc6670432016c06a8049257e03d477080d503ba199c30086050432016c024962b020204242ee841301ea38bc01186030196026478640cb89ce20f408a8091019606d473f409989ce008c2ee8413002a14342ef85eb16da064c15387070e1a040c7e280090a42366c0658e7f0132043a081c621036d03d60d58e388093012406a82190c0a18042f581dd1bea38f4718802f01e9012606a86050cce06ac787810900920774081410981aa040402d84490cce04240d58ea682130354080805b0892086430286010bd607746e88dd91bba00bc0758845111a02841f384ed1ba9040e010810281ab180c7b986030c0a0864080805b03ba112470b8f0500420644422880f02ba3a6a02dc05b0432180c70b8f5f0cce065c3018f6d00b7199c02d80ff03563e1202dc2190c0a18042f581dd00b637ac7108e1f005e03ac422888d1c3613b406a405b841e086433381830212016c6fe4109907a086430281dd021203ac7174109843237d202dc1dd00b61afc983916504aa086433091bb1c75040e96081908203)))) (q (q (ReplayFast.packedGroup 6 0x3b74314907100624704b15800d1bce051c04e90851dc606acaf68eda80f7004476f8007026a01ec6f381971dc501ee0358ee700223b7c003813508de02d410c821704223b647678ed11dc6060c76d92cb006e394493a808f1d1901ae77180111dbe001c09a81a7032a05e476d8edd051a379a008c007002201ac76e81871dc501ae035801100f63b6c2568073a0de58ac006811f2bd901ae008807b1db63b9c0ba81891bce265c76e4011824601ec76d84ad00fe066c0a580111bce091c76e84991d1a3f64a7a920c802301fc0cd806b1dce159c09184ad00e6021c82382031da2123c30b80731dc600447748ead0bda1b4c0d7849280d701ec76d819b027201fc2228edd1dc624fc2888eed1dde01ac7758ee9095a4d641f583e900fa052c09c80f50f02039c002808080f7022405b83d9095a068c03d91c11bcd022600383d9095a022205bc0b70db23b9a05bc0070316250a008c0b702ae18ec0088ee31bce3b7c0ba800700fe0fa4a8f810b209a3ba49208be11dda1b4c36f879115cd02e60cd8006816f379c05b81791dc502de09a80068153146c2888ee2814f0014045802d042e001c0c0871501560e7c05e90808107029c0418195033230f2053cd971882065c6b940839ade05e461a405d827a01745ab91b3019101be09780050e2a02ac7fc81152a55017e0e6893e80af04740cd400180be0004037402f8d3a00a2000c057000200bc097823e805f02ec09781230172000407a816d00be0774017813f06a60462017c0f500ae000409780870ca6009430180a9021e017c01781112b9e0504040c12f0302468c1cd8b4b149900be02b8001025e00941f681dd0592017c07a832d06aa05b404386530efa180c0548483005e24fc07094251201017e002805f00ff04d405f405f80be015c00081dd000a051c0a088a30a6a04cc08989430056019e046892a80bf015c000806680af017c040813300fe015a040c08100ff0774045818b016a11cc03f40818102017c0c2810700ad01fe329865f00fd02060a381dd016a048c098405f816e00dc0ee8001014e02d4045813b010653341f5826f00be4c5c9e88081017f048c05c408184de24fc0408101289d02060408172816f4a3c00081dd016a115c053c0b508e6029a05ac1350115029e04580899726066a037c943051224da033c087026a00f2000c067016e022405380b50002077407d8135033601bc0d840bb8296066a05bc0670112056a05ac44502b5029e0448067026a029c222848c8153048c2f484670291029e39a8066811307740e2800100ce066c037811680ff048c2e4400180ce048c0ee800100fe0fb493e80bf090602d40448147081203e2044c1dd00fe49f405f824500ce02dc04489132a4e0ae43c783ed07d6054400080c1014e479c05d940903ba02a407a817f039e037205dc18b0b020d1c1f180bb01b9030609a862f019902a60548352817f019c09a9359033501fe03380b700fe07742058135031a056a03fc1dd00ce04d405b815b00fe063205bc135024618a422286050b9102260ee808900ce04d400881511bed029e2f493cd0359019e0ee80672bae029c82f815e80cf029c82f8066814f0774b158629028e02c430280a68163050433a40a7a382417c08b401983ba0064b1581470325006600c80cd012f04bc06089428033417c0ee80fb012e00642ef83f10c16309405b80a70162250a05bc62f025e005c05f86b9049a059c13140199162003400a9227028e417c0ee80fb012e0fec00c80b7210906c6053894280af077402b41938282464a07dc0632431029e07d87b70db2029a0c6d1af0021009622c802480a7145402940d181a23e12050c0d5014205f2018c629006105960b28006830b00140c0417b806e0214030808b043a4b5c028893e826f04cc09b4177899a04be097800680f3004403c808682d358ac04c4125a57e026208ec14b030103be0d88006805b03bc7c2802d1ebd03be0c281d281a70a3406994b90115034e0d2803721ba07040dd893e819f184c32390ed123903260a5817680ab01544a140c7839a033a03dc07b1db9006623384690bd2103400c40c5828e031205cc147026102a631c8180801f003c71c8f89032e3eb2015c0c91291004e0548168801f003c71c81ab1f59003e003800f0056004c82f8f7301723cbc0f4905f1e5e048c6de8fa703423e5c23f80bf1f8a031c98a893f0a2a3b92063c6211b7a14340a385770a463b94177891d109e209445b8b6713123b1c8f88fb681733dcc003800f005636f4b15906f001a57b40db847f023d02760a3815508ce17449cd402b9b56356430189768027003c70a8e330c0618a40098d0907f1004e0918603188a36f4b15906f028e00341fd81b708fe04c2007cdbd0c76004c70a8c451c5e05c4714802b1c6e47c46f0800f024611fc05f905f1f8a380405c850d028e053c2bb81e30a462a3c6f2400f8c0e2c4c1fc800f001a104406381c8805738bc0b88e29188a36f40158fc50013002405f863320ca0274209800d01dd02fe091847f01a500ae71781711c52311431d8dbd0dda00ac091847f20be380405c850d028e053c2bb81e30a46014c6f240b9927e4c5428a8de4805738bc3cb8c450c7636f483e8df1135a139c82f81e30056378420881470139014e3c580e28027004c029409d813a42da009c17502f2) (ReplayFast.packedGroup 6 0x2e004800f000e066c0998003228e543c00595ed11021ed2007c009000a1db43d987af012a001c059819b0be203dc0ac86f10e890036072955a8013051c002814b030200340958147029600240074011928600ec37f400d800e04d42ad8567091e02f438a955f001900260658008801b0034008801900ae001a008c019002204bc045818102960f2400d801d004a180c00a85e50c56005c15f40158c0604bc33b80b10322005200bc011003600640c083c9003a022c097802502d6007c49f86510c4e18ac00b80ed027e038200fc12f03a1007695f906f00d2032200dc019030204bc045814b028201e200cc00700224efc08d401786a60f140744015800242ac58987b48023004409985f7126d0046006801112e2016c4c54011801a426c0978139026100360778004800300040068011002700b40de800280230034000803c801b003498a8002801b0044009800d051a018c8d581a9000d004e0a380110abe04c2008c0010022112c04b4011800204bc00984cc801b0004008800d0027051c09181310036000c075852308fe15dc0098da4801b133403c4001a452003400a89ff002e133402780010032031449f962b14b6031c0144019802a00344ff8017099a000491487a9009e000c95f80992bda010452d802914aa1a747658faf09e23f1a00bd229001100569148011825e0022006c31b06960d243358943005224cc49b837f005e2d82005c0eb024a000e0078003025e250c006800b002200547b88ec9005a3ea4225932323a613bc7dd817d00a21a7456c4015825e250c367802d08963dd40d38fae802300cc5d0802c8017000c8e0800f001a004409780030116001c10b846f0016029c002805d049a1c52008c00f001a000c019808501162e8400a8007025601bc0e18531036a50f2007c165001b000c006800f011608643748054801f000c01b808500c2022c007800d0022047c052821c8023005c001803724ea0a34045800d0022024c0d98123026204e40a580d3127e011400c954b2621005e001803724ea0a348f8808500c2003c006928f0382178c49f805f003a3e32007c003031e000c83e808b042e062c001808b042e05ec146800d034a06ea006c007000600dc0428061008e005404581dd24ea0a34097801108de121c006800f038605841fd88811286007c01080171d5100860ca816f1cee3c8c7838f89223e04a441e8f8b0d7e332c8dd40179d063ee478980170122009c88f8243191e21040a688170159007e7d686d51f51003e0028003006e49d4243808500c204bc007401d802206740cf851302123c8c0a18f0680333a9c2898e9e801f1c5407e80aa801b000c146808b025e029410b81c3049a001438a40038006002611f803f00e600240068f9b034238d2006c17902e238aa004c23f007e01cc0328e308007006c008800301d600346d28e311f5206647c280091f6a05dc23f848720be003c7408f2d03e22474425885120ea203c88f81f91e1e3a9c0788160801338c40cc8f851b4a0022006c003001a00640e38179032e3e1a00cc01301d6002600d8008802f3ef478988dd1d91004e62981791b69003600180eb0022007c28a893f028e14d4299915d09c2058400b800f00262c4c4408019001a417c458801d1c6a380c08285ed0f22033a00ec1791e263a0c79885f904860132009c01f0a2a03ac05780130039007e71f81791f7d007600e81791c7a37d46f188ff014500767de8f131d063b2412180a2802742dc00c905f002605e479880e31f79004e71a8e3d00a6380a001c00307fe0264965801100b204bc0098e311d02007400f893f01523ed406a88a30f4601dc0ee8fb300423c3c8548f2d26162be2010c1dd004238c200fcda5025e051c0e58535237a053c3d387a300ee007c78780211f65004e00183ff013204bc00d8011032e144c629893f028e072c29a81c307421e9c3d181dd1c7a004c6f1814f11ba03ca001c12f0022000c0118031013201040218ebd1e0e012c49f80d101aa0124451404b8022072c29a83a100931e8c0ee88dd1f1900c6001800d20e1008e001800d20e23e12001c0031f0a58ac008812f006201ac3c484491d4e18a42868147004618043d487a30cea3d3c7da853322ba0774271905f1e5a012431082a7227e043476240238a1a04bc0188e3100963ecc03a8fb5074201dc0ee80231e5a42a40108f0e804738c47b68023089231e475340759f6604bc01887891c621bb482f8f2d03d2040a001c075000606ac0b481470a1a02642248ddf025e00c4314801100f618043d487a30cea14cc8ae81dd09c6079c71f8e0b0f12012431082a7227e04346f1407b835605a40a3812f013200c40aa850d18a61e24314801b002203fc276809f115a1afc266905f024602740008e03233a247471f4075825e01d401881cb01aa034449f4075abda4b2c09780110f1201ac7118e770386007449f80d111461e8c03b81dd1f1a0044025812f128601d40108807101a3c1c35f887121523c8c17381b905020cd2035d22b2bda11fc965801b0892420cb15814702b206dc03b8c53196a34c406f8c86800704bc266812f013200c42248e9b0022385c02586291ace006c091905f2c563c842868147013a46740aa8f7900022474177884f10a22094407812100060572008ccf719ea004476f812f000e04d40358ee700f6)) (q (ReplayFast.packedGroup 3 0x2524000807f0009000600580090002028409981670f82048c0988005000642b4a8785250186020c969400f8006044c046400d926e002c4a18133001a044c033400d800a01fc001400b8012050400340018012002c05c800080170024007800b028a0644099812f001a036c00a81370072136c06e80070336543c4a193110d42035c23f8caa801b0034005812d02a50036007800d108e005600a8002801b00540018009001606440978145001e04dc26d801500a2005c006836d006a01c200bc0090016003c09b80510266451c0c8812f020e036404d80c50e5e1d1c3d98b01037e47643b487c50106049a00ac0090171) (q (ReplayFast.packedGroup 2 0xc856806d116205f2002c013007900064a48005027a003c00089470016250c34e838516c20c6c143934d075a24bc494800d2aea24ca007c00b128600041439585125d000e004819b000500360b1934c800b002c0088001800224dc00690c7000900360028133129201fc0058943001e24aa000c00d126e) (ReplayFast.packedGroup 0 0x70012066c000800b00060012005c009001600043ed802a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34204 : (runProg 6 (evenMask 217) (s34204,get4 s34204 0) p34204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h88 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3973 u8 8) u12 12) u72 72) u76 76)
  have u81 := (R (R (R (R Z3974 u8 8) u12 12) u72 72) u76 76)
  have u33 := (R (R (R (R Z3975 u8 8) u12 12) u72 72) u76 76)
  have u97 := (R (R (R (R Z3976 u8 8) u12 12) u72 72) u76 76)
  have u39 := (R (R (R (R (R Z4743 u8 8) u12 12) u72 72) u76 76) u103 103)
  have good : Claims4 f s34204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),(R (R Z4886 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u39 Z1770 39),Z5799,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2550 113),(R Z6813 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z177,Z3619,Z177,Z177⟩,⟨(R u24 Z1210 24),(R (R Z4977 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1954,Z6090,Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R (R (R Z7021 u64 64) u108 108) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z503,Z3855,Z503,Z503⟩,⟨Z1391,Z5153,Z1391,Z1391⟩,⟨(R Z2183 u108 108),Z6366,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2949,(R (R Z7521 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4789 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5457,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3048,(R Z7776 u108 108),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3420,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1039,(R (R Z4912 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1822,Z5964,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3684,Z247,Z247⟩,⟨(R u93 Z1293 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),(R Z6142 u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2797 39),(R (R Z7151 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z536 u12 12),Z3883,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1417,Z5336,Z1417,Z1417⟩,⟨Z2229,Z6426,Z2229,Z2229⟩,⟨Z2976,(R (R Z7596 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z926,(R (R Z4813 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1535 93),Z5526,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6648 u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1111 24),(R (R Z4933 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1838,Z6006,Z1838,Z1838⟩,⟨Z2644,Z6885,Z2644,Z2644⟩⟩,⟨⟨(R Z295 u72 72),Z3758,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1343,(R (R Z5019 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2067,Z6192,Z2067,Z2067⟩,⟨(R Z2838 u103 103),(R (R Z7271 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4746 u8 8) u12 12) u72 72) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1446,Z5383,Z1446,Z1446⟩,⟨Z2247,Z6520,Z2247,Z2247⟩,⟨Z2995,(R (R Z7704 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z4835 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1583 93),Z5635,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z6692,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7845 u64 64) u118 118) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R (R Z4951 u12 12) u76 76),Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z6050,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2667,(R (R Z6970 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z408 1),Z3803,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,(R (R Z5046 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z6252,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R Z7378 u108 108) u118 118),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4768 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1485 93),Z5414,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6560,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,(R Z7741 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z991,(R (R Z4857 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1733 u33 33),Z5713,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2508 113),(R Z6759 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1018,(R (R Z4899 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1800,Z5841,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6833,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3635,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1219 24),(R (R Z4981 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z1971 u118 118),(R (R Z6100 u64 64) u128 128),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2742,(R (R Z7036 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R Z507 u76 76),Z3866,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1396,Z5278,Z1396,Z1396⟩,⟨Z2187,(R Z6382 u118 118),Z2187,Z2187⟩,⟨Z2958,(R (R Z7545 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4797 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),Z5469,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6608,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3052,(R (R (R Z7790 u64 64) u118 118) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z6858 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3716,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1310,(R (R Z5005 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u39 Z2002 39),(R Z6152 u118 118),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2807 39),(R (R Z7162 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z551,(R (R (R (R Z4733 u8 8) u12 12) u72 72) u76 76),Z551,Z551⟩,⟨Z1424,Z5353,Z1424,Z1424⟩,⟨Z2233,Z6436,Z2233,Z2233⟩,⟨Z2983,(R Z7612 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4817 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1555 29),Z5531,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6652 u64 64) u108 108) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,(R (R (R Z7822 u64 64) u108 108) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R (R Z4938 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,Z6016,Z1850,Z1850⟩,⟨Z2651,(R Z6894 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R Z299 u72 72),Z3763,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1347,(R (R Z5025 u12 12) u76 76),Z1347,Z1347⟩,⟨(R Z2077 u103 103),(R Z6208 u108 108),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2843,(R (R Z7282 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z4750 u8 8) u12 12) u72 72) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1454,Z5389,Z1454,Z1454⟩,⟨Z2254,(R (R Z6532 u64 64) u128 128),Z2254,Z2254⟩,⟨Z2999,(R Z7712 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z970,(R (R Z4839 u8 8) u72 72),Z970,Z970⟩,⟨(R u93 Z1593 93),Z5652,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6708 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R (R Z7852 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R (R Z4956 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u109 Z1906 109),Z6064,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2671,(R Z6994 u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z440 65),Z3814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5052 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2146,(R Z6268 u108 108),Z2146,Z2146⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z7391 u64 64) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z750,(R (R Z4773 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1489 93),Z5432,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3033,(R (R Z7749 u108 108) u118 118),Z3033,Z3033⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4862 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1749,Z5721,Z1749,Z1749⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6795,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z4903 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R Z1813 u97 97) u103 103),Z5860,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),(R Z6841 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z4990 u12 12) u76 76),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z1975 u118 118),Z6120,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2750,(R (R Z7094 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z511 u76 76),Z3875,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1408,Z5316,Z1408,Z1408⟩,⟨Z2197,(R (R Z6400 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2965,(R Z7552 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4803 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1527 93),Z5480,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6624,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3060,(R Z7797 u108 108),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5990,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R (R Z6868 u64 64) u108 108) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,Z3729,Z281,Z281⟩,⟨Z1322,(R (R Z5009 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u39 Z2032 39),Z6164,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2820,(R Z7210 u118 118),Z2820,Z2820⟩⟩,⟨⟨Z557,(R (R (R (R Z4737 u8 8) u12 12) u72 72) u76 76),Z557,Z557⟩,⟨Z1435,Z5369,Z1435,Z1435⟩,⟨(R Z2237 u108 108),(R (R Z6446 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2987,(R (R Z7622 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4823 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1565 29),Z5588,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2398 45),Z6664,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3102 u108 108),(R Z7830 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1146 u118 118),(R (R Z4942 u12 12) u76 76),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1857,(R (R Z6025 u64 64) u128 128),Z1857,Z1857⟩,⟨Z2659,(R (R Z6931 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1351,(R (R Z5036 u12 12) u76 76),Z1351,Z1351⟩,⟨(R (R Z2081 u72 72) u103 103),Z6220,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u24 Z2850 24),(R (R Z7331 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4755 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1463 u76 76),Z5401,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2266 u12 12),(R Z6542 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3009,(R (R (R Z7726 u64 64) u118 118) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z982,(R (R Z4846 u8 8) u72 72),Z982,Z982⟩,⟨(R u24 Z1617 24),Z5661,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2490 49),Z6734,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨⟨Z139,Z3585,Z139,Z139⟩,⟨(R Z1198 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1927,(R Z6074 u108 108),Z1927,Z1927⟩,⟨Z2675,(R Z7002 u108 108),Z2675,Z2675⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨Z1382,(R (R Z5056 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2152,Z6284,Z2152,Z2152⟩,⟨(R u113 Z2927 113),(R Z7494 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4781 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),Z5441,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z6576 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,(R (R Z7758 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z999,(R (R Z4866 u8 8) u72 72),Z999,Z999⟩,⟨Z1755,Z5752,Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z6801 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3378,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1035,(R (R Z4907 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6848,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),Z6132,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2787,Z7133,Z2787,Z2787⟩⟩,⟨⟨Z530,Z3879,Z530,Z530⟩,⟨Z1412,Z5325,Z1412,Z1412⟩,⟨Z2206,Z6412,Z2206,Z2206⟩,⟨Z2970,(R (R Z7565 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z921,(R (R Z4809 u8 8) u72 72),Z921,Z921⟩,⟨(R u93 Z1531 93),Z5498,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R Z6632 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,Z7804,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z4927 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1834,Z5998,Z1834,Z1834⟩,⟨Z2626,(R (R (R Z6877 u64 64) u118 118) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z291,Z3738,Z291,Z291⟩,⟨Z1335,(R (R Z5014 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u39 Z2038 39),(R (R Z6168 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R Z2834 u103 103),(R Z7250 u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z4741 u8 8) u12 12) u72 72) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,Z5378,Z1440,Z1440⟩,⟨Z2241,Z6500,Z2241,Z2241⟩,⟨Z2991,(R Z7690 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R Z957 u17 17),(R (R Z4827 u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1569 29),Z5613,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),(R Z6676 u118 118),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7836 u64 64) u118 118) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1152 24),(R (R Z4947 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1866 u108 108),Z6030,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2663,(R Z6954 u118 118),Z2663,Z2663⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3795,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1356,(R (R Z5041 u12 12) u76 76),Z1356,Z1356⟩,⟨(R Z2107 u33 33),(R (R Z6230 u64 64) u128 128),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u24 Z2859 24),(R (R Z7352 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4764 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1475 29),Z5408,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R Z6552 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z7733,Z3018,Z3018⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4850 u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨(R u49 Z2499 49),(R Z6743 u118 118),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3614,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1203 24),(R (R Z4970 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1943,(R Z6082 u118 118),Z1943,Z1943⟩,⟨Z2679,(R Z7011 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z491,Z3849,Z491,Z491⟩,⟨Z1386,Z5093,Z1386,Z1386⟩,⟨Z2171,Z6350,Z2171,Z2171⟩,⟨(R u113 Z2939 113),Z7512,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4785 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1497 93),Z5448,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6588,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3044,(R (R Z7768 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z1003,(R (R Z4873 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1761 u97 97),Z5775,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2529 49),Z6808,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1008 24),(R (R Z4887 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u39 Z1783 39),Z5812,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2551 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3620,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1212 24),(R (R Z4978 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1957,Z6092,Z1957,Z1957⟩,⟨(R u113 Z2720 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z3857,Z504,Z504⟩,⟨Z1393,Z5158,Z1393,Z1393⟩,⟨(R Z2184 u108 108),Z6368,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2952,(R Z7524 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4790 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),(R Z6602 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3049,(R Z7778 u108 108),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),(R (R Z4914 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1823,Z5968,Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z265,Z3704,Z265,Z265⟩,⟨(R u93 Z1299 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1998 39),(R Z6144 u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2801 39),(R (R Z7153 u108 108) u118 118),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z537 u12 12),Z3884,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1418,Z5342,Z1418,Z1418⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,⟨Z2978,(R (R Z7604 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z927,(R (R Z4814 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1536 93),Z5527,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),(R (R (R Z6649 u64 64) u108 108) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3080,(R (R Z7816 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z4934 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1845,Z6008,Z1845,Z1845⟩,⟨Z2645,Z6887,Z2645,Z2645⟩⟩,⟨⟨(R Z296 u72 72),Z3759,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1344,(R (R Z5020 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2068,Z6194,Z2068,Z2068⟩,⟨(R Z2839 u103 103),(R (R Z7273 u108 108) u118 118),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R (R Z4747 u8 8) u12 12) u72 72) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1448,Z5386,Z1448,Z1448⟩,⟨Z2248,Z6524,Z2248,Z2248⟩,⟨Z2996,(R Z7705 u108 108),Z2996,Z2996⟩⟩,⟨⟨Z967,(R (R Z4836 u8 8) u72 72),Z967,Z967⟩,⟨(R u93 Z1590 93),Z5636,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),Z6696,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7847 u64 64) u118 118) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1174,(R (R Z4952 u12 12) u76 76),Z1174,Z1174⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6052,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2668,Z6984,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z415 1),Z3806,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,(R (R Z5047 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z6256,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2889 u88 88) u118 118),(R (R (R Z7382 u64 64) u108 108) u128 128),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4770 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z5416,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6562,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3030,Z7742,Z3030,Z3030⟩⟩,⟨⟨Z992,(R (R Z4858 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1735 u33 33),Z5714,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2511 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3353,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1019,(R (R Z4900 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1801,Z5842,Z1801,Z1801⟩,⟨(R u113 Z2558 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3637,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4984 u12 12) u76 76),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1972,Z6108,Z1972,Z1972⟩,⟨Z2743,Z7059,Z2743,Z2743⟩⟩,⟨⟨(R Z508 u76 76),Z3868,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1402,Z5302,Z1402,Z1402⟩,⟨(R Z2188 u108 108),Z6386,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2959,(R Z7546 u108 108),Z2959,Z2959⟩⟩,⟨⟨Z883,(R (R Z4798 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1508 29),Z5474,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),(R Z6612 u118 118),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3054,(R (R Z7793 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1065 u17 17),(R (R Z4918 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3719,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1311,(R (R Z5006 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z2003 39),Z6154,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2815,(R (R Z7169 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z554,(R (R (R (R Z4734 u8 8) u12 12) u72 72) u76 76),Z554,Z554⟩,⟨Z1426,Z5357,Z1426,Z1426⟩,⟨Z2234,Z6438,Z2234,Z2234⟩,⟨Z2984,(R (R Z7613 u108 108) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4819 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1556 29),Z5547,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R Z6656 u118 118),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7824 u108 108) u118 118),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z4939 u12 12) u76 76),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1851,Z6018,Z1851,Z1851⟩,⟨Z2652,(R Z6896 u118 118),Z2652,Z2652⟩⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,⟨Z1348,(R (R Z5026 u12 12) u76 76),Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),Z6210,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u24 Z2844 24),(R (R Z7289 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4752 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1457,Z5397,Z1457,Z1457⟩,⟨Z2259,Z6534,Z2259,Z2259⟩,⟨Z3000,(R Z7715 u108 108),Z3000,Z3000⟩⟩,⟨⟨Z979,(R (R Z4840 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1594 93),Z5653,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),(R (R Z4957 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1917 109),Z6066,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2672,Z6995,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z5053 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2147,Z6272,Z2147,Z2147⟩,⟨Z2893,(R (R Z7396 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4775 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),Z5433,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6570,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3034,(R Z7751 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4863 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1750,Z5734,Z1750,Z1750⟩,⟨Z2522,Z6797,Z2522,Z2522⟩,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,(R (R Z4904 u12 12) u76 76),Z1029,Z1029⟩,⟨(R (R Z1814 u97 97) u103 103),Z5874,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z6842,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3644,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1255 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1976 u118 118),Z6126,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2751,Z7101,Z2751,Z2751⟩⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,⟨Z1409,Z5317,Z1409,Z1409⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨Z2967,(R (R Z7556 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4804 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1528 93),Z5490,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3061,(R (R Z7798 u108 108) u118 118),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6869 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,Z3732,Z282,Z282⟩,⟨Z1323,(R (R Z5010 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u39 Z2033 39),(R (R Z6165 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2822,(R (R Z7214 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z4738 u8 8) u12 12) u72 72) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1437 u12 12),Z5373,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2238 u108 108),(R (R Z6448 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2988,(R (R (R Z7626 u64 64) u118 118) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z936,(R (R Z4824 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1566 29),Z5598,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6668,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R (R Z7831 u64 64) u108 108) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z4943 u12 12) u76 76),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1860,(R (R Z6026 u64 64) u128 128),Z1860,Z1860⟩,⟨Z2660,Z6948,Z2660,Z2660⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨Z1353,(R (R Z5038 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2082 u72 72),Z6222,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,Z7344,Z2852,Z2852⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4756 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1464 u76 76),Z5402,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2268 u12 12),(R Z6544 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3011,(R (R Z7729 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z4847 u8 8) u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5666,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),Z6735,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨(R Z1199 u88 88),(R (R Z4963 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1936,(R Z6076 u108 108),Z1936,Z1936⟩,⟨Z2676,Z7003,Z2676,Z2676⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1383,Z5078,Z1383,Z1383⟩,⟨Z2156,Z6288,Z2156,Z2156⟩,⟨(R u113 Z2928 113),Z7495,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4782 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1494 93),Z5442,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6578,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,(R (R (R Z7762 u64 64) u118 118) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z4867 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1756,Z5757,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6803,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨(R Z1036 u88 88),(R (R Z4909 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R Z6849 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),Z6134,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2792,(R (R Z7136 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,⟨Z1413,Z5326,Z1413,Z1413⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨Z2972,Z7578,Z2972,Z2972⟩⟩,⟨⟨Z922,(R (R Z4810 u8 8) u72 72),Z922,Z922⟩,⟨(R u93 Z1532 93),Z5499,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R (R Z6636 u108 108) u118 118),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3068,(R (R Z7807 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1099 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1835,Z6000,Z1835,Z1835⟩,⟨Z2628,(R (R Z6880 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z292,Z3739,Z292,Z292⟩,⟨Z1336,(R (R Z5015 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2041,Z6172,Z2041,Z2041⟩,⟨Z2835,(R (R Z7256 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R (R Z4742 u8 8) u12 12) u72 72) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1441,Z5379,Z1441,Z1441⟩,⟨Z2243,(R Z6508 u108 108),Z2243,Z2243⟩,⟨Z2992,(R (R Z7696 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R Z958 u17 17),(R (R Z4828 u8 8) u72 72),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1580 93),Z5614,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R Z6680 u118 118),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7839 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1154 24),(R (R Z4948 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1867,Z6032,Z1867,Z1867⟩,⟨Z2664,(R (R Z6958 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3797,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1357,(R (R Z5043 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u109 Z2110 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2861 u64 64),(R (R Z7361 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z714,(R (R Z4765 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1477 29),Z5409,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6554,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3023,(R Z7734 u108 108),Z3023,Z3023⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4852 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1723,Z5695,Z1723,Z1723⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6744,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3211⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3615,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1205 24),(R (R Z4973 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1946,(R Z6084 u118 118),Z1946,Z1946⟩,⟨Z2680,(R (R Z7015 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z492,Z3850,Z492,Z492⟩,⟨Z1388,Z5100,Z1388,Z1388⟩,⟨Z2179,Z6352,Z2179,Z2179⟩,⟨Z2942,(R Z7515 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4786 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1498 93),Z5453,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6592,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,(R Z7769 u108 108),Z3045,Z3045⟩⟩,⟨⟨Z1004,(R (R Z4874 u8 8) u72 72),Z1004,Z1004⟩,⟨(R Z1762 u97 97),Z5776,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2530 49),Z6810,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1009,(R (R Z4888 u8 8) u72 72),Z1009,Z1009⟩,⟨(R Z1789 u33 33),Z5839,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2552 113),Z6829,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3632,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1214 24),(R (R Z4979 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1961,Z6094,Z1961,Z1961⟩,⟨(R Z2731 u118 118),(R (R (R Z7030 u64 64) u118 118) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z505,Z3860,Z505,Z505⟩,⟨Z1394,Z5174,Z1394,Z1394⟩,⟨(R Z2185 u108 108),(R Z6374 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2953,(R (R Z7530 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4794 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1504 29),Z5460,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),(R Z6604 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3050,(R (R (R Z7781 u64 64) u108 108) u128 128),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3427,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),(R (R Z4915 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1824,Z5974,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R Z6856 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3706,Z267,Z267⟩,⟨(R Z1304 u81 81),(R (R Z5002 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1999 39),Z6146,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2804 39),(R Z7154 u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z538,Z3885,Z538,Z538⟩,⟨Z1420,Z5345,Z1420,Z1420⟩,⟨Z2231,(R Z6432 u118 118),Z2231,Z2231⟩,⟨Z2979,Z7606,Z2979,Z2979⟩⟩,⟨⟨Z928,(R (R Z4815 u8 8) u72 72),Z928,Z928⟩,⟨Z1553,Z5528,Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R (R Z6650 u64 64) u108 108) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3082,(R (R Z7817 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z87,Z3495,Z87,Z87⟩,⟨Z1127,(R (R Z4935 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1847,(R Z6012 u118 118),Z1847,Z1847⟩,⟨Z2649,Z6888,Z2649,Z2649⟩⟩,⟨⟨(R Z297 u72 72),Z3760,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1345,(R (R Z5022 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2070,Z6196,Z2070,Z2070⟩,⟨Z2840,(R (R (R Z7277 u64 64) u108 108) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z4748 u8 8) u12 12) u72 72) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1450,Z5387,Z1450,Z1450⟩,⟨Z2250,Z6528,Z2250,Z2250⟩,⟨Z2997,Z7706,Z2997,Z2997⟩⟩,⟨⟨Z968,(R (R Z4837 u8 8) u72 72),Z968,Z968⟩,⟨(R u93 Z1591 93),Z5640,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6700 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7848 u64 64) u118 118) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3555,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,(R (R Z4954 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u45 Z1879 45),Z6058,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2669,(R (R Z6991 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z421 1),Z3811,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1365,(R (R Z5049 u12 12) u76 76),Z1365,Z1365⟩,⟨(R Z2133 u97 97),Z6260,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R Z7383 u118 118),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4771 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),Z5418,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6564,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3031,(R (R Z7747 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z993,(R (R Z4859 u8 8) u72 72),Z993,Z993⟩,⟨(R Z1736 u33 33),Z5715,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2512 113),(R Z6774 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z4901 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1811,Z5848,Z1811,Z1811⟩,⟨(R Z2574 u118 118),Z6839,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3639,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1223 24),(R (R Z4987 u12 12) u76 76),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z1973 u118 118),Z6114,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2748,(R (R Z7067 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R Z509 u76 76),Z3873,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1406,Z5313,Z1406,Z1406⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨Z2962,(R (R Z7547 u108 108) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z894,(R (R Z4799 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1509 29),Z5477,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3055,(R (R Z7795 u64 64) u128 128),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5986,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z6863 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z272,Z3725,Z272,Z272⟩,⟨Z1317,(R (R Z5007 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2030,Z6156,Z2030,Z2030⟩,⟨Z2817,(R (R Z7187 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z555,(R (R (R (R Z4735 u8 8) u12 12) u72 72) u76 76),Z555,Z555⟩,⟨Z1428,Z5360,Z1428,Z1428⟩,⟨Z2235,Z6440,Z2235,Z2235⟩,⟨Z2985,(R (R (R Z7617 u64 64) u108 108) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4821 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1557 29),Z5550,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6658,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3100 u128 128),(R (R (R (R Z7826 u64 64) u108 108) u118 118) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R Z4940 u12 12) u76 76),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1854,Z6020,Z1854,Z1854⟩,⟨Z2653,Z6903,Z2653,Z2653⟩⟩,⟨⟨(R u39 Z320 39),Z3765,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1349,(R (R Z5027 u12 12) u76 76),Z1349,Z1349⟩,⟨(R (R Z2079 u72 72) u103 103),Z6212,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2846,(R (R Z7291 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z671,(R (R Z4753 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1460 u76 76),Z5399,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2263,Z6536,Z2263,Z2263⟩,⟨Z3005,(R Z7716 u108 108),Z3005,Z3005⟩⟩,⟨⟨Z980,(R (R Z4842 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1595 93),Z5654,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2470 80),Z6723,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3581,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),(R (R Z4959 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6068,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2673,(R Z6996 u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z446 65),Z3817,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R (R Z5054 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2150,(R Z6276 u118 118),Z2150,Z2150⟩,⟨(R u49 Z2895 49),(R (R Z7397 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4777 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1491 93),Z5434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6572,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3035,(R (R (R Z7753 u64 64) u108 108) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z997,(R (R Z4864 u8 8) u72 72),Z997,Z997⟩,⟨Z1751,Z5740,Z1751,Z1751⟩,⟨(R u49 Z2523 49),(R Z6799 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R (R Z4905 u12 12) u76 76),Z1030,Z1030⟩,⟨(R Z1815 u97 97),Z5938,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2578 49),(R Z6843 u118 118),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1978 39),Z6128,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2754,(R (R Z7106 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z524,Z3877,Z524,Z524⟩,⟨Z1410,Z5318,Z1410,Z1410⟩,⟨Z2199,Z6408,Z2199,Z2199⟩,⟨Z2968,(R (R (R Z7560 u64 64) u118 118) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4806 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1529 93),Z5492,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3062,(R (R (R Z7802 u64 64) u108 108) u128 128),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5994,Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z3733,Z283,Z283⟩,⟨Z1327,(R (R Z5011 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u39 Z2035 39),(R (R Z6166 u64 64) u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2828,(R (R Z7226 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R (R Z4739 u8 8) u12 12) u72 72) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1438 u12 12),Z5375,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2239 u108 108),Z6494,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2989,(R (R Z7629 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z941,(R (R Z4825 u8 8) u72 72),Z941,Z941⟩,⟨(R u29 Z1567 29),Z5604,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R (R Z7832 u64 64) u108 108) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R (R Z4945 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1863,(R (R Z6027 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2661,Z6949,Z2661,Z2661⟩⟩,⟨⟨(R Z347 u72 72),Z3793,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1354,(R (R Z5039 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨(R u24 Z2853 24),(R Z7346 u108 108),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z696,(R (R Z4758 u8 8) u72 72),Z696,Z696⟩,⟨(R Z1465 u76 76),Z5404,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,Z7730,Z3012,Z3012⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z4848 u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u80 Z1638 80),Z5668,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2495 49),(R Z6741 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3591,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1200,(R (R Z4964 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨Z2677,(R Z7004 u118 118),Z2677,Z2677⟩⟩,⟨⟨Z478,Z3843,Z478,Z478⟩,⟨Z1384,Z5084,Z1384,Z1384⟩,⟨Z2159,(R (R Z6290 u64 64) u128 128),Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R Z7496 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z768,(R (R Z4783 u8 8) u72 72),Z768,Z768⟩,⟨(R u93 Z1495 93),Z5443,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6580,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,(R (R Z7765 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4869 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1759 u97 97),Z5768,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2527 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3413,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),(R (R Z4910 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1820,Z5960,Z1820,Z1820⟩,⟨(R u49 Z2588 49),Z6850,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3679,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),Z6136,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2795 39),(R Z7138 u108 108),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z533 u12 12),Z3881,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1414,Z5328,Z1414,Z1414⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,⟨Z2973,Z7582,Z2973,Z2973⟩⟩,⟨⟨Z923,(R (R Z4811 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),(R Z6640 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3072,(R Z7808 u118 118),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1107 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1836,(R Z6002 u108 108),Z1836,Z1836⟩,⟨Z2634,(R (R Z6882 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨Z293,Z3741,Z293,Z293⟩,⟨Z1341,(R (R Z5017 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2044,Z6182,Z2044,Z2044⟩,⟨(R Z2836 u103 103),(R (R Z7264 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z564,(R (R (R (R Z4744 u8 8) u12 12) u72 72) u76 76),Z564,Z564⟩,⟨Z1443,Z5380,Z1443,Z1443⟩,⟨Z2244,Z6512,Z2244,Z2244⟩,⟨Z2993,(R Z7698 u108 108),Z2993,Z2993⟩⟩,⟨⟨(R Z959 u17 17),(R (R Z4831 u8 8) u72 72),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1581 93),Z5621,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7841 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1155 24),(R (R Z4949 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1868 u108 108),Z6034,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2665,Z6962,Z2665,Z2665⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3799,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,(R (R Z5044 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z6238,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2872,(R (R Z7369 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z715,(R (R Z4766 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1483 29),Z5412,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3026,Z7735,Z3026,Z3026⟩⟩,⟨⟨Z989,(R (R Z4855 u8 8) u72 72),Z989,Z989⟩,⟨Z1729,Z5708,Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6745,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3616,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u24 Z1206 24),(R (R Z4975 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1948,Z6086,Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z7016 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,Z3852,Z495,Z495⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨Z2180,Z6358,Z2180,Z2180⟩,⟨Z2946,Z7516,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4787 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1499 93),Z5454,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6596,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3046,Z7770,Z3046,Z3046⟩⟩,⟨⟨Z1005,(R (R Z4875 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1763 u97 97),Z5777,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2531 49),(R Z6811 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1017,(R (R Z4898 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1799,Z5840,Z1799,Z1799⟩,⟨(R u113 Z2556 113),(R Z6832 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3633,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1216 24),(R (R Z4980 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1963,(R (R Z6098 u64 64) u128 128),Z1963,Z1963⟩,⟨Z2736,(R (R Z7035 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z506 u76 76),Z3861,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1395,Z5176,Z1395,Z1395⟩,⟨(R Z2186 u108 108),Z6378,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2956,(R (R Z7538 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4795 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5464,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6606,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3051,(R (R Z7786 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R (R Z4916 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1825,Z5976,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6857,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3715,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1307,(R (R Z5003 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z2001 39),Z6148,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2805,(R (R (R Z7157 u64 64) u108 108) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z550,Z3886,Z550,Z550⟩,⟨Z1422,Z5348,Z1422,Z1422⟩,⟨Z2232,Z6434,Z2232,Z2232⟩,⟨Z2982,(R (R Z7611 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z929,(R (R Z4816 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 Z1554 29),Z5529,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z6651 u64 64) u108 108) u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3087,(R (R Z7818 u108 108) u118 118),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z88,Z88⟩,⟨Z1138,(R (R Z4936 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1848,Z6014,Z1848,Z1848⟩,⟨Z2650,Z6892,Z2650,Z2650⟩⟩,⟨⟨Z298,Z3762,Z298,Z298⟩,⟨Z1346,(R (R Z5023 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2073,Z6200,Z2073,Z2073⟩,⟨Z2841,(R Z7278 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z4749 u8 8) u12 12) u72 72) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1452,Z5388,Z1452,Z1452⟩,⟨Z2253,(R (R Z6530 u64 64) u128 128),Z2253,Z2253⟩,⟨Z2998,(R (R Z7711 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z969,(R (R Z4838 u8 8) u72 72),Z969,Z969⟩,⟨(R u93 Z1592 93),Z5643,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6704,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3158,(R (R Z7850 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,(R (R Z4955 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u109 Z1905 109),Z6062,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,Z6992,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z5051 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7387 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4772 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),Z5422,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3032,(R Z7748 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4861 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1737 u33 33),Z5716,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2515 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,(R (R Z4902 u8 8) u72 72),Z1024,Z1024⟩,⟨(R (R Z1812 u97 97) u103 103),Z5856,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2575,Z6840,Z2575,Z2575⟩⟩,⟨⟨Z194,Z3641,Z194,Z194⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z4988 u12 12) u76 76),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z1974 u118 118),Z6118,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2749,Z7082,Z2749,Z2749⟩⟩,⟨⟨Z510,Z3874,Z510,Z510⟩,⟨Z1407,Z5314,Z1407,Z1407⟩,⟨Z2193,(R (R Z6398 u64 64) u128 128),Z2193,Z2193⟩,⟨Z2964,(R (R (R Z7551 u64 64) u108 108) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R Z905 u17 17),(R (R Z4802 u8 8) u72 72),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1510 29),Z5479,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6620,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3056,(R (R Z7796 u64 64) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z5988,Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R (R Z6864 u108 108) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3726,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1321,(R (R Z5008 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u39 Z2031 39),Z6160,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2818,Z7204,Z2818,Z2818⟩⟩,⟨⟨Z556,(R (R (R (R Z4736 u8 8) u12 12) u72 72) u76 76),Z556,Z556⟩,⟨Z1431,Z5363,Z1431,Z1431⟩,⟨(R Z2236 u108 108),Z6444,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2986,(R Z7618 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4822 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1564 29),Z5555,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6660,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R (R Z7829 u64 64) u108 108) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z4941 u12 12) u76 76),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1856,Z6024,Z1856,Z1856⟩,⟨Z2654,Z6908,Z2654,Z2654⟩⟩,⟨⟨(R Z321 u8 8),Z3767,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1350,(R (R Z5028 u12 12) u76 76),Z1350,Z1350⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6216 u118 118),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u24 Z2847 24),(R (R Z7319 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4754 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1462 u76 76),Z5400,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2265 u12 12),Z6538,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3006,(R (R (R Z7717 u64 64) u108 108) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z981,(R (R Z4845 u8 8) u72 72),Z981,Z981⟩,⟨Z1606,Z5660,Z1606,Z1606⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6730 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R (R Z4960 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨Z2674,(R (R Z7000 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,(R (R Z5055 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2151,Z6280,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7490,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4780 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1492 93),Z5439,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z6574 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,(R Z7754 u118 118),Z3037,Z3037⟩⟩,⟨⟨Z998,(R (R Z4865 u8 8) u72 72),Z998,Z998⟩,⟨Z1752,Z5743,Z1752,Z1752⟩,⟨(R u49 Z2524 49),Z6800,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R (R Z4906 u12 12) u76 76),Z1031,Z1031⟩,⟨(R (R Z1817 u97 97) u103 103),Z5954,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1278 u17 17),(R (R Z4993 u12 12) u76 76),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u39 Z1983 39),Z6130,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2757,(R (R Z7127 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,⟨Z1411,Z5323,Z1411,Z1411⟩,⟨Z2205,Z6410,Z2205,Z2205⟩,⟨Z2969,(R (R Z7563 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨Z920,(R (R Z4808 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1530 93),Z5496,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),(R Z6630 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3066,(R Z7803 u118 118),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u81 81),(R (R Z4926 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1833,Z5996,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z6875 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z3735,Z290,Z290⟩,⟨Z1330,(R (R Z5012 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u39 Z2036 39),(R (R Z6167 u64 64) u128 128),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2831,(R (R Z7247 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R (R Z4740 u8 8) u12 12) u72 72) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1439 u12 12),Z5376,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R Z2240 u108 108),Z6496,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,(R (R Z7631 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z953,(R (R Z4826 u8 8) u72 72),Z953,Z953⟩,⟨(R u29 Z1568 29),Z5611,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3105,(R Z7834 u118 118),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1149 24),(R (R Z4946 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1865 u108 108),(R (R Z6028 u64 64) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,(R Z6952 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3794,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1355,(R (R Z5040 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z6228,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2856 24),Z7351,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4761 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1473 29),Z5405,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z6548,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3017,(R (R Z7731 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z4849 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5669,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2496 49),Z6742,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3613,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1202 24),(R (R Z4965 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1940,Z6080,Z1940,Z1940⟩,⟨Z2678,(R (R Z7008 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R Z483 u12 12),Z3847,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1385,Z5092,Z1385,Z1385⟩,⟨Z2170,(R (R Z6292 u64 64) u128 128),Z2170,Z2170⟩,⟨(R u113 Z2934 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,(R (R Z4784 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1496 93),Z5444,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R Z6584 u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,(R (R Z7767 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4872 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1760 u97 97),Z5770,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2528 49),Z6807,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3417,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R (R Z4911 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1821,Z5962,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R Z6851 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z3680,Z244,Z244⟩,⟨(R u93 Z1292 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1993 39),Z6138,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2796,(R (R Z7144 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z535 u12 12),Z3882,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1415,Z5330,Z1415,Z1415⟩,⟨Z2212,(R Z6424 u108 108),Z2212,Z2212⟩,⟨Z2975,(R (R Z7587 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z924,(R (R Z4812 u8 8) u72 72),Z924,Z924⟩,⟨(R u93 Z1534 93),Z5522,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z6644 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3075 u64 64),(R (R (R Z7811 u64 64) u118 118) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1108 24),(R (R Z4931 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1837,(R Z6004 u108 108),Z1837,Z1837⟩,⟨Z2642,(R (R Z6883 u64 64) u128 128),Z2642,Z2642⟩⟩,⟨⟨(R Z294 u72 72),Z3756,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1342,(R (R Z5018 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2047,Z6184,Z2047,Z2047⟩,⟨(R Z2837 u103 103),(R Z7265 u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z4745 u8 8) u12 12) u72 72) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1444,Z5381,Z1444,Z1444⟩,⟨Z2245,(R Z6516 u118 118),Z2245,Z2245⟩,⟨Z2994,Z7703,Z2994,Z2994⟩⟩,⟨⟨(R Z960 u17 17),(R (R Z4834 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1582 93),Z5634,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2433 u103 103),(R (R (R Z6688 u64 64) u118 118) u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7842 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1158 24),(R (R Z4950 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1869 u108 108),Z6046,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2666,(R Z6966 u118 118),Z2666,Z2666⟩⟩,⟨⟨(R Z352 u103 103),Z3800,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1359,(R (R Z5045 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z6244,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z7376 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z722,(R (R Z4767 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1484 93),Z5413,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6558,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,(R (R Z7740 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4856 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1730,Z5710,Z1730,Z1730⟩,⟨(R u113 Z2507 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3618,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u24 Z1208 24),(R (R Z4976 u12 12) u76 76),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1951,Z6088,Z1951,Z1951⟩,⟨Z2705,(R (R Z7017 u108 108) u118 118),Z2705,Z2705⟩⟩,⟨⟨Z502,Z3854,Z502,Z502⟩,⟨Z1390,Z5138,Z1390,Z1390⟩,⟨Z2182,Z6362,Z2182,Z2182⟩,⟨Z2947,Z7519,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4788 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1501 29),Z5455,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),(R (R Z6598 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3047,(R (R Z7775 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z4885 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1765,Z5778,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6812,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34204 ok34204)
