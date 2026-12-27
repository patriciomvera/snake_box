import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s28967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678351523) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 136350985945208) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1144052852273938528) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466033208) (lf 1152999579059339272) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1122313) (lf 116553870327875) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 136351120195704) (lf 16711622837) (lf 16711622837)) (node (lf 6510338079) (lf 1130485979371716622) (lf 6510338079) (lf 6510338079)) (node (lf 3293449) (lf 936839992964333604) (lf 3293449) (lf 3293449))) (node (node (lf 14295670933) (lf 117659421818908) (lf 14295670933) (lf 14295670933)) (node (lf 97926090784102505085681668) (lf 1135006073821823028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 90170356072484) (lf 7449927719) (lf 7449927719)) (node (lf 3490125) (lf 134154378182744) (lf 3490125) (lf 3490125))) (node (node (lf 8412526040113556504708) (lf 117659287601182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 1062958374113345606) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 116561319460899))) (node (node (node (lf 1204363) (lf 116561320181844) (lf 1204363) (lf 1204363)) (node (lf 93091568025196665124454420) (lf 963869287578779700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917328870719638) (lf 882790748243132424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 140746615881736) (lf 2089211) (lf 2089211))) (node (node (lf 7453250302387237781643) (lf 1117010368419266646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056381) (lf 954863188104085558) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 1130534357884059662) (lf 827459) (lf 827459)) (node (lf 3408159) (lf 882796792335859750) (lf 3408159) (lf 3408159))) (node (node (lf 963870385950048390) (lf 100062001020956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 56630151012359) (lf 963882482120966220) (lf 56630151012359) (lf 56630151012359)) (node (lf 128108608430249) (lf 137999850078246) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375457) (lf 140753863868504) (lf 3375457) (lf 3375457))) (node (node (lf 8486322021408760414342) (lf 900818886352863262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323533) (lf 9150548930943806783542) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 138004682899566) (lf 66528305913909) (lf 66528305913909)) (lf 5235040284))) (node (node (node (lf 9463472261) (lf 136352529498232) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508503) (lf 954875282463555660) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 85221278924808) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 1071933684510818316) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5301723143) (lf 116553869934620) (lf 5301723143) (lf 5301723143)) (node (lf 2072765) (lf 1117004869317623884) (lf 2072765) (lf 2072765)) (node (lf 1925283) (lf 138002669142036) (lf 1925283) (lf 1925283)) (node (lf 3375413) (lf 140751448506424) (lf 3375413) (lf 3375413))) (node (node (lf 10478020865789331144716) (lf 139646433083420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 40136939708425) (lf 1117010367009980502) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1130531062167699512) (lf 16040943787) (lf 16040943787)) (lf 3285391)) (node (node (lf 1044936279962468488) (lf 954875276826345502) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027423944) (lf 9298113888429124780108) (lf 14027423944) (lf 14027423944)) (node (lf 136905641205941) (lf 10402840664) (lf 136905641205941) (lf 136905641205941)) (lf 13087653918))) (node (node (node (lf 2617368583) (lf 1144014369366499382) (lf 2617368583) (lf 2617368583)) (node (lf 171527639580724) (lf 1135024765116842070) (lf 171527639580724) (lf 171527639580724)) (node (lf 6510321741) (lf 114359612309516) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 140747018534926) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 11678351388) (lf 12013707411) (lf 12013707411)) (node (lf 2105529) (lf 1135024765385277526) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 114359612391446) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 107760059088964) (lf 3195205) (lf 3195205))) (node (node (lf 1315079680977813508) (lf 11678318622) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 128107132035269) (lf 9371846808334429126708) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 1062957274601717828) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3219847)) (node (node (lf 1062944631225090188) (lf 1135024762163740702) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133264076869) (lf 1144050653250650190) (lf 51133264076869) (lf 51133264076869)) (node (lf 69826975260727) (lf 129752774918252) (lf 69826975260727) (lf 69826975260727)) (lf 13087654056)))) (node (node (node (node (lf 548871) (lf 100067101294627) (lf 548871) (lf 548871)) (node (lf 16308920467) (lf 100067236446262) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1130480481410842632) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641238713) (lf 7305793433487435923464) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11342520453) (lf 136347495546947) (lf 11342520453) (lf 11342520453)) (node (lf 16711622825) (lf 900818893063913524) (lf 16711622825) (lf 16711622825)) (node (lf 8523604047) (lf 828747553117241358) (lf 8523604047) (lf 8523604047)) (node (lf 3195157) (lf 1153029267752779812) (lf 3195157) (lf 3195157))) (node (node (lf 47830836371475) (lf 139649654702108) (lf 47830836371475) (lf 47830836371475)) (node (lf 125907840344261) (lf 100067235708982) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 1062939682415673380) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 1071984268622545000) (lf 3539285) (lf 3539285))) (node (node (lf 1324114368157466630) (lf 139649520484382) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12249052438445024641036) (lf 7896125297933001785398) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 893033) (lf 1098987171132375110) (lf 893033) (lf 893033)) (lf 13087604764))) (node (node (node (lf 7158066364012550996100) (lf 136350985904248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973625493) (lf 954863187835650102) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 114359612276744) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347548) (lf 1152999579327774732) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5167620109) (lf 136352529055840) (lf 5167620109) (lf 5167620109)) (node (lf 2056383) (lf 1135007173199233078) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 140754333843470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 114360350326822) (lf 3522847) (lf 3522847))) (node (node (lf 1237129) (lf 954873077803057180) (lf 1237129) (lf 1237129)) (node (lf 98531217821735768159698950) (lf 1144026467216113740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835670185) (lf 1130534359494672422) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490145) (lf 140753327013996) (lf 3490145) (lf 3490145))) (node (node (lf 128104447402149) (lf 98962489376798) (lf 128104447402149) (lf 128104447402149)) (node (lf 8117504253868195217548) (lf 1144014369366736950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 112434676557187077582389300) (lf 16846028918) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 117653516083228))) (node (node (node (lf 10000375941) (lf 139651064381566) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730988573316399126) (lf 1135019267558703180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 141304358887647) (lf 936831195394785294) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 9597698182) (lf 138546786844700) (lf 9597698182) (lf 9597698182)) (node (lf 4228309023) (lf 117659287601230) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 1062934734143586324) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 8560181070686570725444) (lf 3359031) (lf 3359031))) (node (node (lf 10551960965571011592206) (lf 1144030862041055260) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333745221) (lf 138550143058016) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478797) (lf 1098979474550980664) (lf 68726792478797) (lf 68726792478797)) (lf 3277173)) (node (node (lf 11745468587) (lf 1135019264605519902) (lf 11745468587) (lf 11745468587)) (node (lf 14027423944) (lf 9298122895628379537484) (lf 14027423944) (lf 14027423944)) (node (lf 139104664330421) (lf 1062977065811017832) (lf 139104664330421) (lf 139104664330421)) (lf 13086867486))) (node (node (node (lf 4765048839) (lf 963880284506996808) (lf 4765048839) (lf 4765048839)) (node (lf 12416639157) (lf 139649252048992) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 1130531059214909452) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1153029266679037972) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 112161729380380) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 139649520484448) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1062934734277804054) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 114362497564742) (lf 3162439) (lf 3162439))) (node (node (lf 10773348927598900822020) (lf 117659019165726) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249747652) (lf 1135006070466002996) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1130537660042870852) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 131403384971431) (lf 139646433230878) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 9371909876321398472788) (lf 64327135043605) (lf 64327135043605)) (node (lf 113038991888536552793096246) (lf 130852286546030) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 112163273637964)))) (node (node (node (node (lf 1138821) (lf 112161729380387) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 117659422490710) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1130484879457419272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200461496) (lf 936857583271591944) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1138699) (lf 139646433083459) (lf 1138699) (lf 1138699)) (node (lf 1007677) (lf 963869287847215156) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348696) (lf 891797947900542990) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326231) (lf 1044949473765949476) (lf 3326231) (lf 3326231))) (node (node (lf 10256777044238822162438) (lf 954862082686615580) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7822338331541218279556) (lf 1116992774823936054) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 137999716106276) (lf 16040911015) (lf 16040911015)) (node (lf 3211609) (lf 1071986467645800556) (lf 3211609) (lf 3211609))) (node (node (lf 96218610196615) (lf 11677581342) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082885) (lf 100062001217590) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662515) (lf 140754334302278) (lf 16443662515) (lf 16443662515)) (lf 11677229084))) (node (node (node (lf 2483101701) (lf 139649520484387) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 1135007172930797622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 1044920334828765192) (lf 66526963769429) (lf 66526963769429)) (node (lf 114852565098911132447113276) (lf 936839991353720844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 112159649513604) (lf 1144050653250650179) (lf 112159649513604) (lf 112159649513604)) (node (lf 1400987) (lf 954873083708735560) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1130493676355878932) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 936857586492817464) (lf 3309861) (lf 3309861))) (node (node (lf 1515669) (lf 963882476215304220) (lf 1515669) (lf 1515669)) (node (lf 1035945575462789314) (lf 136351119769678) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9150634525732254580904) (lf 140754334040102) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195235)) (node (node (lf 101716168319113) (lf 918834384642424862) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898083468) (lf 9150548940839411433544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905641320629) (lf 127553751547992) (lf 136905641320629) (lf 136905641320629)) (lf 136347495456796))) (node (node (node (lf 13221666949) (lf 107214464090164) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 136350717116494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 738675560435449868) (lf 1826971) (lf 1826971)) (node (lf 9445881521099197104318) (lf 882783598196326414) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95667109314694) (lf 100066832859164) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564847) (lf 139649520484430) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 137998642364436) (lf 7047258149) (lf 7047258149)) (node (lf 3277113) (lf 1062963874422947908) (lf 3277113) (lf 3277113))) (node (node (lf 319523) (lf 1144031961552699420) (lf 319523) (lf 319523)) (node (lf 12101532535098123534404) (lf 1144052855495180412) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 139104127639725) (lf 891820488761327684) (lf 139104127639725) (lf 139104127639725)) (lf 3252619)) (node (node (lf 15772016811) (lf 6443089950) (lf 15772016811) (lf 15772016811)) (node (lf 16309199059) (lf 1144026463994642508) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618382004) (lf 1130537662458789992) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 13087014942))) (node (node (node (lf 13355786375) (lf 1144024264971190339) (lf 13355786375) (lf 13355786375)) (node (lf 12416639145) (lf 98967724851252) (lf 12416639145) (lf 12416639145)) (node (lf 14832804045) (lf 1098963530625744908) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 936838892513165334) (lf 3416479) (lf 3416479))) (node (node (lf 46732801187861) (lf 11543511068) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630403) (lf 819754099905314868) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 85222218448918) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 114362497810502) (lf 3342663) (lf 3342663))) (node (node (lf 99517145063557) (lf 139649252048926) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044949476249731208) (lf 9150548929844295155764) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735119) (lf 140750642700356) (lf 8523735119) (lf 8523735119)) (lf 3359103)) (node (node (lf 1071961176664260774) (lf 11678351528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 9372081013107238862932) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393785) (lf 140754334679156) (lf 66528440393785) (lf 66528440393785)) (lf 11275624544)))) (node (node (node (node (lf 1138823) (lf 13087637582) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 139649655046270) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 747682759421771784) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 1044949471886901256) (lf 2056315) (lf 2056315))) (node (node (lf 9597722763) (lf 1117009263874179139) (lf 9597722763) (lf 9597722763)) (node (lf 1564861) (lf 1144013272942362676) (lf 1564861) (lf 1564861)) (node (lf 193520556818520) (lf 1044920335231418382) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473693) (lf 114360216109092) (lf 3473693) (lf 3473693))) (node (node (lf 14429642887) (lf 1135006070465789980) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 963880283097710664) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 891803996086911014) (lf 8121032777) (lf 8121032777)) (node (lf 3359067) (lf 130855843315822) (lf 3359067) (lf 3359067))) (node (node (lf 100617059360903) (lf 136351119769630) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306155323589) (lf 9150539923744552026166) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329415253) (lf 138004280246376) (lf 68727329415253) (lf 68727329415253)) (lf 107214463729692))) (node (node (node (lf 4630618117) (lf 13087653966) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424645268) (lf 109962437853256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 1071941932593037320) (lf 761939) (lf 761939)) (node (lf 9445872513900345131196) (lf 114358605250572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 112161729912964) (lf 11677188124) (lf 112161729912964) (lf 112161729912964)) (node (lf 8389107765) (lf 112161729396812) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 1130511268542185492) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 1062963873617641528) (lf 3260711) (lf 3260711))) (node (node (lf 237595) (lf 117653516173340) (lf 237595) (lf 237595)) (node (lf 1035945575395639430) (lf 1117009267498352724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 114361558589496) (lf 7315742795) (lf 7315742795)) (lf 3211625)) (node (node (lf 828755251310133384) (lf 1135007169977434142) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197523471) (lf 9298276015816687157320) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028069) (lf 130852286480472) (lf 139104933028069) (lf 139104933028069)) (lf 139646432993308))) (node (node (node (lf 1543577607) (lf 900827140072210486) (lf 1543577607) (lf 1543577607)) (node (lf 855785096552431766) (lf 1135023665605214292) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 2056395) (lf 882790748511567884) (lf 2056395) (lf 2056395)) (node (lf 17249067257) (lf 1098992667818098702) (lf 17249067257) (lf 17249067257))) (node (node (lf 106505) (lf 11275075612) (lf 106505) (lf 106505)) (node (lf 17114325167) (lf 1135023665873649748) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 140751448604740) (lf 3522875) (lf 3522875))) (node (node (lf 1368227) (lf 1135043453861691420) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 9297978767246163886132) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 107762542116932) (lf 130307497500845) (lf 130307497500845)) (lf 3424633)) (node (node (lf 130304812884133) (lf 1135023662652096542) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309182611) (lf 1117009263874179150) (lf 16309182611) (lf 16309182611)) (node (lf 69827109511255) (lf 1071986464089030764) (lf 69827109511255) (lf 69827109511255)) (lf 139646432993310))) (node (node (node (lf 11208417415) (lf 112161125564492) (lf 11208417415) (lf 11208417415)) (node (lf 136901614297257) (lf 11678351438) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 140747891376140) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 1153030366324899862) (lf 3383707) (lf 3383707))) (node (node (lf 12147925139) (lf 98967723868188) (lf 12147925139) (lf 12147925139)) (node (lf 46734412161093) (lf 954862088726675508) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 882795697320525860) (lf 7047274567) (lf 7047274567)) (node (lf 3342667) (lf 1062958371630317638) (lf 3342667) (lf 3342667))) (node (node (lf 125906229502117) (lf 109962706092062) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 1144013269855109172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144045712696983726) (lf 108862053744710) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3473791)) (node (node (lf 8781505959233624260750) (lf 11544100942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 9372062999808240975958) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077785) (lf 630578720528236552) (lf 66528306077785) (lf 66528306077785)) (lf 138549740724348))))) (node (node (node (node (node (lf 155653) (lf 13087654060) (lf 155653) (lf 155653)) (node (lf 16308936883) (lf 138550009200764) (lf 16308936883) (lf 16308936883)) (node (lf 52232775721031) (lf 9372081032898448162936) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 936838891573641224) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1188989884648439812) (lf 116561319460942) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416622761) (lf 138550143451260) (lf 12416622761) (lf 12416622761)) (node (lf 6376054863) (lf 738675560569667598) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 936849888569131044) (lf 3326217) (lf 3326217))) (node (node (lf 954862087049461892) (lf 11677728796) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681079912863791333380) (lf 1144013273076580404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 137999715860516) (lf 7986798663) (lf 7986798663)) (node (lf 3359055) (lf 13959610456) (lf 3359055) (lf 3359055))) (node (node (lf 1368103) (lf 11543511070) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 900819987475267638) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976937) (lf 1130533262130511942) (lf 7449976937) (lf 7449976937)) (lf 4496539676))) (node (node (node (lf 1335435) (lf 117659287601187) (lf 1335435) (lf 1335435)) (node (lf 99517816152213) (lf 98967321575476) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1130511267736879112) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 1062924286769856520) (lf 2056435) (lf 2056435))) (node (node (lf 1155085) (lf 1135024766928781398) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 963870387358842934) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 85221681577998) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 1153029267886997542) (lf 3440927) (lf 3440927))) (node (node (lf 1237141) (lf 1116992771199516700) (lf 1237141) (lf 1237141)) (node (lf 98531217821735768226848834) (lf 112161863761996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 1130531060959739942) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408225) (lf 1062977063327989864) (lf 3408225) (lf 3408225))) (node (node (lf 8486322024707295297670) (lf 918833285130780702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 9298122883533751631926) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329300533) (lf 134154378502260) (lf 68727329300533) (lf 68727329300533)) (lf 13086867484))) (node (node (node (lf 10000343173) (lf 138550143377532) (lf 10000343173) (lf 10000343173)) (node (lf 65424633258007) (lf 963882481718313036) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 137997837058056) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 140746884317196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5301854223) (lf 117653515780124) (lf 5301854223) (lf 5301854223)) (node (lf 12685058221) (lf 1135019267827138636) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 85222083985428) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 1062950675048923192) (lf 3391797) (lf 3391797))) (node (node (lf 10478164980977407000588) (lf 116554675683356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745223) (lf 1135024765519495254) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 1062950677531951160) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457393)) (node (node (lf 1044936279962452104) (lf 963882476215304222) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027423944) (lf 9371900864724097204300) (lf 14027423944) (lf 14027423944)) (node (lf 136905641074869) (lf 16845291608) (lf 136905641074869) (lf 136905641074869)) (lf 109964249595934))) (node (node (node (lf 4764852231) (lf 1144021519950659638) (lf 4764852231) (lf 4764852231)) (node (lf 1405189058262908980) (lf 1144031964371599446) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389402717) (lf 85221547114508) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 1062927585304739854) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 98967589650460) (lf 12013723795) (lf 12013723795)) (node (lf 140750240579768) (lf 1144031964640034902) (lf 140750240579768) (lf 140750240579768)) (node (lf 15638241477) (lf 85222218203158) (lf 15638241477) (lf 15638241477)) (node (lf 3260741) (lf 140750642413636) (lf 3260741) (lf 3260741))) (node (node (lf 1315106070263537698) (lf 100066832859166) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 114912455598217) (lf 9298077846437966217268) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930401964) (lf 1130533261996294212) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3375485)) (node (node (lf 1062952877763674252) (lf 1144031961552699422) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 1144052852273938510) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975162455) (lf 138004547944556) (lf 69826975162455) (lf 69826975162455)) (lf 100066833752118)))) (node (node (node (node (lf 548883) (lf 107214598930486) (lf 548883) (lf 548883)) (node (lf 8929043885775664726162) (lf 109962841096264) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 698136016694919176) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 936856483759947784) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13490004101) (lf 136352529055822) (lf 13490004101) (lf 13490004101)) (node (lf 2039993) (lf 918833291573428276) (lf 2039993) (lf 2039993)) (node (lf 6375989279) (lf 1130504671069667342) (lf 6375989279) (lf 6375989279)) (node (lf 3277077) (lf 936857585150640164) (lf 3277077) (lf 3277077))) (node (node (lf 30238650327047) (lf 819754091852234780) (lf 30238650327047) (lf 30238650327047)) (node (lf 125908377247941) (lf 954863188238303286) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 1071946881670430756) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 1099005866386817128) (lf 3359063) (lf 3359063))) (node (node (lf 10847144912192639614982) (lf 98967723868190) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124496039062568972) (lf 918834385984782390) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 202317522370664) (lf 1130537660177088582) (lf 202317522370664) (lf 202317522370664)) (lf 11544059932))) (node (node (node (lf 1089541) (lf 136352529481848) (lf 1089541) (lf 1089541)) (node (lf 134702591025317) (lf 963870387090407478) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 138002669043720) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675347516) (lf 936830095748923404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 112711552835723) (lf 138549404860512) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466539) (lf 1144014372453990454) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 698140415546802196) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 1062940779444273190) (lf 3178789) (lf 3178789))) (node (node (lf 1515671) (lf 1117002666804314140) (lf 1515671) (lf 1515671)) (node (lf 127008023060679) (lf 116559910174798) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 1130537658029604902) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795)) (node (node (lf 101716168335497) (lf 1116991671687872542) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707800064226900869260) (lf 9298276005921082507318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 112434528969722038816768052) (lf 17181573275) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 117660831105052))) (node (node (node (lf 11074117765) (lf 900827139937992756) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 1144026466813460556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 1153061709118554334) (lf 936838891976294414) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 95667109314694) (lf 139646432690204) (lf 95667109314694) (lf 95667109314694)) (node (lf 8523341879) (lf 11543511118) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 1130533258775068692) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 1153030369411907652) (lf 3424567) (lf 3424567))) (node (node (lf 10551960982613777399830) (lf 117654187327516) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933166948361) (lf 139649654702176) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389501029) (lf 1130537659237564472) (lf 8389501029) (lf 8389501029)) (lf 3309941)) (node (node (lf 11611234443) (lf 1144026463994478622) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 9371909871923351961676) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 1130533264412213352) (lf 134705544077493) (lf 134705544077493)) (lf 116553870237726))) (node (node (node (lf 9597689991) (lf 109964249792584) (lf 9597689991) (lf 9597689991)) (node (lf 101717107974313) (lf 1135043456814514296) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 1062934733606715404) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 1153030366190682132) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465171) (lf 11543363612) (lf 29139004465171) (lf 29139004465171)) (node (lf 614467) (lf 1135043457082949752) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130534358420930582) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 1044949476047650886) (lf 3211591) (lf 3211591))) (node (node (lf 99517413531813) (lf 11275075614) (lf 99517413531813) (lf 99517413531813)) (node (lf 936859236700815496) (lf 1144013269854961716) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735147) (lf 107762542362692) (lf 8523735147) (lf 8523735147)) (lf 3473789)) (node (node (lf 131403384938639) (lf 1135043453861691422) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 1135023662652194900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 138004682162286) (lf 2039929) (lf 2039929)) (lf 116559507521571)))) (node (node (node (node (lf 1204357) (lf 112161730093132) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 11678318688) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 698140414741495816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905574121656) (lf 891787498916200456) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1006739467) (lf 963886874261880899) (lf 1006739467) (lf 1006739467)) (node (lf 516123) (lf 98967590010932) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 1130512367651176462) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 1062963872275464228) (lf 3375389) (lf 3375389))) (node (node (lf 12282159251) (lf 963869282075574300) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 1135007173333450806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 140754334023716) (lf 15503777959) (lf 15503777959)) (node (lf 3277145) (lf 1099008065410072684) (lf 3277145) (lf 3277145))) (node (node (lf 127005338443943) (lf 116559910174750) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082829) (lf 1116992771199713334) (lf 114912724082829) (lf 114912724082829)) (node (lf 16309182643) (lf 13959913560) (lf 16309182643) (lf 16309182643)) (lf 11678277660))) (node (node (node (lf 4630585349) (lf 139649520484419) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 1144014372185554998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769417) (lf 1130531058946473992) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224719085) (lf 936849886958518284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 918828891447050372) (lf 1144050657881211000) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056363) (lf 1117002670294368328) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 1153030368606601272) (lf 3326245) (lf 3326245))) (node (node (lf 12416360585) (lf 1117004865827602460) (lf 12416360585) (lf 12416360585)) (node (lf 963880284776317062) (lf 138550143057998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129196200) (lf 882806692436803640) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3228003)) (node (node (lf 128105521160357) (lf 963870381587218462) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556295) (lf 9298122893429356281928) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 138004279394392) (lf 139104664576213) (lf 139104664576213)) (lf 136352529055772))) (node (node (node (lf 13221798021) (lf 1116991674574110772) (lf 13221798021) (lf 13221798021)) (node (lf 855785096552530086) (lf 139649252048974) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728715) (lf 747682759690207244) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 114358739468302) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1006739465) (lf 112161460944924) (lf 1006739465) (lf 1006739465)) (node (lf 2089151) (lf 963886880033259604) (lf 2089151) (lf 2089151)) (node (lf 7852630117) (lf 140747421474836) (lf 7852630117) (lf 7852630117)) (node (lf 3309881) (lf 1071971073677705284) (lf 3309881) (lf 3309881))) (node (node (lf 352291) (lf 136347495694364) (lf 352291) (lf 352291)) (node (lf 12101532535098123517960) (lf 7379517383576880857140) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 130307900154029) (lf 1130512371275055172) (lf 130307900154029) (lf 130307900154029)) (lf 3277175)) (node (node (lf 95119232770189) (lf 136347495546910) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 9298276018015710412876) (lf 14295916691) (lf 14295916691)) (node (lf 9150688575524852891828) (lf 127553751662696) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 136347495456798))) (node (node (node (lf 10134610055) (lf 1144024269602144328) (lf 10134610055) (lf 10134610055)) (node (lf 1515703) (lf 100067236479030) (lf 1515703) (lf 1515703)) (node (lf 16980353237) (lf 1130537656284774412) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 1153022669743390742) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122309) (lf 136350985551900) (lf 46732801122309) (lf 46732801122309)) (node (lf 1663171) (lf 900818893198131252) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 137998776582166) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 140751448621126) (lf 3457353) (lf 3457353))) (node (node (lf 125906229469349) (lf 11678351390) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 9298122882434240004148) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 140754334285892) (lf 140203773485231) (lf 140203773485231)) (lf 3383707)) (node (node (lf 1071952929991475342) (lf 98967590600756) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364932) (lf 1117010363385905238) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440295513) (lf 17181139062) (lf 66528440295513) (lf 66528440295513)) (lf 13087604832)))) (node (node (node (node (lf 1204359) (lf 116559775957027) (lf 1204359) (lf 1204359)) (node (lf 93089501971846011145191444) (lf 819754099502661684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122060220809366) (lf 1130494775062216712) (lf 122060220809366) (lf 122060220809366)) (node (lf 1024123) (lf 1098992667415445512) (lf 1024123) (lf 1024123))) (node (node (lf 13624254603) (lf 1144030862041055299) (lf 13624254603) (lf 13624254603)) (node (lf 1548467) (lf 900819992575541302) (lf 1548467) (lf 1548467)) (node (lf 193520556802136) (lf 1130531059349127182) (lf 193520556802136) (lf 193520556802136)) (node (lf 3490077) (lf 140751448342564) (lf 3490077) (lf 3490077))) (node (node (lf 14429905047) (lf 1144013269854748700) (lf 14429905047) (lf 14429905047)) (node (lf 47834058006599) (lf 1117002670428586056) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 1130512369261789222) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391835) (lf 140753461969006) (lf 3391835) (lf 3391835))) (node (node (lf 127005875364007) (lf 138550143057950) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 9298113876334496874550) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329415221) (lf 129756331991148) (lf 68727329415221) (lf 68727329415221)) (lf 100060054863900))) (node (node (node (lf 2483200005) (lf 116561320198228) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 1117002670025932872) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 1130534357481406472) (lf 761931) (lf 761931)) (node (lf 9445872513900345000124) (lf 1098992667683880972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1171471) (lf 98959536406556) (lf 1171471) (lf 1171471)) (node (lf 8389107741) (lf 954875282731991116) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 891797948303196180) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 1071971072872398904) (lf 3309863) (lf 3309863))) (node (node (lf 253979) (lf 6443089948) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 1135023666007867476) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 138002669436984) (lf 16040960235) (lf 16040960235)) (lf 3260777)) (node (node (lf 1044936279962468516) (lf 109957605818398) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12322920488879339946054) (lf 9372062992111659581512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104933028053) (lf 138004682096728) (lf 139104933028053) (lf 139104933028053)) (lf 139651063988252))) (node (node (node (lf 2617319431) (lf 963877534855512118) (lf 2617319431) (lf 2617319431)) (node (lf 855784546461073558) (lf 1144030864859971668) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 1130511268005314572) (lf 1663131) (lf 1663131)) (node (lf 17249050873) (lf 114358739714062) (lf 17249050873) (lf 17249050873))) (node (node (lf 149534520999944) (lf 136350717116444) (lf 149534520999944) (lf 149534520999944)) (node (lf 2105535) (lf 1144030865128407124) (lf 2105535) (lf 2105535)) (node (lf 7852564517) (lf 882790749182656534) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 1044942872669519940) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 1144050653250650140) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 9371765743541136310324) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 138001863344196) (lf 139104127393965) (lf 139104127393965)) (lf 3449251)) (node (node (lf 130303739076749) (lf 1144030862041055262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 136347495694414) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 1130534364192292972) (lf 69827109511223) (lf 69827109511223)) (lf 11544101027))) (node (node (node (lf 13355901063) (lf 112163273048140) (lf 13355901063) (lf 13355901063)) (node (lf 16711622839) (lf 116559910895700) (lf 16711622839) (lf 16711622839)) (node (lf 6510338135) (lf 140754333827084) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 114359276339222) (lf 3178761) (lf 3178761))) (node (node (lf 14295408787) (lf 100067235512348) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 963869287981432884) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 1130511269615927332) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 127557308317784) (lf 3375437) (lf 3375437))) (node (node (lf 8412526040113757855906) (lf 112161729380382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772262603) (lf 9298276004821570879540) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 138001997561926) (lf 131407344877742) (lf 131407344877742)) (lf 3506559)) (node (node (lf 1466419) (lf 116559776645204) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 9372081014206750490710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 1152998479547695112) (lf 66528306077753) (lf 66528306077753)) (lf 138551552704636))))) (node (node (node (node (node (lf 548869) (lf 98967589650467) (lf 548869) (lf 548869)) (node (lf 12282388627) (lf 139649520828542) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 137998775836694) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956283625) (lf 936849886690082824) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11342520455) (lf 117653516173379) (lf 11342520455) (lf 11342520455)) (node (lf 16711622837) (lf 139649655079038) (lf 16711622837) (lf 16711622837)) (node (lf 8523604055) (lf 747682759824424974) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 1153022670682914852) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 136351119769628) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 900819992709759030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1044925283906158628) (lf 7986798631) (lf 7986798631)) (node (lf 3457359) (lf 17181573208) (lf 3457359) (lf 3457359))) (node (node (lf 1324087979878400006) (lf 136350985551902) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 59928551661581) (lf 9150485880549023481910) (lf 59928551661581) (lf 59928551661581)) (node (lf 909421) (lf 1071965573368102982) (lf 909421) (lf 909421)) (lf 13086474268))) (node (node (node (lf 1597579) (lf 11544060000) (lf 1597579) (lf 1597579)) (node (lf 134702322573477) (lf 900819992307105846) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603593) (lf 891797947497889800) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 936826797213990924) (lf 2056427) (lf 2056427))) (node (node (lf 1946263563) (lf 1144031961552699459) (lf 1946263563) (lf 1946263563)) (node (lf 1564843) (lf 100067101638710) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 137998239711246) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 1153030367398641702) (lf 3473695) (lf 3473695))) (node (node (lf 10134659209) (lf 1135007169977434140) (lf 10134659209) (lf 10134659209)) (node (lf 98531217785703672605851654) (lf 1117004869451841612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899561) (lf 1062940781927301158) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440993) (lf 1071986461606002796) (lf 3440993) (lf 3440993))) (node (node (lf 101716168335525) (lf 954862082686615582) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886822541) (lf 1116992771199860790) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 138005085552756) (lf 68727329169461) (lf 68727329169461)) (lf 116553870237724))) (node (node (node (lf 11074084997) (lf 138551552753788) (lf 11074084997) (lf 11074084997)) (node (lf 65424633159703) (lf 112161461108812) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 140747891343368) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 1062926485793112076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 43432789794823) (lf 6442696732) (lf 43432789794823) (lf 43432789794823)) (node (lf 16980091061) (lf 1144026467081896012) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 137998642118676) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 936857587298123844) (lf 3424565) (lf 3424565))) (node (node (lf 10478164998020038606868) (lf 1117009263874179100) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166964745) (lf 1144031964774252630) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 1130533261190987832) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 1400875) (lf 112156629106718) (lf 1400875) (lf 1400875)) (node (lf 1712332) (lf 963882476886474828) (lf 1712332) (lf 1712332)) (node (lf 139104664461525) (lf 17180876888) (lf 139104664461525) (lf 139104664461525)) (lf 112163272884254))) (node (node (node (lf 2617434119) (lf 954873085252239432) (lf 2617434119) (lf 2617434119)) (node (lf 171531867463734) (lf 136350717116512) (lf 171531867463734) (lf 171531867463734)) (node (lf 6510321693) (lf 137998105247756) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 936838892378947604) (lf 3260675) (lf 3260675))) (node (node (lf 14161436819) (lf 100067101294620) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 136350985551968) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 137998776336406) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 1153049061109858372) (lf 3293509) (lf 3293509))) (node (node (lf 1315106069256880132) (lf 112161460944926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595131529) (lf 9371864822732938641460) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 1071964473856475204) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391869)) (node (node (lf 8707709974640019669132) (lf 136347495694366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 9150548947436481200212) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 140754334613612) (lf 69826975031351) (lf 69826975031351)) (lf 109962438402120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109962706092099) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 11678318670) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1130481580922486792) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754200461544) (lf 882780299661443080) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 13490266249) (lf 138546787237955) (lf 13490266249) (lf 13490266249)) (node (lf 16711622825) (lf 98967589863476) (lf 16711622825) (lf 16711622825)) (node (lf 8523603999) (lf 882790748645785614) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 1153030367264423972) (lf 3162391) (lf 3162391))) (node (node (lf 47830836371463) (lf 918833285130780700) (lf 47830836371463) (lf 47830836371463)) (node (lf 117111747289221) (lf 963870387493060662) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1130534359360454692) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 127557308432488) (lf 3424599) (lf 3424599))) (node (node (lf 10847144912192639614982) (lf 100067235512350) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601153036) (lf 9298077847537477845046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986913395) (lf 138001997807686) (lf 7986913395) (lf 7986913395)) (lf 11543273500))) (node (node (node (lf 872488965) (lf 138550009159804) (lf 872488965) (lf 872488965)) (node (lf 134702322458773) (lf 100066833203254) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882121) (lf 85221278679048) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020088513050675216444) (lf 936831195260567564) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 112711552835717) (lf 138551552344160) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466523) (lf 918844286689706056) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1130485979774369812) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 936856486981173304) (lf 3195173) (lf 3195173))) (node (node (lf 12416376969) (lf 1135017065582231580) (lf 12416376969) (lf 12416376969)) (node (lf 118210990497927) (lf 117659421818958) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425576) (lf 91269867946022) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539297)) (node (node (lf 128105521160359) (lf 1135006070465789982) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132620) (lf 9372080996614564446262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028083) (lf 17181573243) (lf 139104933028083) (lf 139104933028083)) (lf 6442999836))) (node (node (node (lf 13221601413) (lf 107214463942708) (lf 13221601413) (lf 13221601413)) (node (lf 100617327796375) (lf 117659019165774) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 1130484879725854732) (lf 1827019) (lf 1827019)) (node (lf 1153061709118554302) (lf 936839991487938574) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11678113930) (lf 11544100892) (lf 11678113930) (lf 11678113930)) (node (lf 8523341855) (lf 136350985551950) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 1130534358286712852) (lf 7852597349) (lf 7852597349)) (node (lf 3178809) (lf 114362363347012) (lf 3178809) (lf 3178809))) (node (node (lf 10551960982613777399822) (lf 1117010363385823260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259970569) (lf 1135043457217167480) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501005) (lf 138001058283576) (lf 8389501005) (lf 8389501005)) (lf 3162487)) (node (node (lf 15772000427) (lf 116553870327838) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 1117004865827766348) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513108) (lf 1071984265065775208) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 117653516083230))) (node (node (node (lf 10134560903) (lf 1117002671837872200) (lf 10134560903) (lf 10134560903)) (node (lf 12416639157) (lf 1144050656069271672) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 1071941932861472780) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 1098992668220751892) (lf 3326211) (lf 3326211))) (node (node (lf 46731190509587) (lf 116559775957020) (lf 46731190509587) (lf 46731190509587)) (node (lf 680003) (lf 1144050656337707128) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1098963531296833558) (lf 16443547845) (lf 16443547845)) (node (lf 3260743) (lf 1062963874557165638) (lf 3260743) (lf 3260743))) (node (node (lf 95119098552453) (lf 136350717116446) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044945627757707400) (lf 9371900851529957670964) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735143) (lf 138001863589956) (lf 8523735143) (lf 8523735143)) (lf 3506557)) (node (node (lf 131404458745999) (lf 1144050653250650142) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762089264516544363790356) (lf 9298276022413756923988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393833) (lf 140754334629998) (lf 66528440393833) (lf 66528440393833)) (lf 116561320149076)))) (node (node (node (node (lf 1335429) (lf 112163273670732) (lf 1335429) (lf 1335429)) (node (lf 64325255864341) (lf 136351120162936) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 738675560167014408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200363192) (lf 8560181037701221892104) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5033271307) (lf 963886881576763476) (lf 5033271307) (lf 5033271307)) (node (lf 1007679) (lf 1116991675178090548) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348696) (lf 114359612325902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391773) (lf 1071971071530221604) (lf 3391773) (lf 3391773))) (node (node (lf 14429642899) (lf 98962489376796) (lf 14429642899) (lf 14429642899)) (node (lf 8412670170696942895236) (lf 1144014372588208182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071984270166769830) (lf 1130504672680280102) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3293529) (lf 129756331688044) (lf 3293529) (lf 3293529))) (node (node (lf 100616656707719) (lf 117659421818910) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886871749) (lf 1135007169977630774) (lf 130305886871749) (lf 130305886871749)) (node (lf 1126034063570387122) (lf 16846028888) (lf 1126034063570387122) (lf 1126034063570387122)) (lf 11677491228))) (node (node (node (lf 1409392645) (lf 139651064365182) (lf 1409392645) (lf 1409392645)) (node (lf 9002839869819446395028) (lf 954873083440300104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601495457864) (lf 1062934733338279944) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104664527069) (lf 8781478918390379118604) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 112161729912970) (lf 11274534940) (lf 112161729912970) (lf 112161729912970)) (node (lf 9224227824150015983770) (lf 1135017068803883080) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 1130504671472320532) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 114361558040632) (lf 3162407) (lf 3162407))) (node (node (lf 1515657) (lf 1135019264605519900) (lf 1515657) (lf 1515657)) (node (lf 1035937878814244998) (lf 139649654702158) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020815994978472) (lf 1130511270958104632) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309923)) (node (node (lf 128104447385737) (lf 100062001020958) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 9371909869724328706120) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576181) (lf 129752774836312) (lf 139104664576181) (lf 139104664576181)) (lf 138546787147804))) (node (node (node (lf 1105927) (lf 1144013269854871604) (lf 1105927) (lf 1105927)) (node (lf 855785096552530070) (lf 963886879764824148) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2056403) (lf 1130494775330652172) (lf 2056403) (lf 2056403)) (node (lf 141304359002361) (lf 1044949472289554446) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122893) (lf 11274928156) (lf 122893) (lf 122893)) (node (lf 12819292335) (lf 116559776055380) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 140754333892628) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 1098992671441977412) (lf 3359035) (lf 3359035))) (node (node (lf 417827) (lf 138546787385372) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 7896026217641687826484) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 114362363895876) (lf 139104127590605) (lf 139104127590605)) (lf 3309943)) (node (node (lf 130303739125925) (lf 139646433083422) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 9372062994310682837068) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 138004279509096) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 138546787147806))) (node (node (node (lf 11208351879) (lf 112163272900684) (lf 11208351879) (lf 11208351879)) (node (lf 16711622839) (lf 109962841129032) (lf 16711622839) (lf 16711622839)) (node (lf 16980353229) (lf 85221547360268) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 882787996242837526) (lf 3482023) (lf 3482023))) (node (node (lf 10182981046450943836164) (lf 138550008840220) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1728707) (lf 918833291707646004) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 140754333909014) (lf 7449944167) (lf 7449944167)) (node (lf 3244363) (lf 1044943972181147718) (lf 3244363) (lf 3244363))) (node (node (lf 125905424130181) (lf 98967589650462) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302231115) (lf 9371909858729212428340) (lf 5302231115) (lf 5302231115)) (node (lf 140203773452463) (lf 114362498113606) (lf 140203773452463) (lf 140203773452463)) (lf 3408255)) (node (node (lf 1071961176664260750) (lf 100067102228534) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990909030104334484) (lf 1135024762163822678) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440295481) (lf 17181925494) (lf 66528440295481) (lf 66528440295481)) (lf 136350717468792)))) (node (node (node (node (lf 1335431) (lf 116559776604244) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337380) (lf 900818892795478068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211594469526) (lf 828747552714588168) (lf 118211594469526) (lf 118211594469526)) (node (lf 1040507) (lf 140751448113160) (lf 1040507) (lf 1040507))) (node (node (lf 11476787339) (lf 117660831187030) (lf 11476787339) (lf 11476787339)) (node (lf 1548459) (lf 918834391085056054) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 1062934733740933134) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 1062939679932645412) (lf 3522845) (lf 3522845))) (node (node (lf 118209782145171) (lf 954863182198259740) (lf 118209782145171) (lf 118209782145171)) (node (lf 56630687948871) (lf 1144024268192858184) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 114360350629926) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473755) (lf 17181573238) (lf 3473755) (lf 3473755))) (node (node (lf 6715398561535624495238) (lf 139649654702110) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306960662733) (lf 9371900852629469298742) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727597867093) (lf 138004548681836) (lf 68727597867093) (lf 68727597867093)) (lf 107214597963804))) (node (node (node (lf 4630683653) (lf 117659421818915) (lf 4630683653) (lf 4630683653)) (node (lf 31339772698647) (lf 1135017068535447624) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 1098963530357309448) (lf 778315) (lf 778315)) (node (lf 9445872513899808129212) (lf 114358605496332) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080497675) (lf 100059182252060) (lf 2080497675) (lf 2080497675)) (node (lf 1548469) (lf 963882481986748492) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 1130512368053829652) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 1098992670636671032) (lf 3326247) (lf 3326247))) (node (node (lf 1269907) (lf 136347495546908) (lf 1269907) (lf 1269907)) (node (lf 48933166964805) (lf 1144030865262624852) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 101165472350264) (lf 15906726059) (lf 15906726059)) (lf 3309929)) (node (node (lf 1044928033423917192) (lf 1117002666804314142) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322848423038629232654) (lf 9372081006510169096264) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028021) (lf 134148673929304) (lf 139104933028021) (lf 139104933028021)) (lf 13087604766))) (node (node (node (lf 4764803079) (lf 1116999922186387510) (lf 4764803079) (lf 4764803079)) (node (lf 1515577) (lf 117659019247702) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 891797947766325260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291885304) (lf 140751448162318) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1543675923) (lf 138549740404764) (lf 1543675923) (lf 1543675923)) (node (lf 1548473) (lf 117659287683158) (lf 1548473) (lf 1548473)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1071964470836396100) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 1144052852273938460) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 7896107282434980642868) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598604) (lf 1044942876092203076) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506553)) (node (node (lf 846771849111306380) (lf 117654187327518) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 46734814781461) (lf 138546787385422) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440148023) (lf 1099008061853302892) (lf 66528440148023) (lf 66528440148023)) (lf 13087637672))) (node (node (node (lf 13356032135) (lf 1117004870861127756) (lf 13356032135) (lf 13356032135)) (node (lf 12416622761) (lf 117659422523478) (lf 12416622761) (lf 12416622761)) (node (lf 6510338127) (lf 698139315632504846) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 140751448227862) (lf 3211529) (lf 3211529))) (node (node (lf 12147925125) (lf 11677581340) (lf 12147925125) (lf 12147925125)) (node (lf 46734412128261) (lf 98967724228660) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986864231) (lf 891802896575283236) (lf 7986864231) (lf 7986864231)) (node (lf 3391821) (lf 129756331606104) (lf 3391821) (lf 3391821))) (node (node (lf 8412490009117514285188) (lf 11543363614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 9372062981116543303732) (lf 13758980235) (lf 13758980235)) (node (lf 139654017663150) (lf 1044943975603830854) (lf 139654017663150) (lf 139654017663150)) (lf 3539327)) (node (node (lf 3691421747) (lf 117659288272982) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 1135043453861691488) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305946681) (lf 936826796945555464) (lf 66528305946681) (lf 66528305946681)) (lf 139649252352126))))) (node (node (node (node (node (lf 155655) (lf 98967590559796) (lf 155655) (lf 155655)) (node (lf 16308953267) (lf 98967724818484) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 698134917183275016) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283577) (lf 1153022668803866632) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13490004103) (lf 13087014990) (lf 13490004103) (lf 13490004103)) (node (lf 1515689) (lf 819754099771097140) (lf 1515689) (lf 1515689)) (node (lf 6376054815) (lf 1130494775464869902) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 936856485638996004) (lf 3522833) (lf 3522833))) (node (node (lf 30238650327059) (lf 138550143057948) (lf 30238650327059) (lf 30238650327059)) (node (lf 117111747322053) (lf 918834391219273782) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 1130531060825522212) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 1062977069367787624) (lf 3391829) (lf 3391829))) (node (node (lf 1324114369164140578) (lf 138550008840222) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12249124504285601153092) (lf 9298059833138968330294) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 909417) (lf 1130534361642156102) (lf 909417) (lf 909417)) (lf 11275624476))) (node (node (node (lf 1597587) (lf 13087637600) (lf 1597587) (lf 1597587)) (node (lf 134702322573461) (lf 100066833055798) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882133) (lf 1130512367248523272) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 639588118806249484) (lf 2072701) (lf 2072701))) (node (node (lf 1946263557) (lf 1144031966183538774) (lf 1946263557) (lf 1946263557)) (node (lf 1564827) (lf 1116992774689718326) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 140747891392526) (lf 942147) (lf 942147)) (node (lf 3490079) (lf 114360350081062) (lf 3490079) (lf 3490079))) (node (node (lf 12416376981) (lf 1144014369366392860) (lf 12416376981) (lf 12416376981)) (node (lf 98531217821732469624815622) (lf 1135019267961356364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474212521) (lf 1130533259983028262) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473761) (lf 1099008059370274924) (lf 3473761) (lf 3473761))) (node (node (lf 92919941079177) (lf 963869282075574302) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132676) (lf 1135007169977778230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 112434676557187077582389332) (lf 13959913590) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 116561319460892))) (node (node (node (lf 13221568645) (lf 139649654702147) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407855654) (lf 1117004869049188428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 140754333794312) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 936830095883141134) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 95667109314694) (lf 136347495153692) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091053) (lf 116559775957070) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 1130531059751780372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 891820484265033796) (lf 3506485) (lf 3506485))) (node (node (lf 10478164998020038606860) (lf 1135023662652096540) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259986953) (lf 136351119769696) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501035) (lf 1130534360702631992) (lf 8389501035) (lf 8389501035)) (lf 3195253)) (node (node (lf 1342130965958639626) (lf 1117004865827602462) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1712328) (lf 9150548943038434689100) (lf 1712328) (lf 1712328)) (node (lf 139104664461493) (lf 17181925464) (lf 139104664461493) (lf 139104664461493)) (lf 5235040286))) (node (node (node (lf 4764917767) (lf 963880282359513160) (lf 4764917767) (lf 4764917767)) (node (lf 171531867463732) (lf 138549740404832) (lf 171531867463732) (lf 171531867463732)) (node (lf 8389369941) (lf 1044920335097200652) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 936856484565254164) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 109962706092060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 138550008840288) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1130531059885998102) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 1062957272118689860) (lf 3342661) (lf 3342661))) (node (node (lf 10773348927598900822020) (lf 116559507521566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035209) (lf 98962489589812) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 1130534361507938372) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3416479)) (node (node (lf 1062952877763625100) (lf 138546787385374) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610133) (lf 9298122900026426048596) (lf 64327403610133) (lf 64327403610133)) (node (lf 113039213253971786519593014) (lf 1130537662861443182) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 109964250382408)))) (node (node (node (node (lf 1106053) (lf 109964250415176) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 116559910862932) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 698139315229851656) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410180968632) (lf 8560172030501967134728) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 900812293645844612) (lf 138551552344142) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 516157) (lf 954862088592457780) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 1130511268139532302) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 114360215863332) (lf 3277079) (lf 3277079))) (node (node (lf 47832447049751) (lf 98961281417244) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412670172896167502018) (lf 100067235856438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047)) (node (lf 3539287) (lf 140753059315816) (lf 3539287) (lf 3539287))) (node (node (lf 100617059377319) (lf 112161863598110) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124504285601103884) (lf 9371864823832450269238) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662547) (lf 140750776918086) (lf 16443662547) (lf 16443662547)) (lf 13087637532))) (node (node (node (lf 1409359877) (lf 138551552737404) (lf 1409359877) (lf 1409359877)) (node (lf 6936804533563976614036) (lf 1116992774421282870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 137997836812296) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050138345532) (lf 936838891842076684) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 94567463469188) (lf 139651063988320) (lf 94567463469188) (lf 94567463469188)) (node (lf 2056371) (lf 109962706141256) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 738675560972320788) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 1153029269094957112) (lf 3260709) (lf 3260709))) (node (node (lf 1220745) (lf 954875276826345500) (lf 1220745) (lf 1220745)) (node (lf 127008023044231) (lf 11677728846) (lf 127008023044231) (lf 127008023044231)) (node (lf 1049465172316979368) (lf 137999850324006) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162467)) (node (node (lf 128104447402121) (lf 1144013269854748702) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 7896161336625625464904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905641320661) (lf 17181925584) (lf 136905641320661) (lf 136905641320661)) (lf 13087014940))) (node (node (node (lf 11074183301) (lf 954870335466537012) (lf 11074183301) (lf 11074183301)) (node (lf 105015642742935) (lf 11275075662) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 698140415009931276) (lf 2056415) (lf 2056415)) (node (lf 1153061709118423230) (lf 936849887092736014) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 11678113926) (lf 98967321215004) (lf 11678113926) (lf 11678113926)) (node (lf 1564855) (lf 138550008840270) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1130537656821645332) (lf 7047258181) (lf 7047258181)) (node (lf 3211577) (lf 1044949475913433156) (lf 3211577) (lf 3211577))) (node (node (lf 303139) (lf 1135024762163740700) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 1144050656471924856) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639757) (lf 140754334187576) (lf 139104127639757) (lf 139104127639757)) (lf 3211639)) (node (node (lf 11745452171) (lf 117653516173342) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 1135019264605683788) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513076) (lf 1130534363923857512) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 10939531294))) (node (node (node (lf 11208302727) (lf 1135017070347386952) (lf 11208302727) (lf 11208302727)) (node (lf 136901614297269) (lf 1144052855092527228) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 1130534357749841932) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 1062930883839623188) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465157) (lf 117659287601180) (lf 29139004465157) (lf 29139004465157)) (node (lf 1614019) (lf 1144052855360962684) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1130537656955863062) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 1098992671576195142) (lf 3293511) (lf 3293511))) (node (node (lf 125905692598437) (lf 138549740404766) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747592) (lf 963869282746941492) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927759) (lf 140750642962500) (lf 7449927759) (lf 7449927759)) (lf 3539325)) (node (node (lf 855780147877691534) (lf 1144052852273938462) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 9372062998708729348180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393817) (lf 134150821429364) (lf 66528440393817) (lf 66528440393817)) (lf 117660831776854)))) (node (node (node (node (lf 1597573) (lf 11544059982) (lf 1597573) (lf 1597573)) (node (lf 64325524299797) (lf 138550143418492) (lf 64325524299797) (lf 64325524299797)) (node (lf 122060220809414) (lf 1130493675550572552) (lf 122060220809414) (lf 122060220809414)) (node (lf 1153058410180968632) (lf 114358336815112) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5033287691) (lf 116561319559252) (lf 5033287691) (lf 5033287691)) (node (lf 94905178124558540946620442) (lf 1135006073687605300) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 193520556818524) (lf 85221681332238) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440925) (lf 1098992669294493732) (lf 3440925) (lf 3440925))) (node (node (lf 12282159239) (lf 1116991671687872540) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172895966150788) (lf 109962840358984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 140753327751276) (lf 3342681) (lf 3342681))) (node (node (lf 127005875314855) (lf 11677728798) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 954863183003811894) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 127557308735592) (lf 2007157) (lf 2007157)) (lf 13087653916))) (node (node (node (lf 2483134469) (lf 109964250431560) (lf 2483134469) (lf 2483134469)) (node (lf 9002857884217955877012) (lf 963880282695057480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 1130533257969762312) (lf 778333) (lf 778333)) (node (lf 9445872513900345131228) (lf 1153022669072302092) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 918828891447050372) (lf 11542970396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094074909) (lf 1144024268058640456) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 882790749048438804) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 1044949475108126776) (lf 3211559) (lf 3211559))) (node (node (lf 101165137297544) (lf 1144026463994478620) (lf 101165137297544) (lf 101165137297544)) (node (lf 8486466154191170060422) (lf 116559910273108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1130512370469748792) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 128105521160329) (lf 1116992771199516702) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556239) (lf 1135017065582428232) (lf 61028197556239) (lf 61028197556239)) (node (lf 134706483601589) (lf 138004547862616) (lf 134706483601589) (lf 134706483601589)) (lf 138551552344092))) (node (node (node (lf 1006706695) (lf 900819991971561526) (lf 1006706695) (lf 1006706695)) (node (lf 828762948696850582) (lf 1117009267095699540) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728667) (lf 828747552983023628) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 1062963870799069198) (lf 17249067261) (lf 17249067261))) (node (node (lf 122889) (lf 117659019165724) (lf 122889) (lf 122889)) (node (lf 17114325175) (lf 1117009267364134996) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 1130494776001740822) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 114362363592772) (lf 3391803) (lf 3391803))) (node (node (lf 1351843) (lf 139646433230876) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 819754094670823476) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 138002669535300) (lf 139104127590573) (lf 139104127590573)) (lf 3342711)) (node (node (lf 103915460010125) (lf 1117009263874179102) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 9372081008709192351820) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 140754334580840) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 138551552344094))) (node (node (node (lf 13355835527) (lf 954875284275494988) (lf 13355835527) (lf 13355835527)) (node (lf 12416639145) (lf 112161864384588) (lf 12416639145) (lf 12416639145)) (node (lf 138553297895628) (lf 137998105493516) (lf 138553297895628) (lf 138553297895628)) (node (lf 3514795) (lf 1153029266813255702) (lf 3514795) (lf 3514795))) (node (node (lf 10182981059645083369476) (lf 139649520484380) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 98967724081204) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1130504672546062372) (lf 7986815079) (lf 7986815079)) (node (lf 3293515) (lf 1153049061244076102) (lf 3293515) (lf 3293515))) (node (node (lf 99517413499013) (lf 100067101294622) (lf 99517413499013) (lf 99517413499013)) (node (lf 7181279307) (lf 1135006070466150452) (lf 7181279307) (lf 7181279307)) (node (lf 139654017663206) (lf 138002669551686) (lf 139654017663206) (lf 139654017663206)) (lf 3441023)) (node (node (lf 1071961176664227982) (lf 109962706878536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 1144031961552781398) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440164409) (lf 936825697433911304) (lf 66528440164409) (lf 66528440164409)) (lf 136352529449080)))) (node (node (node (node (lf 1597575) (lf 116559775957059) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 954862088324022324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122060220711062) (lf 1130504670667014152) (lf 122060220711062) (lf 122060220711062)) (node (lf 2072827) (lf 1044909887320686600) (lf 2072827) (lf 2072827))) (node (node (lf 13624270987) (lf 1117010363385823299) (lf 13624270987) (lf 13624270987)) (node (lf 1548443) (lf 100067101491254) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 1071941932995690510) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 936856485773213734) (lf 3359007) (lf 3359007))) (node (node (lf 118209782145159) (lf 963870381587218460) (lf 118209782145159) (lf 118209782145159)) (node (lf 47834057990151) (lf 112161863614540) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915945) (lf 138002669289510) (lf 136904835915945) (lf 136904835915945)) (node (lf 3318163) (lf 129750291808344) (lf 3318163) (lf 3318163))) (node (node (lf 8486285992611741450374) (lf 819754091852234782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 963870382258569270) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727597867061) (lf 130855843618926) (lf 68727597867061) (lf 68727597867061)) (lf 109964249595932))) (node (node (node (lf 4630814725) (lf 13087653984) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508519) (lf 1144024267790205000) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 1130537656016338952) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 140751448145932) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080497671) (lf 112155286552604) (lf 2080497671) (lf 2080497671)) (node (lf 1548461) (lf 112161729544268) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 114359612375060) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 114361558286392) (lf 3309867) (lf 3309867))) (node (node (lf 1269899) (lf 138546787237916) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 117659421900886) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 138001058037816) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 8560118005452542083208) (lf 1135017065582231582) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322920488879339913230) (lf 1117004865827618892) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641205973) (lf 138005084799064) (lf 136905641205973) (lf 136905641205973)) (lf 11543011358))) (node (node (node (lf 1543626759) (lf 1135014320695902262) (lf 1543626759) (lf 1543626759)) (node (lf 66524279136309) (lf 1117010366607327318) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 1130512367516958732) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 78073245138958) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 139649252048924) (lf 10134659219) (lf 10134659219)) (node (lf 2105533) (lf 1117010366875762774) (lf 2105533) (lf 2105533)) (node (lf 15906709733) (lf 1130512368188047382) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 1098986069003272260) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 11544100894) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 9150485879449511854132) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 1130531062973005892) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3187075)) (node (node (lf 1062952877763674276) (lf 1117010363385823262) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135158293) (lf 139646433230926) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975260759) (lf 1130537662727225452) (lf 69826975260759) (lf 69826975260759)) (lf 11678318755))) (node (node (node (lf 7305658333200028598407) (lf 1144026463994478659) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515701) (lf 11678351456) (lf 1515701) (lf 1515701)) (node (lf 8523620447) (lf 698140415144149006) (lf 8523620447) (lf 8523620447)) (node (lf 3260681) (lf 1062931983351250966) (lf 3260681) (lf 3260681))) (node (node (lf 14295408773) (lf 116559910174748) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943860034904130) (lf 1116991675312308276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 1130512369127571492) (lf 7449927751) (lf 7449927751)) (node (lf 3457357) (lf 130855843250264) (lf 3457357) (lf 3457357))) (node (node (lf 8412526037914533249156) (lf 116559775957022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1053954476615417994) (lf 9372080995515052818484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017630382) (lf 1130531063107223622) (lf 139654017630382) (lf 139654017630382)) (lf 13086867491)) (node (node (lf 12282405043) (lf 11544100960) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1144050653250650208) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 639585919782993928) (lf 66527500640313) (lf 66527500640313)) (lf 11678351395))))))
set_option maxRecDepth 524288 in
private def p28967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41ee1738033060941e629d857aa0ef14242bd5055a0aa157283ac6950d4141ce0e882b4a007400c37050718066414a837c1510a0e062a7e8c50d1fa141b63778189a0be0622835c27b14bd41a60f58e94a0cf0ba42818405064d40ee27d823d0bfe40ec800905ca0cb1d7c831c67b010541867c686eaa0bf1c7c35d505d8996146a82dd0570a35416628d832520af3fd439b5055897a1732829c2e709b20f8c1824ff981ae392a20fc2f106b23fe220ec41d0896107a828c07d1f51413e1e7841aa09b04bc732504b87ca0c12822d043208a044279fc2ef1e7d000e02c81110006020a824c0492039411e122903aa08b175c37650438a06103c1935041a05a017439e903f8106096638f868084af095c1518258a07b138430485309fd3053c7f445678b9a080c2b3503b82a240d281cc6bb206f05440c4500582a206248028082a06b13ec032818a86630bc4198503382a2037411e9031831640be0888f8b8d72175e3a0868e847301dc19a423584720a6c11a45d180fa3e2a2b3c5d7095e17422b1c567095a158a816c4f90a3540ae2788180a05302640574fe584263f92813c2d504a13af626280289d773af48138ebb1df5409e75e8eb69d7717f47854eb99d6e3aec2c18eb882cb053c01b81649d7b3af478085fb1d693af62ff85f91d79395e72b85891ca9409604c80c681670264059502385a23e823bec5711dfd1b663be82970dba1b62810c7770d971d6c365501f83be079c0e580b0a03b0264058501b827e02c280cc3d10b29405e37587478ec21d1a80ac0990191404e0ad81cb0051404611f818aa01f0074263500d8a0e0c961748324a0170ba403483268e931abc3a08748a01307fc15a500782b2144426350058afe19ea04ec06b0139400e3b0867ca00315fc39b4fff8dd21d7c33d4ffd839207ba7fdcd4b0422333a7fcc04706291d96284852c8eb30c6c7754169829e3e0c0b446718eca19c439184948ce719cc3ac462988c618a2181c2e706053fde17483229feb1d7c3744ff3847e28927f8c14f02c93fbe0f7857a8c57186c15c862a9fdb14242954feb8af6072415a4fe98422134401d81669fcf133c1a4851a9fcb0544032823d03123f8e13186b50ebe1b3204ec1c9013a031a7f0c5c90c7502e61ba8461071102d605a801101713f7e310848f0c9d10ee2e285b3098d0e3e30e85d90c810e2e1c5843b071d1a8e20a870d0d453f7609c849507ce051231ec4750c793f6e2b88f1a8cc7055c02284ef045606c40bf46618042006c064453f801a198c330437f8a7e0dfa7ecc6210c9e112c2ca4fd7892e191c7bdc7710e41002600480011ef53f5616c86529fa713940d4852e9fa3056412581ad03413f3e26881649f9b09ec30a474d85ae1932333c50d0341197e36686d10cbe199c3a6873b1f9717a424f851a9f6f00240008fb69f93081c15a4f0d8b86184a781c1ff04a53afe7818eb51d6e17cc75f4f039e063bec2fb8f0c9e0717fc2fa8f028d9f1ab436747138cce1c4c21a4fc785e2046c19c4fc5958223ca329c6210ca53de63a086d099430bbc0ab805300511d2e1e7845c800f001c0008f788d131d84344466b8cd61d2a64fcca1193e11727e1c6ad0e713f06278805306253efe38f86e49f7b143c19c4f7981ee3de421a46ad8ec21ab27ddc35b1f73142c7d846b381c20ad2337c66f0d65028609f80a09f6f133c28d8f7506093dee21a8f7b06093ed63a08712813f027c0644fb385e20cca7d8c2f106693ebe287851303e13ea61788fa89f5b05b40144fab88de11945734fa58902122c565469f9f4a1a7a79ec56903e91a961de86750d4919e633c869e8c53186c314470588fe18742b883bf0c8e3cf438241a38c42068c28886529f53144c19a4fa782b2068a381c7031f4b1dcc3904fa381f603fc0144fa1839207d27cfc47107e93e7623e8465077a19e43814f9b85e20ce27cccf85092d3e5e1788f958a260ce27c9c1590a26068a7c8c7730e051a2e3a0868a9ef33de43444f8f8c3e18f27c6c7610dc13e2e28981a08e171dcc3854f898d2a1c8a33ac6750e0919e633c8f878e42125a7c2cf370e451c36339870c9f071b9438f86b09f030afc7ac4f7f8a520dc27bec4351ef71b847bcc7610e211a5e362875b0d2d3dde29486148c9b18843264f758dc21d8439c4f73827e03227b8c59f057218b27b7c6c50eb61da27b6c1c903e13dae0e485590a6b05bc0ef45338a6612ac29a4f69896e12f42bb4f67895612b42bb4f6583ba0ad40af81fb04393d8e33b876c9ec3028c7afc5451eb11d0e33a87429ebb187424485710c813d4615b8f509eb7056c0ae82b49eb307240f14f578d6a1d7c36f4f558c3e0b1c2ad863e9e83186c7a04f5380e603227a8c61b08de167c31646958ece1a527a7c16b05860772361c7670d853d3617982f508b93d2e074859707ed3d2603d83349e8f07fc7a2c1c905860ad27a1c13908de05127a0c46f0c593cfe27683148aff1d7c35a457d8afa12d42bf40cf81863cca066c0cd0032033a397c65f0e5e12a279ec7450ef13cee06f80289e730f3c1fb4f378ece1d92799c61d1e653cd63b9869e9e67122c09d8571059a191c0a68f318ef61a9e39586a68ee31dcc3b84f2f8146078a796c29b04a53cae16181de8d3711f424089d28cef19dc34d4ac181522b0224dc47d092d126624d84370931) (q (ReplayFast.packedGroup 6 0x6341a781590ba23a4411d868f1ce21b6c341869100051ad67018e8f03420ffc0c68517037a0c54745807d21491a3e3ab873f031a08ec74c84f70be63f2a32fce031d1e06841ff83151d1606341a785171d06070c74c868f0dc23a04856865e8d1f3a0c347811b1ce1197e2ff84f70cbe0992347c18d069e01643478e8102a213ec856903b03163a4c35a909920c91a3e02c83ff062a3a2c0c6834f02b2174411d868f1cca1b4c04186e900663a1a369c23b031a17fc340871f0da60992347c059214e1a3c8554315831a0d3c17484f900ba0c541934339899a17e481641a1831a380c747834f219238bc74a8e97034239c47488e8106721ad43af867b1e93429c8464e9182b23a420d0ce97031a0d3c7ca8e810672068435a4339831a13ec1788f4921760ce27cac18d02b2174474c85f3081241aa74ad0c905e2063428b8f95037938be864818d1c063a3c28b8e8321660dc47de8e2f1d2a39c2717c2f11c5e3a047cac07d1f2938be0c6834f20763a4c06c90911c5d3ef686481371d2b01ec178818d0b0e3ef474a50b39d1e380c0c6851703864324178834f146e432c738807b02460cdc7328513005e3a0402d90b2a197102474c50c99c063a3c745805d031a0d3c18a90671d31431e2038326a177144c81b8e80a1670bc40c680830d021c7c35d85871e923a5428783369e93063403e87151d013a5e02d8e9702b23a0274bc05b00b23a047388e918496174238ac4fb206d1ba602882ef02b2035c06c8e4b1c5e01d404c866100510cd629d86330ab90c560c683470dd206863af867b010642642c48e92831b1c540d0833b1d22142c1788f492166019418a8e91066a3a642828151048a182474b858d0bd63a3c204818c866b3a4438a850b05e2068419d90bb066a380a85dce910e2a0684747834b2175431628590bf85e2431a7a4cf491ce142ce74887150a160bc40d0833b21663a02819c0652065199e23883f6862b1c54748850b03420cec1788315066b01c419a4315a17e3a04741871505e2068419d8e911c06016c862800f00f639c411e8e990a0a3a3c204834b0cce40cc7438e971cca138c1f88314a18f0cec19a466780b614142f88666a18b1c540d0833b1f723a4285fce910e2a142c17881a1067642ce03e83349faf11fc7eb4e9b842a17c481847159d16068438a8e8f068a42fa38ac7151d163a440d08e8f068a380c7418e9b0a1a42cc7404e9b83423a3c19e8e871d220cec1a28e031d0617ac8628e8100d2141c74c8405047e404435e86db0eae17a42c68e9aa18b138c861c1af0a5d411626c83e90b5540c611f8fe320211c5674581a1208a3a3c1a287151c063a040a880690a0e04b40998e991ce2399420280dd048a40c2860c02101a140be122840f205e41ba822ce8b03423a3c74190451d020d1470190b3a166141c0348407210740cc82650459d1e1c560d08e91068a0cf470190831d0d1b563b986d5052d1b4638a86d08d1f1a3c38ac7410cfd06860d090450e2906362f487530e821ae40c650bb9ff23a1a822c0771c9601c4822507d8a4a131a7fcc50b20f91c560d08ff9026a1c5285cc0dd07ca00f407b50b187ce10d238ac1a11ff204ac38a8e811ff201547388e031d16141c1748e8f080e0c9c374875f0cf6425a853c02f0105411606b8e029ff33a2c7fc806f00da015474085071d0639c417490a68eab101c3aa500589be41fa192c4ff07720c927fcce8b00aa3fe403c8e811c06048c2838e65005e40127fcce831d1601547388e8f080e1d5438a8e808eab0ba43aa47158e2a380a3b0c40f048241123aac50721760ff238ac0751ff10ff611e906e83433a448528e030e2a42947018e91026a04a47418e8b0342023473883fd1d1e101c03383651d0e1d5482643fd847608f41fe4755a172430a0d0d0b31d06019c3aa808f002a011c0218e871cca1d842f590c11d1e3a04203850d034208ec86147618eaa023c0218e65008e3a1c00a806705d23a3c20387611d02141c81947618a1a0684298823b09921a323aac06721611c56178850b06be0cd2370c1590ba1199e808858d0bd2421c35e43fd9d02056433343f987f2110c1fe449f87ca00f421a87110e2a1d8438f86e10eaa0c1424f85e8a15f01a485750c381ba0f9408884350d221b6c38b50c19d0608f4283806705d23a3c20383270dda1d04347811101ba413285fc1351c0542f61778314a177417c19350b98bee3a6285bc453089a105a853c23d1d1e101c8538326a16b0aac0f750b185d206bc74081510a0e08f4858818aa16704a473850b18d7a1b6c3788327080e3a3a841c50d035e0d94841468d807a0f9406e830502221b7c3af868ca1370bbc026909aa10b1bbc84285e8a15f419c82f901182a24042856c23f1d3142ae06e8110a15312e425d8028831305440c48680a14f41bc82fd05f0ddd429606b80d91c96405471750a380ba020a850c05b0105427e3708761213b19f4041509b874a0c4a84cc0d91c5e00cc0178e871cca42461d29090a0fb138c83e50978262020c0178e64a12b141c849c05b2009424602480d7203a392a847c049016142360938e64a1171434296508980ba419a843c6db0ead1cc63b087310951421638f87548dcb05640d0466b8cd61b9274dce970c0a3a6a841c4e30a6142060a8805b20231414808507f8a76158283ec3570a55) (ReplayFast.packedGroup 6 0x17c82f8f2309f20c9c3758f8d1e2a0d8c77386dd20c1417e1b38f14a0b3415c81647678ece0c9a199c18b066639127aad06f1e450cce0359014831739fc78f80d51cc63d54846818b1dce011c09a812f1d8639bc06e803506663a7410881610d5e1a2c07b83db07ce42f42768f26866704bc73781351d86069c0da8eab1e4613ec82c903306663be20c5d08d00d600e482f8135025e3b0c73783e521223a740d381b51d56062c791509189ba3fc47c18304a11b01ac051808f008e011477381e113ee417e1a4833d1e2a417c791504da09a3be27aacf1f1cfe0354731806b011a3d52837c5871e493d5619d8f1506ba41bc1b3812f1df23b9c7918e6f00ce101c01c84f91eaa1a02844c50d09ca421e372819f02fe39940be508389e205fa837c04706c6023a836c4f102f941ae18a84070e271c4c376504b86b2412a834ce951e49419601e82e701ba1d5c85c5061825e39ba82fcfbb1df1416e12e8257047a28aa82cc507026a04a40978ec31cfe3e4c737418b80ca08f40c5504d86ba3c52825cee71e3e398c03084fb026a3b0c2ff818b03ce08f473781251cfd410e09a8ec2a08319f43568ff08763016c85343ab875611141d8503b8a0e01a481ac57f206d40be0f585111f4d1d6e0f5875a862b019c18a502b8b5a131a80cc58d20a617a437b86e2a01b1c8424a5001892a1afc3914fe183fe08ba7eec1d1098d3f5627386169fa70fc418b4fd189f2133c82c4fcf88960fd27e5c50909be14b27e0c3e50869062e26785ff03153ef626685fb0a353ea626c83049f2b011c27183129f27101c8194f8b965a043c5844f71835e01bc0474f55a0c20c9a7a4c50720650c46189831109da0fda79fc3f11e7d3d1e0388fb299ff01c43aa47338a1214ba1bec0dd0e6502861be80a099fb33f467f845c9e83137c2974f2d9e6a052a74dd05f1d313a0679682e28ee7141c74087678de238bc81b475b8a22067a3abc68b00190cde28983368eab142c19b47538bfe079a3a8c4651fb91d161a390408e8313ec3ab41a189fe068239ac05b20611cce034902e8e5701a43aa41a382b2068a374c2ef0dd10ce61a183388e53016c74d471f80b640da38ec2e920850ff603483fc8e37053c7e747198c3e3f821c7c485071d051609c8144829b04ec0a646318c3618c20b1c14f02c505860a7816082cf053c0b341478272051a0a0c1390281050e09c814285ff0b9c17f430185ce0c020a5c13b0295052609d8148830b05440c2432785d20c9a0c3c151030d190e30e86428c8b187432246418c3a1902380c61b1ee118b630d862c86530ba4194462f8c3618ba323c61d0c8d1b761a48f468d531b74354469d8dba1a72343c6dd0d0d1bfe39587288db71cac38043258db60c92341c6db0d05199638f86648cd31c7c33446ef8e3e1bba37ec7450dfd1bce3a286f28d0b1d1434246c58eb61b1235fc7670d7d0a5e3b382968df31d9c37e46d78ee61b5a364c7730d911bde3a087528cdb1d4433644a98e6a12a237ac733095110fe38e843e8daf1c6421f46bf8e3610fa1bcc6f906f119b637a83788ccb1bdc1bc42978dae0a5a0e3c6bf038d0036332800c8cd319a400643258cda0032031c06306493a66034906e9d1f0d14844423985e208e2745c15720553a1e31190189d07135c0b24e8180d240321bfc2f306fd18f630f863c9ce314347e940e7827a039a2cac6230b29192e310864a8c9f188432746518c4219420cfc159033d06060ab818082ff055c0bf417b82ae05ea0bec15702f906760ac819c86230bbc188431785de0c5a2a1c6250a8518ee30f863a8c73187c31c46378c3e18da19bc2f1066d082e0ae820a8c7f187c31f4e4b85763d02189c2ef06250c3e177830e9c0701e47e8475f85ae3f7a39fc07d1f251c5e1778fc08e0f11d47aa46e987360c4a27ac2ab054a094a24fc18f01990c8e27c82e920b60c8a0c6c189025206320f3c3490ebd062e27d81510e0e062a0c6c189031a01bc73881e700ce3a2c2898fb11ce2079c0338e8b03120d647438e8f0676063402f8e4b0a26380c741806f02b2023427a9069033d079e7018189031a01bc374849f0a2642fa0f0c1e1053a079a0c6ce0303191af6032815121563e2c81a468186921a02199c07105e20ffc199418d831239c47408065031a13ec7418e8f2196420a24fce8f1ce21ba40c4818d1d0617fc24f8e8102a213ec11e90350d7a1b6c38b873f1fce146c74384c9083e0f6c8658434893f127c0c48e930dd117460388fb0893f1ba40c4808d06b2056437481891d0e0b9c2e8823b031a3a0c7478e710bfe3a6427b8409093e413227ac18d0bfe062427a875f20993d1e01e86809d2f01c474ac50f1f613a4e0388fa89d2313a484d4e6585aa3d1a717c6db0d791ba60c4812f0dd11a462c6840f048a1a42374c6e91c0704d40c44761891e3f52374ce8b031a3a0c74783431cca1d8473880dd0dd23a623b0c12903111d7e01e8fe71eea1a02348c1110bd2421c34847578bea4044383d0010a351ba617487608da70fac35ac7230d1f1d9c383468185ce133c825465f8066020a18ac2e9218d0c1617383048343054483683248313380c0c68e8f069e06841ff83151d16197c35a8e970d1e3a043408e711e92063427d81888d0306341ff83151d161a3c7408e97069e425c0c686810e3e1aec8238e988d1f))) (q (q (ReplayFast.packedGroup 6 0x39fc7558ef903d63f1c39f40038472398c792818b1c46000c02d805d1d563be40f5849f0e7d000e79180031df2037c7378f151e4a143c7318077217e42640c58e2306aa400a0d5c0e10415037e79180031df23c942878e6300ee42fc7cd90391d3a062c7118f1f01be3b9c01984cf010619f433f82591f1a3ed439e9053060a3c9c1ed84ef045a06ac2f585ff0ba63b0c79484bd0b1e049c2bb8649083506ae81c8e9d045a3c8c792850f1cc601dc85f82390a3613ec75581eb034a1cfc3af8ec281bf398c03b81aa8007398c0c58e2321c600b4722809900663b9c177802f1cde00ac791834709f240e474e81571e4a075c19386ed0de2175c71786830e2a3aac03a902f005208ec06f80031cfd075e0c58e2321c600b4722802f1cde00cc773802b20723a747318f251bc637840eb8073212e39fa0ebc09909e20bbc0ab802901c203e40c081d703a60ad40f680caa05f01d481750e39e46062c7118347212a19ec2bf90e30e2a3aaa801d0031dcd430603990c10241438e7318f2503d6033473150958316020c71150398472398c0c5815f207201d40de50398316388c84a818b02be08e47318f25013206f41abc1eb01a108e67928e63207242640c58e2306ae3a74018875b1d56016c78a823906aa3c8c77387150d6e1ab486b509581b2391281ccef91e4a398c81c818b1c460d5c74e80312129432e28486050a5940e67318f250316388c19d90991df20d1c81c8f22a13301dc74a50399e4a142484c43579e4a062c711903906ae0cec74a8ef9068e3c8c28484e50a5d0d5e8798e6f21ca3c9c0c58e231e4a398c3ad8eab00b6432c77c90391d2a0d5c79184cd09f63c7c2fc851b0e723e3483890e31dcd0d5e0c58e2306ae3b9c78f909f8066427c82950f3a072432c77c8f250a1e398c7cd83ff0316388c3ad8eab00b600bc8798ee721ea3c8c78f808307ca19fc7da84350bd6139429650f58316388c7928e630eb63aac02d90039e3e1a0601790a720061a02879d03921963be47928e9506ae06ae0d58f22a197062c71190cb1cde00bc7928e63212b1d6c84a8eaa9f530fa47d450cba1ee3c8c79290390316388c731875b1d56016c02790cb21ea037c87c867b21e6020a87ccf251cc61d6c75585070316388c02d9034a1ef062c71190f721f239bc02790e504523c9c0bf84cd09e23b9c01987450bf23c7a87ccf251cc61d6c7558507031643e471150f79e4a398c3ad8eab0a0e062c7118ec321ea43dc73790f9805e424a87bd0391cc6062c71190e501be3c9c2fd84cd0e8a43ce019802d1dce391404c8ca0a0733c94731875b1d5601dc77c85070316388c02d80731cfe43cc791834721ee40e2873c67b1fea439a87bc6ef21cd43d67928e630eb63aac73f8ec30e563c7a879cf251cc61d6c75580771df201cc73f800f09ca05fc10690f31d860ff411e86b91ef2098c2f58764a1e7003c272817f1e4a0a143b2475b80ea1d6a878c4fb0bfe3f9a0b0c21102c1437627890dca1df013c86550ed835205fa875c591041543a68638f28a1cf0c5478f424b80f2092c37250e5809e13bc116817e835706ac871c3551e2943862688164a1bf13c4029831686ff026c1bf50998316388c19d8341213214ba3afcf251f3615ec2be83ff097a12b43af90df1e3e10d41ed85d30caa175286fc5ff1e3d437602990bca1b7020c33e86ad02c93d561aa86e89e4b3c947aa50d989ba0cca792c18b1c463c5406c8e4521aa3b9c0198e6304723be48378f250096012474e8e6f09ba43641998f1ea1b3062c711803320de017484f4f258316388c78a80d91c8a435477380331cc608e477c906f00ba020c0c58e231e2a036472290d51dce00cc73182391df201747928de31bc219f433d86ad0afe4344755807521123a7486bc4dd1fe1435627183610dd1434e1a28f1e9e7f014479f46e9809a1ba2844c1a92111434628090369cc7062c71180d71cc5433e1ff8f9aa19b062c711802b006200bc74e8e6f219706cc27290c9845205fa859c2132165431e27086050a5501ee03d8fb8a177137418142398a1608e2859c4db02cd42b6080823286f70dec2a150a583fe0952367c6cf04c5426e1f29090a0df062c711906f06820134773509989c63b9a84bc4071e3d08e61ad8238a11b144c0cf506f8316388c19d8341211941a601e821102cd41867bc8266a0bf13bc0bf4fc3807e0cfc0b38fc3205941660ff82d504a94136220841aa09712ac7d8504385863d627cbc1011e713a4e08a80e682d300fc26e8333042205a2346c06906b3141c81b433387ca0c120c5c129031506ae2c39068831739fc0c58e4500820ccc731805f03563be403883591e460d7c7b88755011e3aac1ff81b71d8608f40c286b90bae42ac830435983563be4038835909e63ec40d5904c86b306ac77c807106660d641ff868d1f2e3aaa346c3ff0d1a3d1a1acce7f06b23aac0978e6f2066410a346c33b20950d660d58ef91cfe0ccc731805f1e3e3a4c19d83591dce0b9c267808d0dc208ec34690609d2706ac7498ef8835739fc1998e6300be062c72280411e3e101c82f906f1d5601bc7b8808f1e4606ac0d384f906863b0c74e83270bfe134482c506f880e017c020850720de3c8c84b86f11c5e0ff48215097880e0c9c19e908d9e2a3b9c27186e8a0df141c1a18766a0bf0cec73f84071cc6) (ReplayFast.packedGroup 6 0x452601986dd2292036462b514981b2312c093808300b2313a6f9c4cf027a37cc28d81e70e723e343569135180e303c01c8165060a414c60a83db187a013c8a3c22d020537ce27b913518810cd6019907106060e046f784e71bd20cd46f951458a76401a8a1c2ef05e20db289ec40710d1219e09e813f10ce21a4014513789d23762854c4f70be6146a75ec13d027e130c75e4dd987320c4a65dc13d027e42a250dc23f143531c62028cfe955b3dcc64e43c3867a36d201bc03718d63dcc06a8c9c81a3161c6ec4037806e0a7c15881e308b6112422b80d1226a31c489b8047008a010c1d783f507862ab46aa836722792ab61c28abb228603547b98c7c8787115c224804700860fd422d83af008a31c41e183851576450c6618aad1d2a32ea8a1c8e9053e0ab40788a8b227704d411743c3808e0f0c6aa4aad88b6112417b833d075e2ab289bc03701a244d414f82b103c631c47b98c7981aa302a638c45b0892301c023804500860ebc2c48c6718e231e489d8c4b18b2112422b8c6307ea0f9455d4c798a120d9c8638c7898e3312c6288c59053e1124156845718e208dc1fd9136a26b036489a5141827e0d5a89fc0c903e944de1f48219151d034615882a701a2445e7b981f49adf35bc0298047182935be610804519f1034601b829f0562078c2c280d098db120488b40d198da011c61c845b08a2112422b813f01ae034464f4c6d98da116c22483af1aca0e1453b48138a1a067a01bc037053e0ac40f1813d054e04fc89f8813226e07c40ac8029228235bc2c28c6ca2831e3c0548c6aa27f00dc14f82b103c6116c09e82a7089204fc1d782ef005205640f89136a27304fc0684fef85620a9c7f74037853e0ac40f180371ee644e2409c13d027e204c40a8028a27731841c28d54a2730ac415381ef226d436e15882a70af6432e7b981ee806f116c09e8449027e056401482ef075e00dc63588151adf02a43c740378892116c17783af2276205401b91390892116c17783af102a00dc62c803f05e2317426b84b10a220a7c2a68c79105e18fc86590c7035e0cec7f88c070d62017481f403789ae12c417882ef0a220a7c2248037070a35442c48d5d0a9a35bc417863f2196431c0d7833b1842017486d513b89620bbc89d8815070a33e40be81a9227b16246ae513b98a205f40d491398b12319a89bc13d027e200c4008028a26b04fc06b80c918911c6623982c50e311c4e202871320cd44ce0c78277038144c617a82f1083144be27484e707e544b60ad815903dd44ae23f861d0272119435f5129879e0fd2893c1cf03e944962da85c7098d448e23f8e7f22433dec24a511f896e12ac2e94e7f859639fa88ecf890929446e7c48496a233030c0a6869f09311a1e343872c889b114c226841aa22f053488ac69f0929444e1e383aa8acf1dc487441f78ace08ba0f9c1f7054a07ca888c18f04ad443e0c784f589ea07c220ac5d9082944362318700a2170f5c073510985823e3a883c11b04a94416166848d0c8d192e247864a9e5303a4794510388d618ba36cc61d0bb607f436c86449e7b02ec79e5101831e094a87fc45f0862124273fc47f1cfd43f63b8906e871b0dd41c64415879a109c20a50fb8b7a18ea87cc199204d40ee242903aa0df122483750f78ede3aaa87ac2b90b4a18b23aec4910dfe1d72879c2d70c9d43a624582cd20dd439e22683aca1c70bdc1d450d389d242f2866c45307591b6e36d8386a043408432250bf82020fda84bc183048d3c5615c8f150c5942563b88646a1270f4c07347098d3a1c22837c5710c8d40ee2ec8644a0730774817c4eb02fd400e7c286289fff0aec23785450c5d3f1e0b58f7d0c66077a7bec16b04613dbe1e784189e7740841234f298b2e08ca793c07500513c9621584989e470b343228f3102993c7e051815f03b93c567b7821e9df30aac0ef4ee7854a077a761c4670b3a18b2755c59d1c953a7616881f48d2f179432242218d2e088273fc5db0c890e261c486fd0d311b6e36d876c9cdf139c2e78e63897a1572722c10504a9388e0c781ee9bc719d41de417b89ca05ea67fc05b068a141c0418fff064d059626e81648ebf0f9401e8f7d060919fe272858f808a05f224fc35f19fd08e685982130d9d075e27090ca831700fc8598f8320a5037e024810280073c9473181d721323be411c80030cfe3b0c3af858f01be14240c58e23010619ec2bf849f0af612b4146852a8cff1d7c33f858f1e4a075c06f80030a12062c71180830cfa1ab485990e91e4d1d7e7928e6303ae426477c818b21a6388a33fcf251cc6075c84c8ef90316388c869800304723a740c58e231e4a398c0eb90991df206a475585072126163e7928e6303ae426477c80030472062c711802b006200cc017802d219a3a747738e6f1c8a3b0c0ab81a905de02648378eab1e3e1cac73f80731e75075e00181d706c23c5224fc0df1cc63c940f583591d55075e0c58e231dce00cc19d8e6303ae3be424f807500e63aac73f850721ce19fa24fcee703ae3be40c58e2300660cec06f8e63093e3a7426e90db1c8a026433f867b1cc6163c792467f8676037c84a458fa076032c0f58eaa893f3b9c0eb8ef90316388c019800304720cec06f81a9212a3aac0f6c67b0a0e40d20ebc00306b63c5206fcf2500061424731818b1c46015402c805b00ba)) (q (ReplayFast.packedGroup 6 0x1543408cc9010619f47c6830520e20f6c8a38ddc8a7f13e41e18d61099e14fc06984f9193a01741e18d610066034419d906300ba15fc7b98075206e349229fc05d0786358401980d1067604fc63580d7193a02c47b9838100ea0c0c69290350dbd03460688d610787366c63080f481a303441e1807500de327406b8c34878703441e18c350066314c6928c351b0214fc6da4c53878630d4068807718b914fe29f8ce900e631721e1c3c301a20ac422882a708ae01ac038806d03de36046748db50832101c58c43c3878630d41a58db48787034403883c31b01034601b8c591b92314c6c08e9501a13186026839b2035314e62c8dc91b3631fc1cd8d61067e0c64158829f08a2115c09f8c61186a01040578db50252077c6748419227a314a63fc2b1053e04fc05880b50096077a62ccc59186a31867b98c5d81ae327262ccc59006e01040474c5985620a7c09f81b502ca077c02080ae98af04f409f815900fa00a2629c13d027e3252628c00f006d313e11483f6989712340a64c499b3e434468e4c0788de0aec3174a09821e1794678486780fa4232425c46f0c5d20de128823d14111d5e3ab80f68c63143c83c43358732078a098c51120f103d619a80f501aa035c60340f5866a059407a8c07189201dc03a807318ba314c627813118ae318c1a2872a826304c4631853f880e33fa098c02f0262312a07ac33501b2302c19a80d9185a036419a816500ee309403a8c190a0e054417480731826015400782b1053e114422b8407083218c40988c0f01ba00d481b86b70d761a2429f86ef014a0c9c07a88ef06760cf41ed81e321a63082318c0d9066a304c2038c190a0e30a40b2805505620a7c15382ad183a094411e83fd123e1aec05486ef15462e2419381e3067a0e64610433582ca01b4037807100d618c419a8837080e04d4097884b01aa32246428f4918f9212e62b8c531e92312a41bcc5d01aa3242318cc4f01aa31fa19acc6301aa325a0b2cc61066a059401b87bd011a18c20b2c037066a31843de8631053e0ac40b281dd02da32ec0b781571d7a20dc2a984c705e206c40da81a702d6114415382ad08ae04a40978f9f18ea094420c88650f3e1f0c425885910ce03c40878caa82cb00dc19a8c610f7a18c409e813f02ca055c02281b500520bc463a880e82cb314441b8381006e0cd463087bd01aa316463381651bd1319e7b98c8282cb00fc26e916302c9316662880d5006e0cd463087bd1ee6323464b8349067a32647dd8c9098a300dc19a8c610f7a31646288c6318ce318c62c8135025e315c0b48c4a98cf0d2419e8c671f763172657c41b1e8d20de01b833518c21ef43188089106d31d66578c75067e0d246bc4caf9aa235741a18d5898eb36c46be4837827a04fc41b84b1096600a241bc037066a31843de8631056204f414f813f195e00a425f8837036a456a41bc13f027a32bc01484bf006e158409f813d195e00a41788cbb006e0cd463087bd0c620ac414f82a703ba069c66188371aa234040f88d65227231d46464cc385620a9c66182f11afa0ac415381f11b9a44e464c8c75877220e241bc2f105620a9c6b781f1106e0cfc63a4d6f9976340615882a719873dcc0f79078995f00dc158829f02ae13048ad47bd89d2011c1b18dd88c630ac414f863102ae07743ed4631853e0ac419a8631008a07748b287bd008600ac6578c4b196e330c8708349119a1ac40548fbf217532be22b844900860fd4022829f055a27ec46680f1227627ca3dec043008a020422484571ade32bc68083f507ca27ea318c13d027e18c40144789880e2252318c4b122ba05fc3de8789066a00dc2a2829f054e0ab413f812f0fe608cc17184650902125c2cb86330e461fec79b82bb0c614576158829f03ba45726d8c33d1b6145968b28c671ee6035464c516598c20cd401b82b1053e0a9c26f83670a5e14242868cbb03e201140ee89f0a2c73e0c181516184f6441a83bc53b20ed457e32a863aa22f0ac41539116992b055c022802898c3318406a8f731929457609e813f0fb61f74014515b83ba15828acc21313e5455e14181b8a2ab31143198c3c9b730a7c224852b0a5e36e40dc51538b5a16528a6cd930696355288bc1f1227141fe016803318b10cd609f907f066931e61dc8fbb18490cd619a8c0705620a9c88b913918f144d610a8af89b73182c304863a866b00dc29d83351b7244d460380d52282302a19ac33518ce036461850db8a1215da83fc0c920fd36e628490da994332841a0834b1af132866a883451ab10cd601b82b1027a0a7c09f83351b7245348a78ca103ba1c7a8a7c33b1d2a453c8a8c34f069a35628a7cc25067e30828a6cc29066a36e419d83471aea42648a5c0d7192936e619a8df3069e161c6dc4c758b0e361219ac33518ea318a38fc4e90e3d31d606c8c74a293161c6cf507f81ae03646244df38b0e30e263acc2d066b00dc158813d053e04fc19a9135180e30842748ca103ba305487085870d5a30e439c853b18ea17e461e8c450c66157a63ac13f027a328460a84d1205a309463a8c289bd33dcc6464c7586aa3a5238fc39920fd0cd66f985f3188200dc6f985f30bfe0cd48a486df0afe161c6f4871f18e937a66f985870be613ec63a43358be6161c33e8f8d099e0cd2696c05d064d31d609f8d2d1bd231d41ab80d31945) (ReplayFast.packedGroup 6 0x34146ae8c7d89ba31f2624c3c3203600dc09f80af0aa607b402a806f00d63fbc1ab45d18786406c01b813f015e15642978085006e0f0c0f6901b027e02bc2ac852b0ba214bc0db8f71193a181409e845708a2105c15382ad04a604842f580371912312264ec29f054e0b8a64ac13f01620e046aa84cf18fa06323b9c0690ee531f601f8c7c990b01a40d04c5d9842133c01b81ed005601240258c0f182a062484886b10d5a0fa47df8739187a146c27385eb188a18cc01f84dd21760c141c083db20a9312668e818d1b4e34e46708d751b46140c7f24357806e04fc05781db031a35540c486ab0afe31220c4c03f21ad015e07a8057067600dc748914d006e0d5c0f6405786ae015c07a81ed006d015e02b8d7501ea062480a914a831301dc8a5405781ea00dc02b8357190a31740188189006e0d5c644c13f03b602ba62ec031006604fc62e907f19f20e8464e4c8586ae00dc07a81ed190a03d4644914b192301d480a4c8d835214fa644c2b1054e07c4066914a990b03d401b805709be14ec642855d0abe0e840ed8189006e0e84284853b0af632240f5914a991300dc1d0838100ba347465583591eae42ea0c4c0810311321601b80f506ae04fc058855b015d320e00f900e98fb0c0c7c18ff098bb0d8489b4357801e0594025804d0056015c15882a706ae32142868c83192a33240fa819f035a324402e8c8918fa32340418c970cf63fd462e4c7d801e05940248c7c9913035c6444c97993240fc3584c9181ae324264ac00f02ca01346504c8380ae3214286800f02ca005c01b84df0a76320c8034c85992e003c0b28015002e00dc02b84df192a003c88b80d71909325e1ab800f02ca013402b803700b6328464b8cb70cf615fc86890370a0e361265bc02b0105325e0078165002a005c26f8c958a7614242638c83955a14ec64a857686af003c0b28057010200dc1ab818318ce01240268d55197e01348a6805b009600ac853867d1f1a063486c8d928af3005400b84df0a76131c2bc8c95155b1574056855e86af015c0078fbb19060d5c02b850b001e05940258049009a00dc64b81ad155a36aa64cc4dd20d1325e6aa8cbf031a34e40b48d929907015c04080371a3a319e285800f02ca012c26f835b1e8214ac14681b886af003c8628057806e03d402b833b1d2245441ab466f82ae012c014405780ae0d5e07a8357001e035c80a8c9886af00dc0f68d9680af03d40408037027e015c178866f005600cc018802f18ae32ac1ab80b7193e076c0c4466f80ae03d43378c8318ce325c64182f118ae45040268c8c98cf03d402b866f190600dc6338c9f2291319e6338c8d81ae323264fc4e91ea9320e01b8cab001e406a337c05701ea00dc337800f00ee07b48a5466f9906015c3378c97806e18c615882a7219618c2337c0d70cdd320e02b82f101ea315c0258c8300fa020415882a71ee6327a641c2f118ae012c024807d228231f406b8c832136325a63ec0d718f9327e0fa88670e7e09dc0e14c67817619be2c3845b08a2112422b8f73193d0d5e67c8cb709d614fc0ed81810452070202bc0f519d2015c0158033198600da02bc081006e04fc02b80b103da02bc1ab81db0dce19bc0c44357870231ac65540578096003c02b86ad0e36035c6334057a13a04fc02e805b00ae34641ab8c908cdf19bc38d4ce981ea00dc22d84510892115c06b8587193e367c0f68cc9801e3dca661d01b19570e841d28d54993b076c05b4c9588a20a9c15684570b2a18cc3274c6b899e0c0a62ecc8300c6342a62cc355226d31461aa8bd8986b3e643174bd987321c5a29fc04b0a7d2ab626f87898c1614b2340cbef0ae22f62335c66b208914fe27581db02f90f0e007804102c907b61d0901a81bf0ee47c5899081a304f409f84bf098200a201bc0d11b3600dc61a835d1b020d9c6e484f91b6a0f0c6b081ed1a12137419d80df0dbe3e347fa8739062a40b467485ff025a350a06fc0d11b3600dc61a835d1b020d9c6e48db5078635840f68d0909ba00fc19d813d060a0ccc1ed8cc90086040c099820d1a8617fc7e140379b6a00dc6c0805d078635840f68d09007e034419d8083006e360433d8ff51d1e378201bc3c31ac207b4684803f01a20cec01b80830a7e33240f68d0901a20f0c6b084dd007e0cec09e867d1f1a1ab4182816707b6083408180df18a100de29f8cc905e2015402d8d2518ae012401b453f9b3603441ad8dc91b6a0f0c6b0833b0d02015402b8aac83db07b4007804b006d07b61e18d6101a20cec6cd853f1b920d9c1ad8c351b0200cc02e878918b243940d481ed010531666cd80d10a7e37241b38c3506b6360402e833b199231640d490a703db07b46924c5981a20cec29f8dc91b3636d41ad8d8106ce30d402e878919920f0c6b083e509ca05fc1158d431bc2314e2fb87128f1314fc6e480d11b3636d41ad8d8106ce30d419d83c31ac2377483886e70d06017432f453f82ae0f0c6b080d11b3604f4228844908ae04fc29f8c3506ba36d46c08c531bba0fcc1f18c59010e04940148ce922621e2262ccd9b01a214fc61a8db518a637742fc83c31ac20d746c084f918b1314e0688d9b0a7e30d41ae8d8109f236d41e18d610cc6350c2ff8c5318b3079c6644c53811a439229fc3c31ac2133c0ab80d1067604f409f80330a7e360417880291b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x43143118db8874707247a7804102d60b0c0ef8193025e08bc1d1853b1889439e6008bfd0bb632fc0618bdca1b3435c0b588ad0586188416990d90372070c5a481c90322077c7a7854509be00ac8489015204543660b588ad11560b0c86c812f011202140468235045e138486382ab0402302c25a8f4f21c300a4055855ca1b305ac45688ab058606ec0978089046a08bc15582030402302c7a783c30e2a2d2286bc2c305c60b445a450d38d2a050a865c1c30c0a0ec411a82030402012438a90c582d6149428f8605098e14ec3374f319e624412848c2d92121430e1f3862c97072e0c28c8ba4a17f3d3c155822e833b1cfc0ce8079083942ee6b78bdaa14741bc4e846458c8a051a84ec1052221426e2e18fa9820208d21d1cfa9074608d2848c5750ae636e2846c173046936d656e84871b6941d683a857882e305c4117507f9e6a35bc5ee507192a615e45e64645886e1912836c121026d41a6370841ca0c7046482ac32d0839411679a8d6f17bd311615182ab188940fe798814aa06b39140a550278886114c1d7500f9a3a29127f8c19b1ed93cf68828f3d18953fbe0518fe58c5e3d8c3184fdd9e6e1a5423786310c5e028c2a290429faf11048734fd38c4a073415a4fd1858605e42e082309f8701ac0474fbb8a2e07027d4c1790b8208d24ddc9bb13a20c6c4ee4f9586360ef27c5c16b03753e0e0fd86d49efb3cdc3174f57827a08047a24f4188de0aec79681448a47148c2e086129e5b3d8c7254b8b924215e45c54f29860e44a2793c5cd04653c8e6b7893a9d7b08d464f83f89d170b0c155822303b9388e05186309b6b2a9456e8db5130537ce155829d056236c26f4c2ab053a08c26f0c36f1bbb0e641b64dd98a52185a6e6cacb0186260a4a1c2030b2919ae3358caa88cf165c2e1862d1c96119c4a14dc9840200a26dcc2c31e8a3d6c10184c69b3f07c46cf81f49b6b043c0a54db19eb63f7415a4da39722030c4da4d9f80ea1b926cdc16b0379032e64184c7004a032a684c203056908de68482369b2f2cbc06189969b0b29142bc88d89b03013418b4d7d87420f126b7c0c3091605326b2c575098d35860e6837a9abb392c074859707f135562b9837a9a87043c243814a9a4b0c1c68c4d1d8a9a440a68cc10107f1342e18383f89a130aac0f24d0582d6070a680c1c903bd33fe30e8fd686b30cfc1ac41a186ce068267cc47d223133a61a290a299c313747e14cc9867e3f42068c4cd01a1330e16b9106997f123479143b185863df2199c34f0761058601d8160807b00f419941c782a6071a336c2eb0cd90de617583788ccb0bac3324c75891a31d234bc2cb0d2d303e1628c0e8c630aec3184cbb88ce43d265bc34b20e132ae01e8fa899431394876471d80ce1c720c0c4eb03010a9e11382a680a313b40284c9f80a641b233fc1b50cfd0d961b28f94866f01f419b4c9d80a63a2a646c2cd1e6a323264ad0e91ef6126a646c48d0296041420d4c8985b215d40c98f6c98fb118424b4c798e2e3a440ee4c75859a1912633c2bb08de1a5479b81451e52392a632c5971c9609543b181051e59318e16281010b9208ca62ec18f204d1a5e242869698af123479a877102960904322457988da15e2624c5c307ed31161008714987311ec23284948eaf3194631845c8d471a8c0a54093812600d43ab4c318902187424b8fd70e4215a479a902301760532614c495183b3dec3224c1985aa388a60ac5c3217d303e2de863898170aac14d816b03bd1c560f881f501323c9a337c2c31df208c2318c46f028d17462ad863c8af302a40a343a38b62131a0c0c04b03b606021cac395074611721e1c4e722890d6601984cf09f2020c3a2867d0cf63e347fa8305084e34b21abc03109a21d12153c0e121d507b602d871480a301447e941a18a1a430a0cfc13d027e19ba098c50f0aed034627b85ed0a3501862fc851a80af16ec31d403787321572015c05706ae30a41e1805706ae30b407a803705620a9c2e8806103de07d40688c31026230941788c57193e00ac024804b1842453c607909b182904c602b835701a230c401b8c2d01ea0d0c27c81ed009a3172068c03707860ac4153806103ea14ec0f785d100ae0d5c07a83a1185a137c64690d51f76157460a8c21184a00fc19e909107c64552030c5d10786015c1ab80f5006e0184068850d191a04c42bc81ec826314340cf81ad183a03d486a8c21182a05646058c2d027a04fc61c8c79188a04c4612833d107205a40148049181d04c660e90d518421434616829f08920ab422b82f118ae0d6c02490c7181e0fd41178c3d07ca44d2068c05706ae30c46f98061026200da030c5d100ae0d5c1e18c0b185a00dc60c806101a230941ac86bb0dde0684618834320ce31020d0c05706ae00dc61685d10786302c60c806101a2309407a90d518420cf40d090771871034607a83a10c6230e42c38c3106b60bc409e813f09be142c63380d1005215740ab8db88ba303d401b800f03d90f0e07a80371ee6003c0f6805718520d5e2e88165078600dc64483570676406c1d2838103da355463e818c8ba3021c1abc0f5078600dc0f68c891d22174465d805500e201bc0c68c4918ea14241ab4c49a0360e0463e8d548ba300dc1e18e91191207b42e88c49011e32541788c57026a06ea64ad01b006e0e046448c75192a) (ReplayFast.packedGroup 6 0x452e34a8144a107014c84151498d2a3cdc7a182151c95451e27085cea2830b44171513d8b7e131a82fc1e303be012c82f513b80460054058513985ea0bbc1f95045809601241174d658ae635925c8c5110aed05c613f817087472e445d44171a08a0b440b882c51fba0e8a89bc025002e02ba89ac48d059a052a898c2c50b9211cc31f4c57859a315a896c12f224d312e1668c4aa25311c41d7845307f5449e0be8045045d446683f8692a1471394270823497bb1a4c79a8de917b905c613f8170a11b15a405d81f2a0e70f3c7e3c3071f3d3eae0ad815903e13df624786529e5b07d464881f082fb08bc870817c84873cd46f4824317bd390679a8e41175227a46f48bde9c831dc45c882cb0486428a71ac4eb0abd0e8e1d18c65a20e260a56ac62520e507a60f48252957f0f3c238830707e5209e0678bdc84871dc4632861d059204ec79a87711896090c05d88270da924ee067893a904f07140fa4171a08a0e8c0b889ff05a207fc8804171a08a0b4415e817101ea0b8c7e3865d0c423d6c1d189ff15ca2a9455f85730aea2b2c1d188f1104e2b9c15e8ad5130637a43508f3718ce392c1018597211a131a6f4c2c91add2afe1d18fc702e203d44ff8e3501aa2afc1d18ae711e20aec7d58aa515ca209c82282d1057a0b8c32e86211eb62b544c182c91bd208cc11a82ab040605cc0f88193098e2b2c6aa8d6f0a8a3df26f4caa5059237a45734e3595ce23c415d8fab15ca3cb4318869d0ede18bc2c28e350bfa39027e3c2bd208a0b44171865907463f1c06a8ae915ce2a9416583a311e23eac15d8983207f312c35086a71e6e1dec317858522093f1e15e904505a20b8c32c83a3207d090e165848d18ea090c0a54171857a411416882e30746028c7e3865913fe05c47968597225240a4057912d03ea009409f85730aea34242638173046a2b9c5728ad511e13f1e1d180a3208a0b4488c9129205202bc89385691f8e260a81fcae715d22a944788631059640fa7e3cae715d223c43188fc7220934263118d08a25301240258234a233028c1d185971e5905c615581cf015e01240b8511792a624842ed89569e5b2b9c79688f0a20f2ba40678acaa20707d40f785110dc943f616285bd22bd1d2e238874a957f23c40548abe90f70f5c22e487990f221ec01450f5891a0b3481acf352069438611784ef04653df67be86a0a1af06ec0e1806f1f4d2cbe4cb80cf165d41161d18a7ea07f1a4c3b8906f15952b56074810121d22b527e3c6770ef537a62cb8e4b0ec63cd47d2814c915f11041fa48ab88aa111c1fa483f8bba0f34351c4870d4519be035806f03dd171e08b90f88b6b0aac11281de87470e8c16188af04fa05ac2da82d103920b8c7e38f4f03be080c2ab855b0c6608d4824908f03ea07bc01291448b6b0b0c1d188af04fa05ac81f82e30cde07fc1d8822f1f8e16d42e3815b039a048c87b8197107e131a337c3a3115e0b0c13e903f05c605ac337855b0c6637a411a88ab1e9d19be0b582c31816077c337822f039a16d42e3812f0372070c2868c831f4d40fe0b5827d05860a8c15282cf045e3f1c7a785d1115722ac09781b89dcf3b9c17148af84fe22ba7f7c4b9097e15da457c3a30586284c16882e30cae22bc5344fdd8cae0b8a7e8c0a902850e8e1d182d121c1368e15d857898cb15a4882494385763d0a455d08f00323e9c097850d038516c61ea85b1128512d6302865c88cf04a420e43c3859a123481f9104874709fc23390e1115612d40e482c302d6077c2a2802b03220b8c7f78f4f02b21ebc1d1865d0c4240547a28fa104060f0c848823509be04bc0e144b5a1c2119c6328199096a0b0c17181590cba18843f990d698cb22ac7ee90e0915f25ac0678a4e896b0b0c87082e30cb2119c0ac88ab096a06640cd88af0c4a12fc86b48af83fe3f441618255024608cc2d884c70fa21ebc45782cd091a31925c8c9b51722368c79944b585860b8c32c88ab145a29a416590f488cf09fc16182e3096a0b0c87082e31156119c8708f6d039207bc82288ab039207bc03990f71fbb25ac51688d9149e0b2415d8d6f1fba1a82822c65d03920b0c31080c91ee6405401281dd02f24242798c2cd1e61119e16182e31e06196487e89e91752255c164904508cd43f67b6856921fa119c3b89105136a0b2c85150fd924223141648f30a1ef07fc12850f5949e236487e8466a1c309fc8704fe5857611bc7f24f2d9e5a18c2876c7710d2d43864558a131fde240a85fc5cd046112d60b581b9096a06ea7f7c16b05860aec7f783b1045e165c0748e4b1ec63d0a7f7c46f05760aac6058f4f0a8a3fba25ad0bf02d60b0c042808d025e08bc11a815d05560804605860509c23d3c29584b9096a4382233c46f05760b0c34987631e8618c4233862f01d2028c11985450556078a85fc16b0586010c02090bea1d30aec7a1869d21ed439e24382cd0d2e043c81f500f857636147b1900ea1b301040ee48ab84fe22aa86bce651eae04fc01580f5005215140568c7e9e6307240f78f6d017615a47988c4a915722ac53350cb83ea07bc28890c580de1b92455c8ab02d643140dc818f169143160b582c303fe3116097822e9157279c45688ab174e435c86c90e716920e8e16881c91e9e05ac62283a3219531160b582c30392077c2a2802b03763db4292851f0a76)) (q (ReplayFast.packedGroup 6 0xadc0e4814103ba057c10d907f0d8105065d389e705920adc05191190281284e0e486211426167c7a8876d0cee18c405180f514d1284e8a78f3513cb27945d282c9217526d616981c9057e063c1388c190b2a444412981170252057410380c9202a44cc0128f5909be35920e2c22105a623c40e286571426240e15f8db4838b284c11088f1136a07144814a6985723d940f186c50a8a1da4315439788e211741cb83fa838b2d240b881c515f9265e79a915e838b0aec30d8139057e090c5a38997161e167c7a881fd0592097c3b187690eda1b543628677038a2d9a0f0c54503c127a62c885ce936b240c0b88afd044223c44da8b49056e0b4c15f827104863d8c8a489570d4229a43188f4301d2085457482ab198603544cb8b3f090e27a2591c11704a92ba615f82d30c42028c07a824302e2077415a816f040e173c6cb80cd166e2c8c72c8d0b078d29a634e876f1ea22d1a4dac22111e226d45a4827105a60afc1558cc3056e090c2379167028e03545a38997167e3d4424387631e6a27a67228148936b08844788b49056e0afc12182d30c4245c45a34957857645421d1c0ad03b9090e169865915d1088659788f1074629a40b88b7912ae0adc168822104862f442bc8e410d251a162c983d70415090e4ab82d1057e090c1108ba9197e05c45bc8bff03fa0adc2ad87071a02165c0af821d1c821b02110c243057e05c45bc8957056e07240c782711832165405d856904421a145e842218392306415b855b0e0e34040f1859702be028c80a806b00e643e40fd813701d208840a04243857e0b440b88b7912ae0adc60089e9229e26d41218ba896cf18c478f821c936b27a4600895704e20afc8a78f350392306405d8bdf091640fa1d1c8f1165e07240b883a311b2288c15b89b512d627146c286931e6a3fc24e8c28b05c52716163855b20be1c1a4ddd05f0c7126d61d18b2f11e2299c4b588d912770b4415f916a904f081c12947d1831e0b547984595831e0b547b643d987b216523e7c3c70d93397406b8e1c8d8f188c10482b4898312ec26085768c87008400980b087472cbc478817105a2209c1d18915118a254c27a82cd1e62248488b818303fa097c79d8c748747209c15f8e0705a205c43e7865d07462d9c4d443a383920adc1d186430c8a1a4c838848d1715191679a87711e79190e15b89b513ca271416581fd04be176c2bc86930ee21b2432182470ad2060c7b643a3856e156c3838f591a02165c051815f0c8a0e8c067848d17b5191615b89b513ca0b2c0fe825f0bb6087436086c70ee219dc32247cf904e0afc16881c902e2063c27a827118323db44d480bb0ad20adc3e789c50d0b02a42bc86990d0a1d0c06d8081226606e428b816d0b1640747af47cf857e381c27a82d1031e3db432e87d10f9e3dac2ad87071ed240ac2e94827904e24ec4624827857e0b4465f8171104e2ddc8b589a8904f0b4415f8cbf13760adc4e8882713cd2746720914e93770b4415f8289197e07240c784f518323db44f38569229e3e4405d89d109120efc888811b025226ec2949132969715140af8d00965f2cbc5a5502b859e09c48158113022e45cc0f181e102da404a815c25704aa0654155917303c53e962dd87069b9b3d0c72580e91b993d8e8aa8f6319753ce60b6808903853a060ab8159037539ce32d827505c5015e23980568fe309cc3f84cbf8cb62ba2632c16d015a078253fc041016127fe102825491e323c453f89ff18ca0b0432b8e06891b176c2464ae586760f1a36cc47515c91236165825f03fa04ec2468c75197e1b643bb80bb038a1b2c84b81ee96cf033c5b34bff9752097c5ff4e0785a236d614382e295d30a241714ae7858218ea572c5550b7218da329c2d70ca52b2e23a863d0c76153c2aa902a9307142c26348f191e22b9a0f4c18f183207cc15581e891e3260c47844f585aa063c1388acb0d4e1dec882856909e92b2e13882cd091a312c0a580bb020a460c60c4aa585ae1964327498393062ba4552817115260b246da8ae50d4235bc5654db594fe27fc4c18ae9154a441c16c817115260b2414486591fbe36d456e86a1021e1a5431880d9229239cc0948e069b9b165c79c4ae993fe29fc0c78271130605c45498ae91d022b943508fa51b9a40fe84e81489d030b3c32c8e8095d3260c15d846f23022ba434982cd0c62035481f5183855631728c0c98314fe09c416a916d15d145fe2829036a2930aec8a4517d840a31721e9c3d307a2082a807c0eb01de0c923f8c7f113fd3fc61668d6f149d1fc646c896b057e1fcc3f8817114460b3c1718a13039245ac53486210cb2403c5328f510eda19dc31880a301ea3d6415a85590aa6081c6b28ff1098d45ee0cc81eea2f309340f7517783923d640ef804b22eb13940bf5173815a02ac0148fa3040a044c84951719ea2167c3b4876d0d8a19dc31880a301ea3d928b7c12f06e145b679a877121ea0aac79e516b83923d843ba86a11e7945a62b4874ca2cf1a743b78701168d45962cb8610a2c716fc2d78d64a2bf37a45b3515d9e863a148adc2191c9528b65168f610d4237a45275155856e11a4078814495cb3cdc5724f61857611bc34a8f371ec13cf61668f3ca2a3368c7b18d1c9a870b246a14ae59ea22b928a7c2bb08de1a4c3b18f618c623d84317514d859641ba071c0e30415) (ReplayFast.packedGroup 6 0x188487885870262351a878c2f10c4a188c0ab90f1098e13cc2879107222b161c6b35107899e161c28d85f51bd543e62c38ddaa1e313ac27790f109f6162469350f18b123ef46ef4d459a8a441c87c91151aa643c46bd5115a22a35b48578d5aa22b01a426790f10e82370a883c61f0c4234dc69a90950bd619746a7510189f213ec68d50f99a36345c69785f5212935166a285891a4e1ef468f4d45a17e35142c490f9215e360c3de8d76a1f3000c3de8da89a8b353485484cb1a8942fe2c490bea1ef161c6c34d459a8a1ef469d50bf9b6e1ef46ca50bb9afe357c1a08c32a13b133c2668d68a13701bc02281a7011d425e2a68c34a12b133c19f902c837b142428881bca1230f8c26c85aaa0ff101428185e8a0eb13ec28d5071855645e282dc6212121402e2408463165d3f8e2408c349de70afc7b047518d2a3cdc37f87118ea2392a251c03309aa0c1221ad06b080e128c21a85ab0e8e1c4274ccfe31d31388671080d91c85387670e8f05068a3bca752cef31e0a0c647524eb38a0e402a757ceb3067a3aba780ceb1067a3ab2752ced9067a3bca5cbc18d1e0239ec5cb8ea68e931d240b34ea39d4a0cf47515041878e3c12815c3c71d81408624084971ef631d2789cefd1e260f8c7684c1d88fe3072773c47107e53ade15f8ee69d1b0af475b82e29d133a3419e8e88846f0b0c0b58236892311bc2488f851c9540660ff826d21593fc63a1872680af196c02b4fd585b219322a7c5ff1e090dee2a7837a9fa315542e2863e9f870b3481d4fab84e63f727c5c47b085612526ecc2b7028911b62368fd09aab0a346ec435980ba0d62674c03119d126a616389a8924309dc49043d983a23552158c20907b10a7e158802b0a8a0a7c0f14c31859a30c238acfab0e293d962f790189ebf041482d469180d21a4261ac46318691b1e09e86c69e870b241668b149d7311fc75c84949e7b08c479f822e9e77046c20e4f2f88fe12044b84f27850a426a791c429085e225262ec0f918b926ce73f89b29e3f1e9c3db859d0f653c2e23f848108f6278a77ccc670c620aac7974ef597ba14c2713c0d701aa37da5d3cba7092d387e28984c69c27120488d4dff8e46125a6fccdf91bfe03647134bcf874a2f3a5abcb571ca538366e48e0d1c26387a6fcc0d501ae37e276dc453088a0fda1b8c4e906e1307660e84969d7342543904eb785460a641184e4182ae3902749c46308c22922496c46308ca24b2739c0b102ee3be48224beb84062faa722c2f5082d19e633c8c4a9b93372476d83411de939060ad81de9c270cfc7094dc9868e0d347634db58a8a00aa62ec3d718b9365e08d90f69b0b13842728230849340841244d81859e0b4439f492f88ca118422f892e97f3176c48f45b5858616d25f4cbf9085610c45f44bf997f2108c5f74c2988fe30a25eec15717b932fe05488b6992f120433c81488b1f13ac2c74c5d84023a4a600c481222a05225ffc5cb04612ff6231846508c224d25f5c5b71d0d251e231846508be251a5efc695028d2f760ac81b897b73ba477d83471c2d2f46274830e979f13a46c04bcd85ae209a5dbc4811f312ea60388045011d2e9e34f814a974b120488a814a972f08f411c4b8b808a3f0a5c1c13504692de6039807521ed2dde7ad8dc905692d9e1418f8a96af035c70b4b4b896e12ac2e64b3782ae057459b4b4980e601ac09b4b4782d6455a59bc4c5096642fa597c4970d3e053257ed0e11e4d2ba637f8498882311ec2084a698036003c08145af8b5e44f2425c07908311b2e239843b0c75078615d86951e6e18c442580a303c1091e3658246822f045c0cc825694cf137c7ea4a4f89de173a522c033192d28b68208082944713bc2ea4a1380f23e9a2a0c54103c9279e275817f13cb004400780c89377008400d80c6936b082c15a49a98aae16e431c499786da0f1a4aac27305c5254e23983f29243044c8be49158b8642b2478c2d113a1236616a916c918b07ec87a47f18336095a3b1c2c1059e39ca02bc2c100ad1b0e13c8c5c843f1a84361821e8d8306bc30a469985aa44022e8c2c70ba10e8e0b683a28c5741d46b74601858e16b431d43d3858e0ad21d6c66708a607121cbd15b1e85071623883af038a0eb2110c4eb0ab9086e2ee84270c01071618383c6828308844788171057e07140e481410cae174410d88d91446293c52282b708da02a42bc86990dfa0e342a289ba84370b4c481414191e2071411082bf02822364533896b145a23c411081c502821fc45334141857e05c412189b5028224544a98955124223142cf81fd04be0b2410d8f351e45086e15c86c10ec608745a5862a828326d415f817102822ddc4d48b57132e453a0a0c9b505a6240c15f82430392188415b82870282086c5d38bcf13ce2f742bc421b856e086c2cf8f510eda19dc5c58631014603d412f8a688437255c5e6414199123dac0a0821b17fa097c5d3421b9ed60adc64481c90c4205c48a78f631e6a086c3b686770c623d0c05180e9042a03d415a89e913ca097c5cb8d0b170614ac1e38f0a84373d444f24141839218840b88a1317fa050407480f117d611c410d80f51eb20ad44f483d31a160fec5db852b0732146475b421b8392086c22b8d391f8e0f1a10dc4710c420ad44f483d31a160fec1cb852b07360e943248eb882832e9c4f382c903fa))) (q (q (ReplayFast.packedGroup 6 0x60461f81ed212a146c613833b0b0e160461d41ed8bda310a0c0c0610a0213ec0d881850c46187c1159171149d018628081b103da1adc7c68181114214040f6857f0e6e01841a3858901b2189430f83a501a231cc1998dde874b14042c480d90c4a187c0018c770667076c71a4181836214040f686bb04b215fc39b8061068e0ccc06c858903020ce463983a51d35060622c844f088e1154303871f1b6e06043ab471f8bd20c6428081b1036605ac1d285ed0a2a000c38f8da89d3706046ef46078a0240b42668dbe866713c4311861f0456175452783f10c0e0ccc6e3406183da15fc39b86bb04b21adc7c685010362018474d907a86670ccc66a4e9b9d3617a2030c06120f7228484e805b20f645b48abcd690bf2356a83dd075069e0d342c391789143188c30f822b09de175452783db0c0e35cc377c4cf069a41ea030c6230c3e018445086ee80c3188c30f8061114308ac52786071141018627d915718a22f646c58d7b067601828abcf5506aa3dd62c48d829eab13c415982a1088e115486e86e907ee078c8b94e9b9aee143c88b4b0f8b024452450cb0f22fa3642377c4cb099a377c6d28c511b15159626786230c3e08ac27785d5149e0f6c2f583051eea41d21d2c4f10c4a187c115816b1bbe31cc1d285648cbf08ac52741ed83da14060d881b3030a30cc69185010cbe17a42878d7f1baa1bbc35d88a08ddf1bbc43948a180b645fc6ea48739d1e36ca32fc1b10366357c74d88a1030a30cc14180331a46016c311861f149e37448b580828a03455c74d81b1036606146198d2300b6373c86886bb04b2140432f8d5e8a03348c02d8dcf21a21aec06c8c690dde14042788f551b6635fc18a887319cd45ce1148c9ca2af06c40d98d989d3706c40d9818518663a6c6af90a1869636ca2c0c62505660aa4310850f213207bc2c04e9b836206cc74d8d7f10c60a0c64e4e9b8366061461988b3868a36ca450c28d036121ce69182b3055207c46e78c85193601cc06c902518d1218e2f4850f1b9e218c63481db0b0a372a431c2b30542028c0f18c511b3106c60c281c10362147c15082a910b20b8a42ecdc710b3187c194c6210cb906c60ab84e513060ca40d881850c4a188c2f484c710b2354c01991011a36363484086bb10b709648504859889e0aa431082af08aa455c1a0825322e6216c294887310b2179420b886890b70abc15482530c422174310885b10c622cc2fb8d2090c7113c22a85e50bb6105c450485b855e0aa4129844f0c42115420b885a90bb08fc431885d0bb23a6a8b9c2b305521884697918d03e246246f54e9b9d363aca8abcd6d1a2e420435d86ef1d1e356a194d185036206140ab8c3309ca260c61383290bd245cc61143299836141c03482b305521884157851f0a12094c62181f11876404411f86bb22ae2c5437783ff0ae20ca28b9c9830c4a188c2638c2718361894310918f231645ca8c7c2f72201260e312862305e2260a626c4cb0e891dce016802f189906c60c287731a6a17a40d88d37230f142c0e041b18ee634d42f48185183e0c648c28d410a1235340d886bb0dde3a3c69f4773830a07040c28c1f230e34dc1a08d1505660aa4310815709ca463c290850903e2351c3b98b1d8ae22c728c7cd150c4a0acc31182a90c42131c8c681f11a8e46268c48772a31b18847f7518b85660aa431085690ee607c48c4c5711091461e312862302ae0bc48c28d4109ca260a8c2c1851f75460e39e825922d946061c28302a2fb18943108130a2f335ec6ad8dbb0a1e17a28b9c577187545c62f58fe7185d45b61a6865ea2d719f46d98f8d196d459e1a3834d1aa5457e2f58744a2b736cc1a38c2ea2af2c4458685d9162945462078b0ca29f35cc1a08c4690b7218c42d85d910b9441e2f28d4d1a5e08f46795101a20230bc6bd83411ab544068808c23068a354a880c33d0696309a867d14f1b2932be2c38dba8a0b34fc1a18d36836334546a390cf21a106160948505030a06c40d381b5195e113c22a842122020abc1548251067640dc8838d7b21ba34dc68d8cdf1b1a446411e840920662e8465e83f10c2532be09481850676113c22a8caea29f0d246ab513d9a9e17d46fa51198be617fc6a651178b0e3682883c343217d40de81b833f0686356a81bcd7b0692354a587c5871bd9141609481b5034e348c0d88d4119ce14146bf8507025e36cc7c98cc68a0b06d40d38185036204a46918d4119ce0cec28290991b9e14040978db3198e40cc2048dd48a0b348c6a08ce7047a0abc1548251056607bc6d9844f08aa2c3c20d8429161906160da81a7036240dc282857f1a82348c0c2812919cd0616032823d030940de282857f036204a488384fb206e3364679823f030d40de0329036a20f04a40d38cd70362345415782a904a2113c22a8d2f1a42106c2048241011a2e02867cd3700d234526a2cd1f00d235da62cc5f50be634fa282c7370362069c0da8c591a82348c2828d7f1a8a42bc6d94d45836a069c0d8873718b237522f4c6250c46055c17784f1098d14160da8dd5036a069c0d882f11a82189431182a9055e055c1298d45098e13bc6e885f10b1a348c11f850500e2061c35c86f7219e17a26a2cd23047e0acc154850f03e202345824c59808a189431181571a8a0bc487884f1098e143c2c485871bb631646d050f18c4a) (ReplayFast.packedGroup 6 0x35a46a5803321de0f9466740538bee297a019c03309460c04114838100a50606272802d0c4a188c0ab851d098e005c8ba8281089e0c6422a841705420aa415782e30fde1814202840f0466048c672408383da032c272802f005a18943118157030214742638c83002e45d46b68033041a17ac02e82610dca08ec1378d4d04c61b44041426185660aa48c681f10fc10606065802d0302000c29f80d918ed06062a284e5019600b429685090b0a0602114c455088e0fcc2278319082e377c6b18db70452000a0fcc02d0c46187c87288ab0b990606017802d1ace36ec6ed8deb0066135474786eb1f1a414c01e80df9bce439466640cb805a032c022917506ce2e2c047806d01bd032e0c0802d0a7e18943108c23181207b486d8c2f00721394017802d0c4a0acc31182a902ae30ec27f80d5181a07e429680cb1b3e08ec6238605188630fc2028f6483f3187c310851d0cba311a0f6c4e5005e00b415982a90e6639c40d8c1f1141506060d88181186d06c62728319005a0acc22782a908aa01141b387331716023c036909b03f206c206fc44f063200b4272873305660aa422a85331ce207e4142842101bd060618c844f088e115461184d5030230fc0f683f3185e105c621822987c617bc2028be483db310c61f8c2309ca0c6401786250c46113c223845502ae0fcc617841707c610145d788950a3a131a0c0cc2309ca00bc01686230c3e439460888ab185e17342f58c43080a1d7a029c6250c3e1572017c18100a60cec01790dd220106ce0168459088e0ea429f83a6805f06cc017802d009e04048ba41b3805e0cec01685330302014c01681b3210644020d9c44708aa3122017c02f0302014c0d4cc331afe0d148ad402f8302014c0d48347005d06a66138343185d06968b38c27067e308a0c0c053005a01140c091752106069481b8d7e834b00b40c09083008a45d402981a5206e357a0d2c33f030d0606154818100d601b4037805305660abc0d28c931a36337c0f7825b1b1a091458480c3131906960c0820d00da01bc0d283430352348467283fd047a1ae47bc82608353014c19d844708aa40dc28290dd0cc6313a0d2c181055201ac227806d00de014c01682b308aa07bc0d281a90a1206c6210813501bf0aa4157825b01be33ac64083b91419037e06f8c87191606c465240df81be3454697840f04822c3206fc0df1a8e37ac0d8c40f1ebd06a615482b303de04d46738d2305520abc41b8d40834b060400f86250c46055c2f484c709ca357c0c3c33d1b650606016804502eb0cec04740538676014c0c0802d1751014e029805102ea357c028802d10c6327a0bac05306760d3c0c381750bd1061e0c38d1700fa3a5488a418783062c3a0c2c23f145d06060298c23067630ac0168c9f09e20acc1508c5100c71ba40f1405380a6018c1a481570c46189417884c702eb143c657406380a60d241a6833b209601c46174053805a01448508c3306762ea2028c15709ca260a017c34f1af500b602881a9005a00bc6bf805321ed00be01780510352055c289806109d605bc0ba806301b2035c63490291935018e31286210b12161c2bb8dda80c3189431182f11c3d00be016805103520614312862302ae30cc61382f10a26131c2758589186d00b60c2802d00a206a461986250c42161c5c88c3a805b01440d4802f116601440d4802f034a350402e80611baa018c3788683010600b46348db318a60f6c86f80b387363662031c02f00a206a403085e91baa189431182ef09e2401c6e78197032613cc69680630e3a0ffc64d90c119cd018602e802f00a206a46af8033010619ec7fa88731ba9014e3128621172100be02886250c4613e41a3805305de13c48038061005e00dc2ff85f51b8500de312861f20ba161c6d080371bb500be029834700ba1cdc7fa873d04b200bc74790a701b233446d48c7701ae0e6c8248ca4805f0174041802f0166048c66240b399ca1c746e1406180a2014c312862309e20bbc80381a50b0e351a029c05300c202cc26780330e8a17ac42c8df08167133c019805d0c46187c277916d0e8a19f42f58f8d0b9a0f6c377406180a635a427780510c4618842c48d630b0e359c7f7914480a7014402980d918b6035c6488c8e80a701440d2834700ba0d648c184f91f7a34fa028c185036214040308c1b00a2345c6908d2f069a133c01986230c3e13dc2f990a903ce1ce46598f8d04521bbc82983db144634aa028c0610a0217a40288d1b0a1e0602028c0611a3e0184280818518363484029802d005e3154659839b00a234ac19c87371fea3a3c697405380c206c428081851836014c0d98623088e187c22a80d901ae3154643839b0166412486f8d9b03b60fdc6938a4f0996457a0c0c5871a5101860d8828d030a140427d80610362060439b857f030e07b47fa8739074a30fc2668c2f0bda309c199833b0692308c6158bd91ea90cce61f8c430b1a0bc46178f8d02a2189431184470c3e11540ab83330bd2131c61183f309d60b9c1f18c370e622fb42a4c54905fd0cce62182b30552143c0f8833306562c6a2f6c0690686419c621433385660aa431081f1169e17945a041ed830a06c403085010bd60e940f68c3e8303061403085010302308c2788332874b188c30f865e8667189430f8589185600dc61b4181830a018428084fb099e)) (q (ReplayFast.packedGroup 6 0xcc016908300c634ec1158da50bde36a2031c5f71b5100e6016803309e2327c15982a100c600cc01c813302a200b4841822b06c208840198361026617ac0a8861f0c4219740d84133845200cc1cc8132845308a40168033210600e41158c9f05660a8417f90df0736078a17fc2a10c3e188415785c3060e29945368a6b1d2611fc24b872318ce236a114c03309e200b464f82b30542018e5ec8062844344646a041b18bfe375a0a8c039005a00cc84181510b8621720a8c02d0066420c01c822b21ca188c150861f055e437486f8afd06c60d841aa839b073217ac6178db31af636dc3b98c4c807300b40198c9f02a213c4041844708aa0fdc86f839b073200e20a8c033005a327c15982a102a2437c1cd833483430c5466c4151805a00cc84182a1055e42b2098cc592232370a06fcd83080a000a029c58d20ce405c2d5403985660a840f140338262014c01c8033005e00b40d08d531afe0b9c26a84e5036243bc06f8cbd1b1632ac36f81510f1236420a8c4f30a1214346c38d8d1a3614dc2c681510e5d06c6019802d05520abc69b8d7b03620884286851d1b1a346c12985f70309088601980390c4a18842c285771b0d06c6272802f005a1894311815703621f9c26341b19a6e0aa4157850d1b1a098c68d41a180a204c48be8dcf00a6161401c413180a6162401c40df805a188c30f83b881a304bc65e4039806603446a98d8301be35fc87b802d0a7e317c01c80df1afe133c017861f0c4204cc1c08c6b1f1a1ce406a8c930eb6346c83a85eb0cba364206fc02d0a7e317c27580df01b2309a06fc02f005a0acc154836703421ccc0d840d1805a01440688dcb0a7e31a406c80df186503463128621026203420d9d0510b01037e1ae8ba881a34454017802d02ae037c87c85870a7e13ac6378061007234a48788deb0aca03446f340df8e723e34017802d0b0e376c29f8c6f007236ec36e905301bd014e312861f036608840198d7700a20bfa019c0331aae1004272822900a603a401981b3005e00b40ab83391156188c30f85cd0baa17ac304820d1b2a36a469d83e5000d0ce607486250c46111c30f845507f6369419c83e9074a153452c4401806636642c48229806606cc312861f044308846ce4053805a111c22a805321ca0fcc11443a594921fa452084c70b3a14745234339946a0f8c6ca42ff8b123662114c053006606cc0998d9d005a43946d2861f1b2a0f8c52c854d148107e601c91808267189430f822080a700cc660403d8b12332a019c02f005a188c30f8053007a13e401984ef21ca07e445585eb0baa08ac09984cf1fce079c39b8cb51fea334427c83190c4a188c227862108aa101411484170fde298c7fb8cb3200e15c46664133806613bc311861f00a600b487288ab0baa08ac01e84f9005e32e469a813319ba019c20383150dda175c85582411ad904ce0198053005a43940178cb90252308c02e90a70cf63fd419c4033807a13e40298033063200bc84e813322ae35a428d87371fea0c5466e82ff07ce32e40928c2306733a3c6b642ff9ad2115422383f3005e00b415082af146a0db40928cb9025a127469a413380a6115422383f3007a13e40198319005e00b41ac82ff074a28d41b6813308020ce42fc873703ce3fd418a812d1959100627c8ccf0dba1b7c7fa8315025a33ba1d2c3e307ca30fc0998cce85ff00f4029835909f200bc17f83e307ca352c61f8ccf0bfe04947f38cef0e6e3fd418a42ff807a42740298455088e0fcc27c8033063200bc01682a10c3e0abc51a87eb14b20db402282ff024a08cc0bf8a1f09d60e946a58753199d0e9627c82e9067217e42cd87390e6e079c3978f8d0a92332a17fc62114b6187c52c84f90632186422784550832295420284070806100466c8cef180a17fc7de8fb70e7233247c682ff08d60dd435f87751eb900f60298033063200bc016844f088e11546af83a507e637441f18a3506da00f425181250832339c2038a54894735046e882a1055e331c24ec233042a287a1d2c0331abe014c18c802f005a43940fc88ab198e0f9451a83a506d907e627781f8877313bc872822b115617521d2c5eb1abe331c1f2812919ce101c835849d0ebd001e202800718a50d1e0978cc6807b0f8c26c8319005e113c30f84550266331c01e86e30d163ed4096841919ce101c7e090b90b3e2f9a199c3e300131014004871280a7014c6e14303947a28d42d28a1c851b350418c844f05520abc22a8ce708420954130c40f0303090451540539ab60604170828d00a609846dd428d806636ca131c2531fe50986267802f0c4a188469f822917223482114c0690e81060602980331bae37b46b981810b1237920f6c12d188d0606267802f005a189430f853f09d6157463d838100720c0c36f857f01aa32a43ad80cb8d1a34c2041c04f2191014e01985871b6500ce0f680cb09ca0c64017802d0c4a188c22782a9088e1884157845502ae020c20b818103f20fcc0198d5b1b7e014c66290ef1a7e17c45368a5f0fee17942638a2f0a1a094a029c50300ba18841f48cab0dbe3fd41938a5b0bb2295a019c1ed0106032c0c0844f0632115420b802f005a101474786eb0dda3e347da8053006617bc65b90b11a6a43bc65c4033805a032c041844f063207b422a8417030213940fc840500a63a3c3758f8d005e) (ReplayFast.packedGroup 6 0x9c172406385e20bbc44b806311390cfe17882ef1d8a0d0c767417587d20bbc572833f067612e4258852b05de07e40ba83e915ca0cfc0d783fb1d4206dc75a81b5031a0e2477143fb87d22b940fc817505de0cfc0d78ea7036e3ad40da818d03121aac2bf83fd025239ea1f4c2f115ca3ba20f4c2d703d105d600b801f02ea07e219fcecd067e3bea1eecae90ed907e619d83c703f10ee66e48345069e0d2c76443b3891e11721d2c33d0686383a17fc5bb074907e60fc82fe874b0bbc17a895286833c8c44e8425112d0c861a48e1485ff385c17882ef1d9a0d0477442e588521eba01cc48105922e9a013c02700720b9417f8321070707e417882ef1d8a0d2477581b7036a3ac40c682f105de3b141a48eeb1d4a0cec25c84b10a56431c2f58eef1de2084c2c681328643009c0fc82f105de3a9419d84b909620cf41a18ecf036e06d40d78ead031a3a7c03483211da63fb486385eb1daa3b5c2c68367a02208fc35c86f720fd0c8686886b70d5a1614603876d0cee05844a141f983f20bc4177832085ff0e9401c82e505fe009c1788ee90682385c19f8efb036a063401f81b71d6a06bc1778ea506ce17ac3028129172d0bfe17784990e461a5479b82ff070618c460380a308790e9617780391d990e2617785eb0c0a3b7c7708213047e3a62172c0270676007c00b808f05c90cd62978eea85cb00e401382f105de0b9470b83219c160c1619e8e1085cb00e401387f305ca1c8c24c81f9869607e2172c2ef0d2a3cdc1728631180e028c2a283ab0fd10b9601382ef070607e476642978cee368a11bc26d1b2d088615f824282ab1c8c24c415382a6055414b403995ca009e01c8027112e3d8c19c40c187ba1b5a041c0c31895009e041803908e2009a041c2ef05ea0c1201cc46f07f60cd4110808305ca0bbc39087231f221a5479b82ff128618c47258c0701d2028c01c85970a8a1b7c37391290f02220c2a380a508fa20841f480c10b36213c11b87ec81831364335872f201e15bc0608321077d0cd604183350e460e0e34a8f370c620e14603433588de0fea114c335114d088623783b901060bbc39182ff083d009e013801f002e00944ab887881070aec2378027003e005c17780250442020c114872307f6221c43c83750af202a41c440838442020c20188968443020c110846f05ea0e0c725876d0cee1bfc4a180e91f8e0fec44b43838442020c1d28597070608e43f6438388e244e211cc2f105de14a404ac08d06d9020e1d2846f0272186c17982ef1ec608e41c083390782125c39087230d2a3cdc4a186311c96301c074803507be0f9c07680a30a8a1b5c1d780950a72111c22485970bd612fc25c84b105e20b9426182ef1d8e0e0c3bf8379109a0c94142881900d208d411b80831d410e0e17882ef1d8e12fc25c802507660ed476e8e510af63d4c0f58e751dc23a84281869084730f6c1c1846f0c4e0bbc23b82390782125c39186951e6e250c72583e71ab635647a6438388de04e430d82f305de110423c8239092e1c8439186951e6e250c3188e4b180e028c2a283af093a0f7c1f386d7070621d425f84b905e20bbc7718ec707663b743248576893b0bcc177847908de110411c84970e463cdc60385450d2a18c405183af0452100e201887684730bbc17a83391ec6225c11c9138887b15141d5841f845221da1d2c3a506ce11bc31886950e460fea201c2bb08de425c68e854d087a1b6a200c59d09210e960518367080202a41d2440188de1514603876d0dfe0fee24b83c1890211f43e443a586ce11bc1d283c108e20fa4445882b09361c8c779884087d311bc1f48499092e10c423e888287d30aec3918f371d862084779883a87830d9c1d2846f0c4e0bbc23b83b904521c8a1dcc49709021f121d2c2f305de0ebc43e83a501d243a44a188770d3a1dbc725859722710e9617782f5074a1db437f849908620fd443b43a585760bbc17a8e4b1d86165c1fd887686cf22a423786270962130c177833902e23d8c38085cf112e1db41fc867701d2250a1b1c08d0a590ce60b88850866b0bc472242298d2a3cdc6ae8942844321ac237822905de1c8c34a8f370442250c72580e90b2e0fe443282ff078e3b32182c23907e50bfe34a8f3712860fa4725423987ea08ae2cb80e91e8108a624b84810f85088679b869505de392c4a1859701d20f9c1fc886483f30bc417783451d8906c626b8a2c82a314ec29e81f48267136c01f87492121020e0ac84c71906005c8434063879e22bc7b740518b92406201cc4d503f100de2fd823880670e641e0402f807e0c12016c6230c4a00b4017803305de13c4841820d0072365403180831a7600dc1ed80511b3204cc80391168267347c099841f18561cd46d44051807200cc0418d3b1b2a17a401780510a1a04ce6bb8da9215e347a01bc039010634ec6ca80330bd200bc01b8d9900a2143409940378072020c69d8d95006617a401780371b42143c28881339aee35146298da8806f00e40418d3b005a018c01985e909e6420c10684f1005e15a401b90610e75020e03180391b2a00b40199083041a17a4278802f0456020c6d28cc107ce04cc6cc84cd222e143c2888d771a8a014c6d44133807236540168033210608ac6d284f1010633041f3844708aa0fdc86e80630bd21884284851d0d023682031c0391b2a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4312862309c206c426389830a1a36446388d30836337d40368c471a9e371c01b8059005a344c0ac8d31047e1cd442b82110696335479f8d7280b3353c6fa85f71b8d00de0368c4709e2375c11e815907fa3644030802d1a26353c018823b006e37c42768d73069a139c6f28337023633d402c81b089e308f40ac83fd1b2201846a7802d1a2601b4623803109c2138c6f88d7321661ac47df8cb71b8d0ff6001823d02b201b46a7802d1a261894159862305420abc1fe8dd70a1a131c27084e309be36146f8914f03be084c54443fd805a344c0368c47227a0d5a11ec2a9055e094a036cd4f0566113c15482af08aa0ff4035806f00e201b40f78d311b2233d4128823d1bea10848a843fd87fa34c4828844f08aa105c6e38d91067a353c6fa85f7080a2ec43608a36867b000c0ac86250c460d0c19e8dd71ae6143427184c687fb371c6a7812919ea14046c883fd0e561adc35684f08a0333d40c18dc7005a353c22784551bea106c204875503763d7a278c02d1a260d0c19e8daf1bae35cc86a87bd18f63a0c6f2426385520abc13144dd8006078c0ef80991f5912fe00182d5039207fc7328f57027e0a7c822802916f245ea25cc2d31ef912c600184eb2289128e001819f02c90e160018bcd1ac90da67158df71c7638cc71e87291c610bc61369058849307fc87a41af851e051a013c65b0ba100960fe8248803f0b3c0d7401784d23c0a001c003004e007c01282f10fc205041438369002e1f044248c9510710da616984d709450d8e16984d685ff0b447b642f38862448a178c0c920450bbe23f8496847315c41c742298cb6303a0d7c2692149025617081c28007000c3ee40638e0210ac33840038006200a00bc4650f2d000e0a080950006195c32d801708ca0bfa00bc141002e08a424b401782821c843b8801f004e009406481f3031e005a001c063000644dc0a084bf097212c400f82f3004a157c0d7852b011a0f140e2882b104210c40648df8835f08e40d74095803e0a1c1688027004a0252172c6451f0d02568a0829d227d018e031880f05e20bbc04a41af80c60b9205bc2d30c99005e41a882b1cfe202a001c36909e212fc2588561002e02dc00180270cae06bc78488350ae220620d7c589097e12c42b080031e0e009c2c38f10816f000c25f84b10ac2009c0d780099e22161c7834003897e12c42b0833b05e20bbc1b5867f031a0d8c2f580b7035e14047768ed11dfa181426e8f130012000a05bc363097e12c42b0865b002f005c17780251e2e02dc1c288148a0312fc2588561035e3c5a27dc02d1a0633ec1f18d0e89e3018c40744ef8ce218ba1cec2b3073913561658cfe845311e411444c388fa124a0d7c1af105d12767f8858a883f195c2e843c197be1c8a1cec02d03bd0bd616290fa83f30a3c68e41a5834a42ea013c4d5028212fc25c801f004a13bc013857b1fde1e8c31081f90f660e743c280c901860bd43db86571cc2329c2158f4d091e1eaa17ac47d0c4215a425c84b1003e005c231900b0936325c3c7828f05921c8415f81c902ea3f8c3ce8f910a8a0bd460c83bf03be1eac2078ca3210d0e763d981410962130c1cf839d08ea11c43d385cd1e3e10c4790878f05be3d62013c14108ca009c1e08fef111e126c3908f351f220504447847d0ad2007c012841f0192030c6f483bf192e127420784071cbd0f060a0846509de13542b482c11fde0b4c32b863d0a8a0f0424b87270e86162c28b82e3078e04d48a14229828211fc23d822889df0f1426a44db805a0acc15081de89ab3fbc0fc836309a9135e1608fdc89ab05047f781f90c42018c43684d50f3e009c43786571b563c147a6843108e6219226ac14103f2018c436848f0c9221a4267c42b1e090d8e17882ef06c50da625f84b105e60bbc89b83a9075611d42af436386d612e425882f105de0d8c1b44425857a1092265c423223a45520fcc65905160b4c0fc82c105c507e60fc806310de08e43fd44a38f2e009c42242d784f60b5a22ec6fd0e4d0bd624782f105ea117224ec2f105ea228c42f848f08bb046c210441f883e1e1221ec6750e4e124a212c28105c5107e01387d6880700b484343fba2aa1c241f743e9857a0e0a16bc1ff05ae09521c4c47307e90e1676c83851c7d0e0e0ff826904650ce605d814883f307e401387ae83f30e0c32c84b1002e0ce410681f9047205fc14582b90782009c61a878f0a8a3ada1c1c3c108c6009c3dd8785092e0b343908f351ade1e8a0fcc06303f10ce6013828b07060ce423187850f2e1e3c1688c310f7619641714383857a1e621b3c2bd05020b4c17143418e463cdc65d433f8b86346219ac1b502fd0bfe3c287bb019e1e8a172c86f03f3009c3cf41af8a9a20520bac2d11ff9018e0ba81f9067612e425882f105de018c17f833515ca0cfc1728f010a5e14ac86381af0bd63b5474f8ed70b1a01a41b3433586760f1c17f82f105de3b12172c4b909620b9217fc175067612e425882f1067a0d24572838306690b960db860b0a61018e0fc833b003e005c04781f9026a05d417282ff02ea07e417882ef06823b2c1a48129025e3bdc73c8e6b036a06bc1f28e891d46018c1088c99047a10cc367434185e20bbc19e83431dca04a409781af1cee39a47a48ea285ff0bc41778eae85cb05d4214842d07fe0d0445482ff115a) (ReplayFast.packedGroup 6 0x188451f82a9055e0944512844f08aa106c8838a3680d340dc86781b30195019669f82131b7d01766c582131a6d016e15782a904a634fc6908a1b1b8501066218c1f05520abc02d8c1a800f001c020861f0c4600dc02c805d00ca00b431282b30542024403780b309c6137c0ef8455088e0fcc016861f01be01a40938d031a1e33ec1a5830280d3115422383f30c3e352c0348302824f27dc4f982131ad20d2c6df40df805a307c60b9159187d02ce311862500de02cc25d852e8167000c311862500de1ccc4c184c70a1a02cc03082b3055214340f886230c4a01bc4f840b385660aa439981f10c3e188c02e8065005a1884880803f1a8e34346dd8de70316359a037c00317ba01ba048c61f065200da034cd3f1a6a0d2c60f405d800600b4312862305420abc1188d850c0a0174263850d037214ca02ec4bb1de901060038059006e00b431182a1089e187c1578455025204bc117809100823dc420d849f00ba04cc032c605228d017622a844f083600b415782a1045e0194034805d1af63394690837d1b8501a666c8d151a9a0df469b405d85520abc12880b319be335c679806900b902ce0598d2f1b1a141c7c940b3848210245aa4065996a33146598cad19a2019402e4091805a0abc02c82a1045e00dc31282b308b2111c30f862108aa0774093809101660d941fa80df09c204cc5448a8f05f2356c6b483e7197104ce016813281bf187c312812701bd04ce0998cf71a1e085465840df8c3e188c01682af054208bc22a844707ea175406f84fb02662a2454b82f90a9a358a099cffb0426086465a40df889e187c22a881d15b2260c2a684191b6e037c569412789be157a059c44708aa116415982a1005a07741578059045e00dc30f862101220d945618a8b11d20fd47b18aba81230ebc2718047217a12d41fb406f8a3e41f2033c02d1a220844668405d8bee40c2003c059005a0a841578d41000e017474081bb00de049c099822f000600b46838cc700760acc15082af08aa04a40448ce701ce36cc06e802900ce07740b08a890d5e1a2c07b842f1525019e0488db3198e00b4683814f0132326c02f90651abe02cc0334133825e001a093c007005a341c0c28d4080bb001c0168d071a8201746af81270266061450e41338266001a02ec02d1a820a8415781871e7a01720c3c02d1a0e084c1088dd11e7e331a093c127030e35fa093c007005a341c6a08133024e06161088346826700b415082af1889049e8288d231a820aa41578dd500b7094c50d4007805a341c6a082a1055e30cc0e18031000e08c46e8821321662874355857f00b6017482881a480bb01844f9405b98663504691805b20223752003c127005a341c61981c31a8235fc0d4805d000e357c5228cc71baa048c146412785520abc093905104a5049e01681c31a821b846918dd5047e30cc02d8d4120221ae47bc8db30bee0992003c02d1a0e350431182a10c3e0abc79f84ed045e331c2e785d5042217ac1ed8dd5000e36ca065c5870b1236ec6ed83490f7a359a03dc02d09a21334687406d98560d3c6ca4067888e11541884061805a0acc15081dd1d220e7202cc2e1006d00fe58e8b16806f01846eb80591b2200dc2278455007e019c20b8dc700da0d140f6406d99ea37d415482af068a0cf46238d3104b606dc1228a2a807f01646c8803f00cf37d42028dc6807f01846eb80591b2200dc03d803f1bda13fc03386f11c5e032c2278455024d019e75983271a62019c7018cf4807f000c03d80611bae01646c88037005a344c3128623089e187c22a850900da1f9451e903d098e37c426484e31ae600fc3758eb31a62049e7018420807f00fc7c686ad005e16940b3407b80c2375c02c8d91006e28dc036c1ad1a62141c034876680c301646c8802d1a26113c310845509a2371c1a180611bda37d420b84050be62ed42b8832280c3000c311862500b236446e380611a62401c28881590686145c01b825d089e187c22a8df5082e10142f98bb3176218342e085970b5e13b45ae8baf1ae60f841f28f1503fa2e0413c8a3680c30d0c0168d1309a201a46fa90a920ae419a02ccdc71bea113c15482af08aa01646b9806119ea106c20483371a62096c1228b8106920d2c6eb849f188d018602c8df500c201ec6eb40619ae600dc27b85f303ce049c66a405980b2144c2858dd700c201b41a78129188d01b602c85130a160184698818500da311a030cdf51bae17cc698844f05520abc22a8cf50836096c204824517421af4099860c80b337d40168d13089e115402c8dd709a2018485487370afe06c467a841b208e0cdc69841b19bea01646eb802d1a26134403090a90e721ab40368c4700621c6a0c2c02d1a2637d46eb84d1215200c4096c85b0e7901b6096803680c301646eb834f188e36bc0388e950f7a37b42c18de480b3189431184e319063ec201bc02d1a2601846eb805900da311c01b905106ae364201bc0611bea00dc3078dd71a9e00b4689806d188e34c40df908104c61adc1a686ad1ae63fa4099cf3f19a900de0308dd7006e01640368c47005a344c1ab8d910266070c370413380b2353c0168d31037e0612030c0591a9e00b4689806d188e0a841578dc71bea06c46f882310c22084c2c68b5f10a61cd409983451a6235cc6c884e300c106c60018df500da311c6e3802d1a26)) (q (ReplayFast.packedGroup 6 0x3d14112904309d6342417182ff025a019c0c0809105a20bfc2b481c91e9e014c0f38f3106d2292c05488de83030f146ee83c681970b4415e81c91a1201540c6805316910156811807505fd014e0e481d9057a0b440298e8b053e0ad2029c1d905a23d5c0e482bd041a012402d81e51e5639040bc816b044608b425f82b500b2015433781ed04320854399833b0eca17ac09180530736364c69c8181187a309460980cb1881060613386cd1fea35d47478da680a7115c2288417044e014c69e8d7919c609846e0405380a637bc6a48d8919da10140c040538056134c029909f1aa1014e02983e31ad634cc66d80cb8a06163412080ca80a710d40298cf0844f30f46168c251842310426c8332842b0b440e481e51e560af40ec8223056a016410c866f042a31844cb421980ee01f40f742158392079479582bd05a2076411182b500b211240f6845b074e19bc0bc804906de040485e41ed85a207240f28f2b057a076411182b5027e39ca0f2c1d90a8a00ac73282d1039207942558559209207bc0f680190dc9084e1dc8bdb060a08461d28e0883db079426f812f1a09079e4b2897112c625ac23084d483cb0b440ec854500563d1411381c9057a34240248f5700b60b8c29d806500ce00cc2848175203a02462ad809083b30b4415e82e3055e187c31182b30c4a00b40008231045e07641ce81dd09ce07942e68bcf0c0a15741d0916e83cb0af4157802d05a208c4171861f0c42170c32e41d9855e0af401682310b2e08bc30f862105a20b8c32e84b50b82076401686250c4606ec7408193005d0766074861f14063d0446641d583761f6a00cc019001e02c20dbc427107d06ce19f87171e4d06c60d390c4835b07441bd41a98aea3f520d2c47b01a1068623f845f0ce232ea0cfc423079a124c35a83ee831b07240f78f59096207720c5c2d30c9d062634a8f371b99061e24b845d070d061634a8f3712863d2c316416988d203c41fd416783aa076415a41638882193a0b0c235193e44a20a7c2c70c0226a47c78551005d04ce03b8fb2825b14ec287802e824f19940e34125875632740c640dfa0160a3c61a40d188be1252049c943012618c2065c71d081e4212001c00316ed02ce00186ca80f7000c2d7406f80062b2a036c0031ac901a6001916280cf000c82d4065800636e2030c0031b6101760018df280b7000c38a40598006067a020c003228900f60018fa28077000c89240378006404a019c003200d00c6001843a805f000c2634029800600a2012c0450669001e231847f09dd00060189051006e00bc0198031000e145c02c81310002000c22a8459005a113c2238cfd004a05643128623082e2ec451b861309da131c0c98b18804b00b42028d108003000c02c8007006204c4017803302b200b431286230542113c31082af08aa134401284ed1e7e131c11784f30a36105c39c86ad000228745b08b5d02ce065c01d8b530bca3342000c003000e134402c8031026200cc311862502b200bc01284ed098e13cc28d87371fea1ce43568f3f006e00f4020906700021c6a020cd37042232f201ec0671a990096001800709a201640188131006e00bc01981590306145c01686250c460a842278621055e1154118803d09d2131c279851b082e184c39b8bb114762eec5af8ff5090a065c02e8315170a10141658024807b016400384d1026200dc019803d00ba04cc27c902d0e6e1cf47fa8259062a01040918cd88083084c6748cef024a30fa01ec02d055e0a8402c823100660e745444037805e00cc0038059005a340c69f84d1006e35ec098902d0e721ab47f48cc51e7e01940b1402f806600c40038059005e356c828802d1a0613446bd813100c100be019800700b200dc02084d1026200bc69a8d5309f240b439c87370e7a1ab47fa82591fd20c546748cb919ba0494611402f826200bc69b84f909a20d6481681e7183e1cdc65a81251fea0682017c4d10bfe00bc0348359007a016a034c4d1184e01868168739007b1ab40c4402f805e00f202dc7392152363201ec16901a100be0b4818b0bfe1344311861f19c240b410687391f1a00bc1ed812f199e1754273803c808300b422c844f088e115467d8cfd09f200b467b85ff06b2079c60b812f196100de8288030806700c40038033000e00c401b90510a2e35ec85f915a806f0d3c1a19051184e35dc3de8f748067414481b4031800e145c02c802d05660a841578069037e00c40368041006e018460b8c2f187e0d2461184ed1e7e00cc374822f00b63042030c02d05660a84157834f069a340c6df8d5b09da3cfc01986e9045e331402dc1e5042227ca020cd3f069e307a01bc02d055e0a842cb82310a2e06fc01b8c170426010201bc02d055e0a842cb8231069e340c032805a8063001c28b8059005a01a40df82a1088e187c1578455006e01bc118803106060fcc03089f6806301ec0168c3f1a1e34ac018812d20e901be003851700b200b403481bf0b2e188451f861f147a0a8451c846300de18a44fb8545073901be23f8f98806f188430f80370bd61972034c0070a2e016401b802d037601a403089f705520abc0948251005a145c0dd85170c3e188403780918c261972037c455089e106c030802d05420abc79f822f1e8e141431089f5140a27f44f985e500cd01a602c8007025200b428b81bb00d2) (ReplayFast.packedGroup 6 0x1e0c240834686af1eb423181e70f690d3e7d0878c86971c0c24c434985d20bac23e83bc868b1e0c1a587ad08f604ec1a487b9068a40321a4c13b06961eb423d82ed05d6400430d87b50cae0b4c1a587ad08f619342b483490f410d3632a8dc486971eb417682e906961044386872509310d2e3d6845f0f4a118c3da80570f620b042ec85dd0f721e6c1698faa868f186c1a3434985d20bac21e83ba868f0bb4175813b2001019623180650e010d1617682eb0c3a121436b432784f6184218ac2ed05d20bac19380c309160a5418a43438a320d4219ec40918e90cde3ea888d064f030c19341698b4205a219ac6951c450cce0ff826d19850ca624482e905d615c41dd432785d20bac24586a51add0c8e2b887a0862b378c21f431185da0ba408784130e1e1aa46a143058bba0b2408786a284b7096c45d4303855a0be67c481d485df11ac17742df85d60bb435f42dd857630d2159c39917a10abe24c849708fe12044f6843113b50ab623082ee809f013c8ba42a98a3e1474286850914160bfc4fb412d8256107200ac0150259053e00a814e8543005426e428d802a0e12059c015016501ee00a807a80df0054037406d802a01b2034c01500d100f600a803c8077005401d4031802a00c2017c015005d00a600a802884f3118c219847d0ce21c02133c463093509960b78d00849f2f5c2bc895c849b093c12682b484c708148854261840e095212ec46901e20fba12dc8c91976230211fc48f047d096616a82ab040e01020b3c02d02cd008e164802284a30d141d24245854641c211fc11b209d08f6016908884630afc8a04017859e005a028c2c500a108b623a8fd080bb0a9402e402589ca0092113c5531ac108961ae8e9684470adc1cb421989063e5210ac28512290176159805c83eb123c0f3c2d303cd07be232846111a6056c23281ef11aa033c20f88de83df119446641e78cae193a0bbcf251ef63f0a0adc46308ca23720acc2d30cb23f7a0abcf27193e0cfa00ac01502b205dc421815b02ae0afc0ee80a31c8215147f28792836f187c1e94159802a056417f81b70c4213020f2c2d9056906de16881e482ef187c00a81e505b605dc0db41d988be125a0eac2b70af106de0ad81570582077400a417184f605c20b2c429187105761e68168826303a48a540af820208ba032cf851f15008e08781b6803b312c8469104802b00541688800802b007425984c5002a187c01185cf00ca188432e8df08047008c14487da8047005401180010a521f6a00ec015054205740ab801d015e0a041718605046102be00a82a10c3e05740ab827f045e040459b401d802a0a8430f80af02620594134801c82cb1fe40ae8157046208bc2cb80e91e821e1a098c015015e0a040ec87de815f09f4740401d8fea18843fe87e30bb600740988dd4803b1f8c31087fd0bb60b846fa401582b6057400a82c103cd0056057815b003a057416e8014815f07bc416878b08de0af4403815705be20940c087230936205a011c15902ae075200ac2b502ca005401180ae83df056c0ae81e7856a005400e8023015e05920f2c15b02ba0afc7208db50569075e18983f483033cdc34a82b9229245720bcc2790a52184a0bbc015004602bc2e8913a82e3046c12b40679f621072032c829100e167c416405b811205b40dc40598b923e5a02ace271bfa03647124053815223da001c003053e07641688f5703920af4156904500b60b8c0298233045e05ac0eb80590432055c25f806721c2026402a86570cb201b40b885b700ca25a446b8a6114be295424080cb88621002032c47b00ca28c44688a2f145210ac20040658bba25b45288a570592108c67c40558ad211441568457057a015403289711466298c6a185dd0d4229b4633865b14dd02662288457082d0196228845700ca258c2f2841712d1019e01585891ba501962b4845108ae0f0c88281050ef6108435380651412020c51340658106293202ac8df116a23441e190e7020a108446b400383b20b447ab81c91e8a399403280a302e2000c7958c0b0b6a05e4025805b0ad2019c02a87070132237c04c80cb08c6037e49f80cf1191032e26a8c3111790266232809908fe33fc24b828f0781026623280cb0e4602647798bac8197125c240849b13a9026639087231e6a3bcc4f78de917c501560e481d91cca01941688f450006302c795804b0195000e16882bd05c6014c03281db046a072468484e703b2010400180552029000e04c81db046a139c31981c90a762ab45a48002808307d402081ee8197407400c91028123156c32e406585a20af40e48f4f03ba032c0ec8e651eb6342482184eb01be02440bb84eb05a2422417f853b0a12019206fc12d0dc20bfa048c2d103b23d1415e81c903ba089430980910252107416882bd03b239947a2904303923d3c065910303ba02ec0b880df044a25b44b488b51d763c941e287230ab63bcc4b740df8902060406f8de91e6a1c8424b846511b63c9446b40df890215141688f3301be28c426b8a328303289c24082c9029a3cd4390849708ca2352048c1d905a20af40e481dd1eae3d3c73280cb22063d14112904309d6342402982e303ca010437081e703020dbc30980bb02ee13ac048831304260fe409b810502e207b64978ebb192e26f20f3c4b920d907960ec82d1057a3d6c0e481dd1cca))) (q (q (ReplayFast.packedGroup 6 0x35472943e998962d121e9c4990e4243d45a24277831e09dc4134061833601821cec43115a50cde5b88e7f16a90c5632a89a90c0201b47ea400d8bae0032121c46508c224c210ec5570aa200ba083c10715c2041c5fa8b43052a2dcc530828713c2253c19b848108ca0adc24b87210e463cd434a81e9028e2e8c06a82c90299057e7b4820a820f041c0af8adc83f70e74571410782be29f408388ef13fa118c0fd8243053626041f4900b192e0b2408286c3154507ee4c0840515c5057e18a894b167e0a545b781c905a20aec15f8a5d13ba24ec4ab8bf7178a18841218c891ed62fcc7a8859f0ed21db436286770c62028c7c080f503ba154c15a815f005e07ec049821d04be2e7a18ac40f052a0afc1e98314881f118c15f8901132a28442028481168a125c121872316823cdc0f0870102d62bea202c48108c6384c31880d50cf10bbe6d18f8905dd100615b814687fb19644e841f789da07da1fdc01920290fce2a2902687df39bc82f43e99302030c564410b861a0fe2083c10709022602083c4631302125c477872305762b7c34a8f370c5a0b9c38088231286165c54880e907d22a8c1648039020e042c002900a862b118c18a8f610e46099c24b8481139d0c5623188c3176e0c521f5c66506c90f861ac836487a7118c14582bf0462196478583c107873d846ff43c1918630c44a843bd89361a7c6f443ad9c96028c074859707590e9634a8ef8873b2b7c2ed8aa2872f25345fc8950869b0d344ca41bf82d606fc3028234871b2f2c5e385db17110e1e55e80a911dd0d5e1ab89808127188c7e44005800a024a1c2c005201d0036002800c864b0014192437b800a1bd21b2c00509510d66002866886af2b8c0418ac886ab146430141f98a9a11ac1c686fb0dfa1dc43b581f920dd0d360618b2c868f028c0e24315862a25321a2c2b9212d0cde4a78bfb0647119461843158e02244a188cf610e450bb60ff8c6683d307a405d903e85d7236439042e985a62742173cec31f0a43fa16fc28100050ace36a8273118909ae0ff826b0d310a6632d89d0852b09fc00141878d4244d407bc105003d005639186950af10016002801501ee1f540fa8187002a03dc00287d506460504232813905da0bac3e6847b06b1061e07b80050faa00540a0818702b2015c1ab418781ee00143ea801502821f4c21581f50f9903de30d80050646050423281390f8e11f416f4015800a0e143ec4005800a005430d8336802b0504240832308ca04e416f4005864605042328005068e03dc6e24005800a0a541e784730566061c24782e7225e0a6431d85b30c96005420b42e788e63e3c14cc2991fbd061e14a82b308e600140a08481070a0ba4458843310e20b9c0748f2910fe44240a08545030d0b9e19183850e32215415b84730282119409c82e705da0bac0a286930dae35c466983f115cd0ba602b829485670e1432d82b30cae22c2159c005052a0acc0a0848108660ba40fa800485d311cc1c283230282119443884970e461a540a280e91e5215e443f42b388e60e1419182b70cae016442a4295852a03de1c2865701ed0a560a0832308ca0a546e28346852b0504240832308ca04e416f82e705d235c46c78dad06aa0acc14a82c70ba218e4276830e852b050440f842f101903de18a8890800b050400280f7062a0dea0b4c5bd068903de0a0848102d21cb407b416980ae05a40a084810646119409c82ed05d61aa407b87210dae0a540a680c3111103de19181410017119424b400582d205041c2832308ca0d1c1b2800507b60c8c0a08465068e120424a87210e1605a43138385094e0bb425284a105d20c4420885e70e9e1d1c2d3800b070e22c2005c5bb1b790016191814108ca0d1c1488481092a1c8c34a81450d1e1c8438581690c4e0e1425382ed094a0ba41cb83110822179c3a786890e8e00148aa889b069a2262002c3230282119425382e70016001417684a101ee16a41f54397870a0d96452834d113d0d16162838282d3050424085eb068a0c8c2328365068e0e5c14a8ba5020a0e1432b88a5062205a21cbc14106ca37120b4c385113621840b4801f10a90d160a08481070a0c8c232839708560c441a3838710c20d140288854872f221418ac3230282119409c8314868b0c8c15b814108ca04e4139834508560c544424345859e0b040a08481070a0c8c2328347092a0a541c387210e4620cc63688a50d2a02ec1a28147108e081c051818d20450e1e32b8dc4870b050423f832308ca0bb4175912b1bfd02ce16080b286fb11cc0188636869f170c1f44349840e454a1a2c487206905a619182ed02d10ca6239863b0c6e0a6c2aa874d1d0e01b2191c7ad068a117c23187a50f6a015c3d883450652118c3da842b0f5210dc0fa87830f720b3419143458f420d1424d85690ae21c843dc87951f220b641a480bb069d0dee442842311010b7e24b82df0e45061e17382eb08c2061a1b4c45d01710d1624d870306890d961b2889f0862224a1b2c42b084622621abc7cd08461f2a1a5c55b1eb10cde14a8336868f0bb4175813b090240021a2c47d068d0ca63d087ad068a0d2c194434785d20bac1dd432385d20bac19186470ef219d41dd87a0868b0d143d487ad05da0bac3dc848f0f0604ec2408357068e1ed41acc6571b8a40021a3c7b9068a1ea424783570f5a) (ReplayFast.packedGroup 6 0x7241448001057e408c0ba8511032201ac05080ad01560e5c0c181d70d8e04dc208909b1a0102860e482eb031a02840b686c7005101ae0e48c1902ea0b4416f82890002196c15f807d013a1494738806b1a01027679c901b01620ad401083d280fb0b440e482bf1f02129c035c1510ab9019e1448001057e01f4033806b1376027406390251e9e077409f81b5034e05c430990eb05b60ad2033c07d037e02240428397022a039c28f806681cf040c03e8089037e02141cb811507ae0a240ac812f01ce081425881bb03b615f41e38009801216142c48f08820701f4097807d011206fc0428397022a0f5c144865b02b20afc1ff80e70556082410281e30962151420884f30c26106c1e3859708f2040c0fc82b108c6119449f88c9019e2572158c497200610ea0fcce4f1c8e40cc72641039c920354716407d819a06fc14481f90c0a149428f84a5014602b40558183026e10d420e844d078e03a40c1865b02b2040c01e904f00fa11e40b882b1074f118c23289068563125c39087230ee21a540a1890911f6453447e4103a17a0e9c20885b10562040a0fcc28900020afc0e181c11e72129405581d3030604dc16d81d7072e01f420e41d7827a1aca0dfc1d7037e06d428f85250cb62ff40ac82bf0112021480f855d039a07747d880a3083a07e4082849e837f03341e480550032075c0df841f9f7210720dfc65b17fa0a240ac81050236048c24481bf093e107a0ebc0cd05123ce41e484ad096604bc09483cf0c2610d42df81d689670b6c1e484ad05120afc0978129096605ac5b3822f03fe12c2259c3c9095a0afc1448129010a196c25a8a7f0396184c25984e70a6912d625984ab02de129c86b82ab04a912ce309841d0baa12dc7d844ad85123ce400082bf1a0a070c0e0805503b631fc0e980b105b60ad401084ad086e12c639f841c895b046c1e944a9941e285c65d8a0682bf057c70080d91c51057e06b80d51bf500ce16882bf204605d40af8f691ece2b54019415f85a2072488190230036057a253c1e309d60772252c3c700a912860498410802307240649015002207740f1902f09d6157429d910e88ab115434282b4893f120424b87211e6a325c89a849381862cd2246c46308c22c9a20fc99d1336262c20f898e83f326744cd898f03f22642245ceff0b0e3bea244c73f0a1a284c20e411f8576047a197c5bd05ea12242218441082e1834195832f1f71047e3ba87510ef501662398058823b047c08e83968913087460743c18b960f0221fc43f093111b6482843111fd0a46148842f08662512148c929086224aa060c0e920e502e6232813908fa15e4054837508da0a4406080b887bb3aac21883dc84572afc1159072887f126c21f8496890f4054242c0ad072d120e20d841702323a52237ce0501ae393a235cb7f17e245544ae446996fa2fbc8aa895a88bb14ac27281b888b7012c80e4459827a21ea1cbc397015600a20f2c62103920792227c4ab095e12b41058fea8893120459744479c2e036471c443f89021a6c21889cc86e30994293808d06e110f60978e2088772ccc061899a886f3cec8288170886b110c82644278a8600ba20fc47f068910462ac8553005d0e5e1cb802887d3067403f403f8afa00fc78d43d3a1d6184a1e0c30b1dcd0e5e01b80a086d3414484c8f6c85e3046c178433793a60cdc4e341838232060a1b2c5e106c90d3610281b6866f0da424d42eb83920772123c2a32215090e1a084968483046c00f41fb879e11c460a4183822a00a2088c2cf12a9003600181070ba2090c160800d022207ec12082d104620a5413981828483090c78584970e461a543908b21086a07541678afb04d2109a088c003020e17441698903022208c413f827311ae28ac52189691442293416482b70c55044600181070ba20f141a6400d8006041c16088f10006041c2e88243022207ec7858995051609045a2823b059e125c3908249001909062e882431642107c5a28b0d204200e4181824115f638dc11485bd03b63a320fdc3c112010446001810705820ba2001c00315ba000c083865b0cae04440fd82731e16119424b8ae314fa0bac4c041fb88ca07ec57190211301044632b89511186033c49c4003820e196c32b82db05c204440e48003048e2dbc4ee8bf717e6252c15b8645091a1a4c5cf81d50fa227145e242478006072432d86570582060c12383370ab6271460c8921071b045c150433788ca3c2c24b87210e461a5419b88d9134e0c0c4e14337979607545ba42478392195c461895107821f444e2824283073c2c0e4818308ca091c2ad8f590146125c23287210e461dc434a8411028e191415b8b74848f119478584970e420cdc3b889c3071a31d45e541839186253448f8951072e244c1648e7f04be07f479887770306091a088c2e105b6041c32d8657167e3c2c1e9890108ca10dc4ca823b092e003623287210e463cd434a83e9017e02f441e8b4515f644d46ec80dd022203bc0064437967e3c2c21b43d3884e1c1c2ad8b3f1e1644c42da89951202119421b849707a61c8487a8be8886f3e1c21ac77116822d1473f8b0c884f2cfc7858243132a125c4808b210e421c8c3b8869503aa2d045a28afb1cfe092458643378e421c8c3b8869503aa0cdc5ba441f920202a4590434d869a033472e441193c626cc4ef440f9c72)) (q (ReplayFast.packedGroup 6 0x28540108129007e0b8475f835f0839008602a82e1007e0004019846f16ae28542fb85ff0bfa008402188671026422c1b583090031010e19d80430a5a1d941958f191de2396c6428ea88087138470d80d71cb100fe1e3803e80633cd434a8f37006100fe000803305c214cc75f8a148063251c050809d0062020c3188b32805b283450c8c9512c1009623281ef1169008670c80d71ca9000606680008013126434380da800300040468021000200b41e78033057e02240428129025e0e5c7cf866718ba442c18582ab13d20f1c32b855b0afa077c01280088063038c4824021805a00842398001079e00c4046812f07ea0fdc2e283128063011c02183f48043000401680330cba123c094904e80030b6c1708033000201fc016800105c200cc1e782db057e008402a80f5078e2afc1838fc7054e3f4c01f8031065614841b6403f80aa1974247803f03820d6c20b4021815a02ac0c18137007a1074196805a800300b4170803300020b6c024823f0cba0f14239823f057e015408d8021203615f4070813701f602c401b809b012601341958521032e1452026c473043a18fc2a180308093046c038841c80430f3c026804907e9000601682e1006600040a582db057e0f1402a901b0132187c32b84730afa040c8478019012a00840e5816b03b60ad4875863e820711cc1e783f707ea18cc081836f0a4200c40e690b70a85040e39f8ff9038102661e7865d0c42123c01f81c10372149c0b581d3056a27a48278045879e048c1fc8ff9082d000617080330792000402a402d813200b4081811b01120112081c02d01320b6c170803300ff040c32e855b18ca01fa081c48f0ca6040c03fc11d00fd040e0b68c65037a41e2016c02d011a040a016c099005a0b840818143096210741ad81c08297003c0b680948287046408a809502da0e5a081c3c70059038e483870111f1028612d8631080226b204cc3c50059025604a81b90a423e9a03fc25704aa08140ca839680b71cfc0a840018032000416d8103096e01c403f85090a1a026425c805b03722d1c32e80b103a606dc010820a80ff0b6c15f8f39012a341480d80b103a600844da4071a0a20542033c32d00fd0116042814e805b0b6c17082bf008a019c03880ad015602340c1802d01420386196819500fd0286016808d015602b40c18137072e038412a402d811a02ac0568183026e418c0568397096206e401681d303ad01c6022808d00a9019e022808d008a0b84019805516ae028c033892f087e1c843918f350d2a11b40a38143051e0adc0748137020a046c39f8b47131612040a5406786d60dbc0268527062d01161708033008a019c094841d20a201c47d88e951f7212dc25584b916ce174c383865c80cf00cc02a8b57014602b4055829108ca060c21f81370e4603a4869404585c2011423382e1008a0b6c01982bf00aa028400c8f3b00020b6c15f810301c61434033809481c712dc0dc816b0946074c20e80e30569040e7d38102814300042be80a1091e144420e80990af601e40e6824d03450116019905102a201c47d88e951f7212ac0dd8ebf061e05ac88f848b008a2ce20a8d1870205053e0978263072d040e22e81c0814307040dc84e51fd902764848631028e0adc5bf403f891e068c39f884a80670afc01988f1007d01ae7c0845b03bd00fe03580330ba20afc14582e3054a05641e2857d0c2a027428e850b083a04a401f409d9352053c22286110b5a18d4213408f89262672035c033051605640478f7700d5023e0ac806b078e00cc14580cd0c2a1b240428129083d01ce311841109b5011602283e307ca04bc73640459daa04bc1f38e66807f387401f40338066011416f808f013a02844f280c7202a01dc039841c818f072415f90391f01028604782d103920afc14485291ed6023404a81c1005a07ac0c98075044e3dcc01782b50b22184a04ec08f05be072415f809d07f63e044f381dc813b023c29480a1011a00b404a408f85a20b7c0e48159057e408c0ba8511011e02747b48f670aee01040c6862503be02b4055817f03060644046813703ae0e5a04ec1752046144404782d105be072432d8159057e01f400c8f691ece15dc020862518fe077c025823d0806306404e408f8512040a033c1db001101160ac80450cb601aa022c033019a14a4144808d038605bc0e08d051e72196c15f8045065a1cfc6c0811b22c205e41308137040a17541f88397078a3dfa022c36d06de0f141cd839903c610748318115006d00ce21b800100ce031c15f82d1008a00cc05d828b05be072432d815902b63cbc24b87230cc20da404782b521d6082c30984af096e14ba047c13f08ae114407a841902b604140c18c97009625bc0f088b4808b0724337808f008a4362019c43705160b4416f81c902b2440c08c813714d200cc228904e820709d4125906881cf1a8479a86951e6e1c8438840c782b2196c033806b9e5e056c4b084970e4228642b38a0c80cf000403382d100d6028406380ad0156060c1b4841c818f0afc16881c9051203d417582b50cc20b7c0ac8437041643ac7b486131ce20bfa050c2d105be0724144865b057e028400c901d00263ce402d82a10a4a063c2a2855d005612f41058ad481430b440e482bf1f0203d417584a70aba0ad425e853b0b2a0bfc10581ab034e045409b406b85a2) (ReplayFast.packedGroup 6 0xd8a0c6c999133610ac218899500b2264a0c5cb1500a22cf20c4c46508be23fa011c8ff004623ea0c2c7230e420a0415e82cf03fe027487a890883070b3c124417f88c6117c59d41798e421dc434b8a7282eb10ac2618af682e3123423d84970e421c8c3b8869502e21a5c5838da3162505c65a88957165105be23a808882db241417388fe82c7164c10541619c96238a0afc7230089054623182dd092e15143918335204d053e0b98bfe829718c460380a307e504ce215813282873cdc34a82bb0c62250c31780a301d215140b040758856176403a413588c6119448c41338bb230a2096c46508c224ca091cad7085e2aca039c47f00e50476232845f128900c60b582c3045e0ec40748597006104667c190f48027044c4ff400f8026003c09040fb840a03ec849411584d207fc6c2908b002d042e08583290aaa16cc036874c822310b41aa410b87b20df42ba874c80df0b6432a86d9035201bc14d810b00da06b4017410b8caa16b47ec40af83fe02ba081c5bd064d03fe32a810281fb195407f40f981f203f4014406980d21842081c2d902c60c5207fd0f30e9a09ec22584410aea15cc1a4802f0b72299c31b40f58b620cba071c2bb0309035e06b833081c3408c79689e5018d035e09980d681bb072416a834c81b738341dc821081af143c82881f2800b037400240b184e207a2056c31d063e0f82050c47f2235027613782ec80ff073c03f409b85560a741194099a1da1c8204ac61d06ea15c47ae906f0776102c14986be81271a5c4c6408f8d2e22f2046c697136d022632d82f4810f09f48a04085831e444412981050672091203fc2d5201101f664a88ea80ef3254546407588fe4484320407388fa2b42038cbfd00ae24ba035cb31192a2d3a033c47d18f9016e4c88571133900c623d803080ab0b5413b404d81fe042a022c42303490036000800c807b072460c403385760622018c45f033d00b6162803b0c75008617e82fb07c1004679b8fff074900060008011004200b414a803100ee279480a80c6806304b4118402d84620afc81181750a22092c08890688043004400082bf1c0d0046066802d0022000401082bf0116021c09a8129025e0e5c12382e28023008401e8001006614cc1e3813500210086066803d000200b42e88033057e057c36480a3015a02ac1c9839f0222060c1e3819d00ce0e5c09e83d718ba008401880fb20e500f6000802d0066011406682bf050e0b8c15283a305a602342e8815f0d92028c05583a103063adc09b816b0062418c01e4045857e00040168287019a0b8c15182a5074601140264031928e10fc39080310e45013606687ce808b04a4097808522160e5a016c001005a192c01980cd078a011409a86c8808b03341e2804480931bcc1a940479e862e92022ce5d1d823c140478fdb13222c7c59882cd08c217dc60e403f9662030c4cc402d800215f4247818a80370b3c0494019817e02f41ac40119e1e3b042a78a14800300cc00080110032006c17f8075202a3e0425c8090803700cc000801100320a540e482bf0036197404889c51f020e8c0558183202a01dc20e401b800200cc008801903d60a5416881c9057e123c4f2801b018e02ac0c1841b08ae11541398256803700cc00080110032198432b848f0c4207ac2b481c9057e3dac143806d07aa106c08c8f73013e0a843a5854502523eec4a3849d087d006681181750a220a540e482bf003219747b380911ed21c1c4e28f8103be174c60c83a3050e064405581b1007a060c09b401982ea408c16882bf003209cc0cc8cc3040e0814242818c80330afc168902302ea006428881c9003610441ea91030dc20464022401983920e8c00c401ba04605d42888073052a0b440e482bf1f02077c05680ab0306006488186e102fe006c0228457089d00660e48f6b032201b436383968023000414a82d103920afc01f801904e6046c04987f1005a011c10e8117002100b600c800102ea066481182bf007e07241688093031a3064139811b0fe200cc01685770cba3d9c2a881df0096100a016c3c50002408c15f81c90032306413982950066195c1f780491f9600b2024c0330032195c00082bf052a072460c83ef078a09cc8bb802d9d7600b2022c48f084100660008045008e02ec00c82e1007e0a5416881c900660afc32e81b70c660fec1e289e50cc20774063820b096e3da417f80751942069c02a836f1d760c64024804d1e66256c5ea83751f3901560e48c791f62084c20e81050246010c0f640458002408c00c803f052a0b440e48033057e19740db8f690416190c0c64019800200fc14a81c9057e195c0f28019008e0fec33084a71cc6082a00cc65717fa000401f82bf03ca123c170829503920b4422a8033204601f41e2857306fe028c00c8021220611dc8278483020a0454091837121d60fe42ae804505ee3aec19b8e57018600e45c9404d93da26dc165870480932efc5f089d308c230c2023c1c9057e01aa01fc02b01ea151463f402d94d6236c4ab8a46804318841d94001819a0004012803f004200cc1e2802d091e011c1ae8129010e022c20c83d7072d011e012802d0cae011c83980fb01fe048c82a8396808f00b42478621142a283c21f84310e4637e479b8393073e02b405584a908b20e5c0c18241065a0fa2021c3cf0711008606680010066)))) (q (q (q (ReplayFast.packedGroup 6 0xb409b8017001e016408280b701a2009415780390e4228cc79a913481a3259c218896c802f04dc15e81ff0b8e3f8408d8c9f022a03447cd819b002d036e15e802d05a2056a064cc9f03ee08d203cc0e30e45003e15e800f02fa0a8c100807880c307fc2e3807f01f100b61b1802d0202280c46689fb07ba2802016c02d00c101e6007812102fa2d2403c90b480c3280c4668a0107ba27ec0308107079e05ac2e590a307820f1475d4061885604fa016c02d03fe171c15e862100fe03e48708fe10706036c2db80c900da0b6431084a300c207ca06dc115066607fc2e3862100fe03e47f08c9f07062d2c7cd80d186da036c4fb40b79e5e27ec06887210ee228045028e7f13e900b632b82d1016e193c2ba8573088200b20adc65d05c504fe23d815b092a1c8479a895f1a8627d203fc13f00fd065e4b88a331bd2294a0cacb9b0d2e2fc20c6c46308ca2562045c08b026d062e22f8045079a1b4a0c4ce7d1e3a1024782418781522a7204bc13b092a1c8479a8723059a3ae46148c4b226a054c29b84fd0bbe10341bd9001076e025c336418599f22b420c1cc95153d05e623e897c82eb13542b8897c82e3064c017416b97d605aa0b6c575097105ae03684b8829f452c39140db9c1a036c1dc82510641053632a8c0e8273196404341278326147c0e0411f8c622b6202ec2ab029e0172081c33b208103de39186950e421dc43188aa90d2e2bba07ac2ab040601b40f84087857a021a073c6570e3103661b990e280932bac02491231551034e47288f305e623b2057caef11ee2bb40658ada814310cc5584093959a10c4563406b857612046368ba5092a3e24002405f8576039a024cad908622baa023c46308ca232201ac985086225fa018c46508be2302011c46308be276200fc011131612040118af518fa1c8479a801f1602255c47c401f8022262c0188d4315e21d8c00f4023802200c4011801f1316120409d88f908ca125c39180271602186c01a86bf07960f3457c847101c500d6008898b0902008c47c8465092e1c8c79b801f004e2c0472585970d2a18c405280a305ba151c2a282bb0c3600c43908f351a862bc41678381051604ec1b9803516060b3464a8127023100d632c8aa508823f5c30783af06c20f1a018c00d00470044538401f80222bfc4c5848114e2003421588f908ca05d439087230e4e3cd43b886951e6e1bcc6a18af104e63f0c5818363160212444ab863112863aac603859715ea028c0748af90a8a44a468582f715e6146406c83528023004402f80470062007c2318035057a0034011806b009202740c340498c4e439c166847f08c605c458580a1067e170c692849705ba33fc805863105ee2c14393858301a610a4024406b85760b3409d847f08c6186c21183cd008a31b475c8c29000e400439184fd0bbe14e41db80970d2a054c6d1854b07d5008e00682bd00d6008c47f81ff042901ae87382cd084601aa023c031003e00d423f8463057a003424b87210e461dc434b898d013a22e2018c01f006a26742408463001a125c39081851e6a350c58a401f806a00c409c8465008e024c00680af08fe439c24b87211e6a44d4082801f1626015c58540af801a0f3421182cd08fe18748738ba518da3ae48008105076e007c584409388fe266c32d816f01ea263c63e899502061c84876898c808f00c42328035133a2d4432d805701ea2cf45a2810308462c540878046806300d448488b900620034211845f059a439c035cba5020a007c47d403580d625cc01a88e10902189c2318a8514f60bbc0808a77092e0d3c0fd8179020d00d64708481023e2a148828c7509fa0b3415d84630ffe02842b5849708923f8c3188943030a152c01a80ed14e600641b2406b92e601ac2328a85192a29e2035c9090062117c64a88fc80bf004432c83668063241c02b88fe8047242487388fa802300c4008899904fe0af44828a81001a120423184970e421c8c79a8c671a8607fc58840118062017c0358023001a118c7c5872304fe0af4008800d08c63e2c3908f351a861c8c79b842b11f640642cb862d051e0622011c00d08c63e2c3908f351a861c8c000827f057a008c79b8eab18ce07fc585402388c610ac240816d00460a3c07b406b8062017c240827f057a118c03583db11c21ffc15d84970e421c8c79a869518ce07fc53982c9007200140a6406b94f60f74470405f84fe0af42318973001a3e2c39180111171001602f8005028900c6049806b169a00c4215800d150500c6049806b04fe0af424c87211e6a2a0c0068d43162607fc50b803102d602bc59d406b80d6062c0c18905169e11942409021092e1c845408f35001a102489a41838856060c02c80030e31062e32b871903062ce4211800d1501060e2158431001a29ea011c023120101ae035819503062d044828b4f21ce11941668b1101ef03dc5d24183832a01ac240827f032e119424a87211e6a1dc40c1800d1a863f0c0c58b1503fe00c450c41838902119424a87211e6a2a140c1818c832f24040bb8908831b29f46a18a72831333e447e406b80b206240ca806b00b2062424084950e423cd40008a85224644d4082801f14e5024e4cd818d032e265423d88b908ca26647c587210ee21c2c0ca899d012601444c980f70829065e02c899308be26640ca899d224609044c6419584fe) (ReplayFast.packedGroup 6 0x1b401d800f000a018416c87231e6e1c8479a8283057a00ac0838d43155223947258c67180e165c10185451f520f640b9802f032603d2015c62102020f3c247806b1f3e1514015839480db1c8479a800f050600ec240800900da07a432e406d80761c8c34a80090ac61c8479a800f000a018403580031a862aa44728da3153901ae1418101057a05b402e806b1f5208cc76d8173040601b4213406b85b2172c2db806d005e07c474e85430322027a02ec05d0b6e026a030c65d001100ee0028057001e001402c87190006120401d87211e4a125c23288f2807700141418c6305461724080809b00a23cd46a180e70c8a2aaa01cc9b913de1a5c4f0403583062aaa018c46308be2b62002c03b00622624002803900d500c601d8031000a00d403780ae806b00ec0188985006a448c043897680a7117c03e403b800a027401d814302aa00ec0508005058a187c62e805303fe09b42e3806100fe046c045802880a71194049803a80930b34099403b800a00ec476845f009200e4040404980760014024806b11ed012647988ed08be0b3409980d305e223ba01dc005007601bc01c848108ca125439186f90e423cd40248053155620245508aa3045205bc1668c291d7244d46258109030e151454e85df0bc615ac08680bd00420e2a029c2851e6a350c5718c570cb605bc05a83871c6d0126002803b0072120423284950e42022432d816f016a110c2208e43191a014c562403b8902119424a8721000a02a4024803b010f09ac007403b816e09fc168800f010e000c01d802d1555012600280a90902119424a8721009209fc168800f00762aac1648184809307fc13682d5009243d450240b795da09fc168803b001d02a60358004813b0b4432d842480df0a14162861f00c205a201dc7711e6a191400e81cf03a2064c0c8803b01f2026a035c657010e003a01cc2d90caa0a142de90fd00de05342208651200a185a011c2bb0d2a3cdc86181448013021c00440058046251c002803900d623b404088f50c36120424a87210e163cd409d8159020e350c1e688e50dae0b5c082841318020ed4475406b804612044a38005092a1c8c3908039050a01ac05b8107015207fc15e82d1013a43d457740a9890212543908f351a861c8c79b80f715562aa4054861d05ba392c15d84d3012d02de03580230902251c00284950e423cd417880b7192a37a455540b7959e1014568406b800a00e416c82bd07f900160118947000a0454097810705a2012404940058046251c142800511da108c21788ef11ce01ac040c07d11ed0016240800502b2041c2118ad9057a2b1c24b80250e460b2404e8aa0800b08340028aef192a2b3a002c4810576125c39087231e6a1a5479b89431c960f9c40d8adb226a00146254023928e008c040897f084626040ac82f1131202be0ba897680d716c40358760810322dc0118947130e0aec15e897f0f7e255c24c87210e461dc434a8f37013a18c44a180b70c5e25dc05283df09a616642a3895f027226241658eb920de15b41f5912a80d7148c0364049831e08da01cc9470046120424a87231e6e00e447a88ed11e63b0c1478cf911d500e64a380230902125439182bd001e0a0c01c8aeb18ce07fc0914039928e008c24084950e463cdc0078039015e09ac8918081009100e61068023128e120424a87211e6a1c8c79b800f050600e41648de9159e120424a87230276186c15d82e702a601aa01cc48103d20204554402392fe22dc4c38985057605e4173400f801e00240118101226217242c78b82804700e400780090c3e0b1401180db02b60474049415b807210c44fd415582aa04bc56f415588560e720a1c8ed086223ca06dc035007103264728de911d500e64af8009058a12643908f35001e187c01189f51bd227e2011c1ff04da036a004c115001200e413f8023027e040475e8597024610ac21980c9020d04fe231846511e903260648acf077a2aa2064c0c911d62abc725822b0eda0a5c55c40c9804a126c16480c90e45048e0c68acd077a2a9a01cc115008e22dc4c3827f00720486391849b12f9045600481150046251c049c1210592009404940a1824610c4050412f884610ac56b4121954210c4553402384fe0af4011800e822b00d4004c0090202003c15e827f224e07fc08a8121025d04de67c893e825f2aa41648cf9159d04862408463092a1c8c08082bd04fe449c0ff82ab05a203241648c6d0176432a064cf370d2a23943188e4b0192061a08ac96f008e002413f88b702aa00e634a8f370c6202dc01c80c98b2e050a004c00f04fe0af48968009090203244a384950e423cd40ff810f955237a456740db80c2449a064c009001e032413f82bd225a251c1648c6d017608ec16882ab2195034600c81c681930b4413f82bd0902251c24a87231e6e1c84240808103fe43d489380af0c420182040caa111ca3aac553402383fe44b2004c00f0046041c04082bd04fe0b44094812f0192449c15581ff0cde432c83480bb03e210742268435044a40541d480390011008e011847b092a1c8c79b898712fe22dc7558984816f392c45b4039997e25ea016c2c9021e0c1421c8ba4804b030c224400f84fe003a00bc4230856295a007c0db0c3e0af4016800f0202018405b80d1004a0abc3908f350ee2065c63a8a010bb610c4514400f81b6)) (q (ReplayFast.packedGroup 6 0x125c39087231e6a1a541ab80c11bb1010e5578c95156d00c6232800312ea25f44c08979056e126c0189072806b0b0400c8057006600242328471000611ec24b87210e463cd43b88695006a350c02181e70cae112c7c780730856020402f8fc681032a6c0858a7480e7350c553810b1501010e001801900121194019805708f6125c39087710e461a5401a838107b6020c2158fc3153220c45688ab71bb21004040830701d203bc07580a3014a0c9403683f90dce18cc1808ee2806b015c2388975018a25e46ec81e7060e03a47e740338012119400c84710066024c01a8107079e010c0398481047e048c21984950e421c8c79a80e3021d01ce2328073010610cc24a87210e463cd407180c881072b3464a8aec8087000c4ba898712fa09e44c24035806a024c01981f5016a10cc56f40358012000c2328627012602b405b8481092e1c8c34a84010e423cd401a80d5189500d601980ad0012119424084970e423cd404185190866000c00c8627012602dc39186951bb203a419d83c715c62b446f48043006a3bec7fc8f3a81072b340418aec815b0cec1e38019058208b4049803312fa26044c281f50866146477d89891fda1df2049c00900660064238800301a2024c0b287270de61c8c79b86950e423e44214833b00060f1c06582bb1fc618c42a280a30756049417b82230159032e19d83c7085211945758a9701962b3a049c9750126261a068c009085200cc00c8471016a0cec1e381650e4e1bcc39186950e423e443b8842908ca000c06280d1192a05dc56640d195322b4457680cb8802030c18d85190146086406c8350818b25f44c48239130900ce00c80570012119423880c5020e056403984970e421c8c79a80330192261a062c28b003200240b287230d2a1c8479a842900ae0cec232847100060f1c0818eb50cb2031406482bb1fc618c4071854501464332064cacf01062bba062c9752292261a05bca97151a2a4464a81f5153102b65468a9506360d0a004c00311c6002447a80ad11e644343b686ff04ce23aa056c00911ea04fc475828b0006238c15c88b7192a099c47b87230cb23cdc8b2862c801323ac00c8057116e033c47b81f50cae23bc004810b11c102766858fc707a2173a03bc2671279017e7828d7d0879017612f81fd043e37a202cc90500922402029c14b01c500c60988722804710cc23d875d00b90066011897f0902000c547801900622b6424b82b9212e3f8c3908723157615142a388ed151e2b6479b870115ae0a2c15c862d0b2e1a5430d881b2292047c0a282230146029c05280eb041e04940288adb0cb23a141e38d5502f6185a028cf3502760b3462580d10da90066160802312fe12040018a8f11da119415b849714f61c843918695028a051c07580ef014a02dc56b801915b6195c70389fa80331dc479a802314f60b444bf813b103618741668c4b220a39fc00c856b1542071c159404586062ae2011c023018a120422f804500a6125439186951e6e455465d88cd11ea014447084f501a5014e240845f00b2050a028c2c10902117c24a87230d2a455447b865711c2381c4664045818a008c240845f0006238c54a80cb003e2a5c02280771531011616080030cae381c4f94023818a0114011805102b2041c211809b014223d2028c48108be014404e824311e9008e240813b08be000c4718805152e0aec30d909700be125c7f187210e46152c2a38f910d2a3cdc0118631028a058405380a501da16641ef900100a62a640ac8659020e2a346a180ad01862a1c8b483be80a732546258379017e0c92022c0c50902117c06d805300b20564477804511c21c8407e8f350191028615b80a080a7031406d848100a2014c04ec45f192a12048aa86950e460272028c45f000623dc88d805081b7196c16088f1003d0316001897508be22dc8aa8695024102de32d82c111e1028622f80f1014102d632b8102815f232c0d088c88153232c04788c2814312040a78494813f1914806408d93da02344ef409d83b22b1a04dc341008902664eb80651349024e0328984811726dc38089b88113044c07d4087924a32ec48e4081818a0434600407f934210a44d3407d88ca118445f40719e6a1dc419e9134805309ec08b82d5002600a2037c0b51e0a38fc2158fc480db409c7cf406b91ee11940018ac515320be424b406397fa11ec49a80631265017612f85dd022100762d0801c80b3446c8aa4051a2aa2a62015c91b0d2e242a00ec25f0435003e16983fc8013239401688f2800b1c8424c4003841a007c002800300ae055c02e810708f60074080834f027201ac4bb80991311000e00e88b70012000c0838465001e0a0c00e8005130e261415d842b1f160af416887230d2a3cdc6338da30c5a18bc0ff820312f6165c2a289771f52448c0b9898901ea0f640b8400388ca002400e80050e32000c028898512ee10ac0739123131100260028059001e0024015865c80c32564492802d129d00ee5e9842b1791007601d800500c2055c02e810709020074035c1010b86125c24c80710852342c496401d800a01840ab826b00760014030815700ba041c3908f351a860a140808139003a2aaa02ec28503f606cc2948f0c803b0b4415e87711e6a191400e819300b900b6215802c80c3018401d8481027e125a015c06b0056158a030c00f04d6) (ReplayFast.packedGroup 6 0x44d420686d70cca0de40e38037120e241447d82b905160b3c08c4025804a005c0108177019e00247d28b30804b005c06782cd0c3a007c0108381090204ec012817f092e30742248cff0e421c8c05f80bd0ad63cd489a840d0dae0de401880378d2a0adc6ec8153070900c600f8907013623fa012c0cf004a117c59540258012120424b87230d1e1c8403887070b2e05dc1ff802700a6016200bc04f001e00840128b3d00622d44007801f08c6120424b82b90e461a547f1854508e22424318801701c500c6007803108ca2422018c021001e009459e801f0902125c39180570d2a2d3c21580cd0012156c4848dd9080203a405181c5081e0e440364025801e007c240845f092e1c8c34a9155121100862408011003e008430d862708c60ae408384970e421c8c79b862d0c5e168c0128071068a025a012c01f001e0d145944021806200840678b1e8043007c008830312020ab43908f35226a0b34230844919fe307427e85df081a02f405f801f0606241c23082cd0266007c181802100ae2412010c13b08c21204156872100e2187480083771e6a44d408487230d1e007c18188ff0f2200841f6802501e6083c10b80508063007c240800f165231f4391869503aa2422011c4230141005e229834680271a540af401180020022007c00900220a54007800d0cae17441e2836302560622007c009057e003c008801700120004083847b026a125c39087231e6a004c15f8f611176350c48580b1119d004e0048001020e11ec00b8135092e1c8c34a87211e6a0044169891916f626b45b4842b008a33e4058828f007e15e42ba801316c5005e106801105a6008c160865700620f140048e0701fe003401f85730aea3c1405980168047008c5fe801100120afc000800d08f6003c03487210e463cd434a806b00c60d14464803700c101ae34a847b0022002415f8f6103aa2f4c4e4802d171a00de13981e9006d01a623d8496804708340088009057e003423d800f00d6011c24b87230e4a1a5479b867300d2022c0378065003a008c46489d900f226fa037c9eb1ec2231a034c06b008e0024006847b0022125c39182bf047609cc0348f6b00e501ae0088009057e003c006847b041a01ac214842b084606340378f6b050e01cc24b87210e463cd434a8d43170a248c03c8b9880e716540c7828c80df002415f800f001a01ac215818d08f6125c39087231e6a350c034406b8022002415f800f001a11ec24c87210e463cd46a1806919123dac14381e900d6002400684990e423cd46a187230d2a00041068065172a249423280a1173601e406b83c7170e14ac28c875880d3004400482bf001e003410682d3007e15d4009806900d72eac7b0892280d30194518401384e6045c009848700cf072415f8f81053e128201fc1c901c1004600882c1007e195c174403f807e013e0068008807f013c0088657078a033472e84cf007d013e00880318cae1744018403791ba075452440118012013c00f8001020e0afc0328011001e2412008c2bf001e0004083847b08c6002c00f809b00ca0ae400882bf05a626645928b39092e3f8c39087230a8a3cd434a8d430c6201e458880a3222609cc044830d03c60aac5918036809f0024000810708f6007c008890713361194033849716761c843918f350d2a350c2008b130146013c00f846500ce2cec066843b00d1013e13982bf0cb20884027406988ca007c23d84970e461a540ea8b2700222d3403c842b078e394a027d0f30e9a3f3430890770a12013c2a0807a809f11042259083009e0fd202fc05f0291019e23d84ca80bf101c1df405d88460572029cb39003e0f3412e404998fa268a022cb59005a2dca021c47f08ca0b92019c47f08ca027a012c4230315006609e80dc802b03940b14011841a0042005d11b1b450026005800900060094240801918fa1c8c34a80331b46005200cc0190012002c01284810086000c4748ac31516204415d8fe30c36125c2a387210e461a5479b84011bb2392c7a880a7014a03a40758597041e2b041fc8051051632740358659030100ce47a81d5152d009645b898712ae25ea00ac34511c5002e0048003002a07d40128abd11de2a440058ac8804b006400a865700ae00241e2806e802b005431380090066120403582cd0086000c05b8025008a23aa021c46508c223a2019c0190012015c00a803308ca12040358049010500ce479817711ed0056004800312ea22dc4bd897d00170adc00a8066801300c4005810700be00cc00484650032000c0218159047e048c029822b157e41cc54b8acf1552165c07482b700b9014e55783bd1535002e02f848100620024232801908e2000c039830700161c8c34a8f3700d201e40298a9680f30c1c6ec840101d2028c04e8d0b09ce01b2034c019001200c402f848100e6002c18380430516196423284710e421c8c79a86951e6e350c0298a83155201a43a64073808600c4019800908ca000c5448aaf156a126c0328723156645241458659205500d618380348087017c01880330012119400c8043060e1204232849708e21c843918f350d2a3cdc02980c880bf00c4019800908ca0064238898712f208ac183810708f600d624b815100f100c631380330012119400c8003006a00c405b805f03ea195c564802514fa0b240858aa280bf00c424084650086))) (q (q (ReplayFast.packedGroup 6 0xafc1e1401f801e446c127401d800a008400c80170046009401480df05720b44231804f08f6005c00481c90002125c3908723003e3cdc00e4029804a013c2118009002e251c61888c0804b013c23d801700120724007895d08c60ae461a849705a20afc2a2872103c6232c4a08f351f223cb4061856900bd008e002804f08f600645fe8023004a125c3908071068a22fa012c04f00462ff423d8935055a1c8439187711f22025449f4023801e00dc4ae40218032001400b8009009e0afc23d842b085206340118025005200841e18bb900f21a4c03889ea8043005c00482bf00460094027842b08f60004016893b004100b6181803a8053001402784230856002400b801917da24ec04c4025809e10ac0c6847b0012005c00783c31805008e027842b0012005c007895912b601dc15f87210e4601c403740198582005c168829900320014027842b08f6005c00480010582003c011802508ca00a42ad8f8101461004349877100e20232014c005009e10ac00c80090582005c23d8023004a07241688028804b013c49190e7118d0066002804f085611ec00b800903920b04168827300321d8c0118025005a00a60218303138d009600b87630392231c3e88c31138a04b2011c017001e256c23282b7092e1c8c34a84010af2028c1a58bd4800f10ac0274005800a001c00b800f0012013c00081c9004630e43908771004a0b44005864500710096011804f18721c843b88f3500120004007800b175a350c01c4023809e11ec00b80090392008c168802908c6125439087710c8a023a011c04f08f6003c493895d08c612543908f350045002e00b800d057e0c4461c4007802e0b54002800b001e0024027827303920afc23d8231000e119415b8c390e421c8c79a86951ec210040518f8103ba0a7c253816704b2006c01983031392019c048819b04ae04a44f28127018d006e00b8f81057e072425382d503ba0a7c0b382590176003c4f7824f0292019c08287f0800f005c004804f08f60afc0e48273004a00a423182b9000e019424a85450e423e040ef88d90096231c84b801b117d00a646482cd026d009600b8009009e11ec007895d08c60ae4032849512b61c8c79b8037003b18bc31685450b2e3e04026801b815600a2002c01d0036005c1688009009e07240028465187200cc39087230ee21a5434b840101463e042ad8050800b0024000801703920b44002801f802e003c3b8801e8037005c004804f058e0724012846518721c8c34a8401014609cc7c0829f0ab6006c10e819b04ae0f140948446804b005c00481c9058e002c044801d00ae09cc012802d8ab627141c6803c804b0024027801709321c8446c88c700fa011403a401d801600740128465002e003c004804f18721c8c34a84010146015c7c0855b03aa2f545c7802d1395009600b82d5003a1194004804f058e072461c87230d2a100405182731f020a7c2538551003600bc020819b05fe142412b89e5025244cc063401d801e013c24c8721003a3cd449380239a86232a00ec01705aa013c23d800f04e6232c24c87211e6a00c2009c2d50109002e00b800f0016251c00e801308fe125439087230ee21a5401182b7009e10048aa80a3032a002400385451f01008e0058947002611fc24a87231e6e1c843b8801d010e1a5c027401d8016251c009847f092a1c8c34a801d22aa005c00481c9128e11fc24a872305aa0afc0198f6113b10076009800b128e11fc24a8721002e007413988d91181007600b800f04e6236405740138016007400b800f0012013c15f801318720c445f8401d801e25244ae809b009d002e005801d0046013c00b802508ca30e439186950802028c01f8008804b12643908017001207241ff800f0ee20b4400fc645015100760058023009e007c23d8025092a1c8439187251e6a1a543398d43001e00240138469003a276a011c00b002e004616080090392009c383855b20be099402a85d28017005c011892f0022041c23d84950e461a54005800903921c843b886971e6e003c1688047057e021c3228f610071011e00881070d2a002c79b8017001209cc15f88d904b63d8418180131781002e007846b0136002a011c04f0046011c00b8009039224bc23f84950e420b4432287710d2e004400780a900a30c0c4d84047925e008c23f84950e421dc400b800904e61d8c46c804711820c0c4e04047802e004c463838f008b15a42ca88b4804b003c49380131739008e497804f08f612543918695001e008c01289ca8047005c168892f009e11ec24a87230d2a1c8479a800f1a86008c49382730089008e027800f004607545e14045809e11ec00b8031810a00c201fc55b1f0100de00786270022041c23d8345126d002e00786270022041c23d84631786002c4a44031801e237a009c01322a9008623189c70016231a00fc00f08ca117c4a44017809e00dc23d80310042005c01f8047092e007c4cd88b90e460b7434a8f370a8a37641d68400807f00240078fa511722664232805b00e900de0078017133900c602780170062007c4cd809b132500c600b802100121c1c2cb801f1326017445c402583aa232a010c017003e00844c7830311710086007899c802f013c00b8021004a0e041d3817721ce033c166861d003e120409d8497183a112467f87210e4602fc05e856b1e6a) (ReplayFast.packedGroup 4 0x2200fc01108c60034002801711c6005661888ba802300340028017002a11940088019151e30c44d24011802a1194006847f092a1c843b88005002e002402781c90d2e0b44019801f135a00444cf401f809e001400ec7210ee21a5c3918695135a268c4cf85790ec60a3c81d89aa802b001400a89188033108c0274015801a11fc002891108be125c3908771002e003c027802b0022001423f845f092e1c843b8804f0e463e444868095121d0036002800f16da246c00a8b7f15320034211800a802b00140078b6d002e00240278423079a0054013801116fa2d6c18289ae802b003c002891b009e108c61c87230df21a543908b6501722daa002c0210032001400b8009009e11ec00e8465002a007c14582bf0786005c1688465085211ec0e48001001e00944df84970e421c8c3b886950072100405180671f020aa40cd8faf1bc204a412b40258646005a00fc015003a1194027847b0012006400b802308ca002400b83031862272200ac01d08ca013c23d8009002e008c00a401b88e21194027847b0069005600f801d056e1194002804f0852108c23d8017001207240108019001e2fc45de8307092e1c843918f350d2a10046ec80a301d23f1c455845705a20a2c15f82b50036005200fc01d056e1194027847b0012006400b801f0047)) (q (ReplayFast.packedGroup 3 0x4c61889ac8027003400384650022005c00482bf0392013c168800500ae004c2ad8f59014600642158c31135500662328005002e30e4019872313561a540d78132802700140278009002e0044003846503920b44034804300390046027847b002e00240e4800708ca00140078b7f092e1c8479a89af1a862d6c139801100262712008c005001e00345bf89af000e013c23d8465000a003c24b87230d2a2d942bc828f00ae2df42158cf916d5001e00680051232015c48b8007000a003402b891709321c843b88005001e246c0278fc3117500360028017001a11fc0088463003e008400c8023151d008600f80110016) (ReplayFast.packedGroup 2 0xa0800100060a5400b4001800e003400280170012013c00082bf08f6003c008800b1ec224ec03f872300360122008c0050012005c007800708c60052007c04f08f6005c00482bf000e118c002800f0786246a003c00708ca001400b80090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28967 : (runProg 6 (evenMask 217) (s28967,get4 s28967 0) p28967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h40 h56 h64 h76 h80 h96 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4314 u22 22) u23 23),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),(R (R Z5324 u20 20) u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2191,(R Z5868 u112 112),Z2191,Z2191⟩,⟨(R Z3075 u64 64),(R Z6747 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z141,(R Z4623 u103 103),Z141,Z141⟩,⟨(R u96 Z1452 96),(R (R Z5428 u22 22) u23 23),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u45 Z2386 45),Z6108,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3357,(R Z7493 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z5109 u23 23) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1734,(R Z5519 u23 23),Z1734,Z1734⟩,⟨(R u49 Z2588 49),(R Z6374 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3677,(R (R Z7800 u40 40) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z934,(R (R Z5216 u22 22) u79 79),Z934,Z934⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R Z2839 u103 103),Z6582,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3946⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4344 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1332,(R Z5346 u20 20),Z1332,Z1332⟩,⟨(R Z2241 u123 123),Z5990,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6868 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z244,Z4684,Z244,Z244⟩,⟨(R u93 Z1488 93),(R Z5447 u22 22),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),Z6156,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3462,(R Z7590 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5133 u78 78) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1784,(R Z5553 u23 23),Z1784,Z1784⟩,⟨Z2664,(R Z6424 u108 108),Z2664,Z2664⟩,⟨Z3758,(R (R Z7831 u64 64) u108 108),Z3758,Z3758⟩⟩,⟨⟨Z986,(R Z5237 u79 79),Z986,Z986⟩,⟨Z1966,Z5695,Z1966,Z1966⟩,⟨Z2962,(R Z6616 u40 40),Z2962,Z2962⟩,(R (R Z4159 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4412 u23 23),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1370,(R Z5383 u20 20),Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z6022 u123 123),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R Z7018 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z5066 u78 78) u79 79),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5478 u22 22),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2517 113),(R Z6204 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3563,(R (R Z7711 u40 40) u64 64),Z3563,Z3563⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5171 u78 78) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1822,(R Z5574 u23 23),Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z6512,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩,⟨⟨(R Z1040 u88 88),(R Z5278 u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5800,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z2987,(R (R Z6646 u108 108) u123 123),Z2987,Z2987⟩,(R (R Z4200 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4511,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5406 u20 20),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2331 45),(R Z6070 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R (R Z7157 u64 64) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5088 u22 22) u23 23) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z5497 u22 22),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u113 Z2550 113),(R Z6262 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,(R (R Z7752 u108 108) u123 123),Z3633,Z3633⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R (R Z5194 u20 20) u23 23) u79 79),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1856,Z5616,Z1856,Z1856⟩,⟨(R Z2783 u120 120),Z6550,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3868⟩,⟨⟨(R Z1144 u88 88),(R Z5301 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2147,(R Z5836 u103 103),Z2147,Z2147⟩,⟨Z3012,(R Z6682 u123 123),Z3012,Z3012⟩,(R (R Z4260 u20 20) u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4321 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1299 93),(R (R Z5328 u20 20) u23 23),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z5956,Z2199,Z2199⟩,⟨Z3093,Z6839,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z181 76),(R Z4639 u103 103),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u96 Z1457 96),(R Z5433 u22 22),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u45 Z2396 45),Z6126,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3413,(R Z7530 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z525,(R (R Z5114 u23 23) u78 78),Z525,Z525⟩,⟨Z1750,(R (R Z5524 u23 23) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2602 113),Z6382,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3715,(R Z7804 u40 40),Z3715,Z3715⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z5221 u22 22) u79 79),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1946 u40 40),Z5674,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6590,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,(R (R Z4128 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4358 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1347,(R Z5356 u20 20),Z1347,Z1347⟩,⟨Z2247,(R Z5998 u40 40),Z2247,Z2247⟩,⟨(R Z3179 u64 64),(R Z6900 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4700 u112 112),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1492 93),(R Z5452 u22 22),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R Z6168 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,(R (R Z7610 u40 40) u123 123),Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5150 u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1791,(R Z5558 u23 23),Z1791,Z1791⟩,⟨Z2674,Z6436,Z2674,Z2674⟩,⟨Z3762,(R (R Z7848 u64 64) u123 123),Z3762,Z3762⟩⟩,⟨⟨Z1019,(R (R Z5242 u79 79) u112 112),Z1019,Z1019⟩,⟨Z1972,(R Z5701 u112 112),Z1972,Z1972⟩,⟨Z2968,(R (R Z6624 u40 40) u123 123),Z2968,Z2968⟩,(R Z4167 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4420 u23 23),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1386,(R Z5388 u20 20),Z1386,Z1386⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3245,(R Z7060 u40 40),Z3245,Z3245⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5071 u78 78) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1565 29),(R (R Z5482 u22 22) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z6214,Z2522,Z2522⟩,⟨Z3572,Z7735,Z3572,Z3572⟩⟩,⟨⟨(R Z746 u16 16),(R Z5177 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1832,(R (R Z5579 u23 23) u112 112),Z1832,Z1832⟩,⟨Z2742,Z6522,Z2742,Z2742⟩,Z3847⟩,⟨⟨(R u93 Z1070 93),(R Z5283 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z5805,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z2991,Z6654,Z2991,Z2991⟩,(R (R Z4224 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4568,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1440 96),(R (R Z5411 u20 20) u112 112),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2336 45),Z6080,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,(R Z7256 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z459,(R (R Z5093 u22 22) u78 78),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5502 u22 22) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z6274,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3642,(R (R Z7769 u40 40) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z5202 u20 20) u79 79),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1865 u108 108),(R Z5630 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,Z6560,Z2787,Z2787⟩,Z3876⟩,⟨⟨Z1187,(R (R Z5306 u79 79) u112 112),Z1187,Z1187⟩,⟨Z2156,Z5842,Z2156,Z2156⟩,⟨Z3023,(R Z6694 u123 123),Z3023,Z3023⟩,(R Z4280 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4333 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,(R (R Z5334 u20 20) u23 23),Z1321,Z1321⟩,⟨Z2210,Z5964,Z2210,Z2210⟩,⟨(R (R Z3101 u108 108) u123 123),(R Z6848 u40 40),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z194,(R Z4647 u103 103),Z194,Z194⟩,⟨(R u29 Z1472 29),(R Z5437 u22 22),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6134,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3430,(R Z7540 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R Z536 u12 12),(R Z5120 u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1760,(R Z5529 u23 23),Z1760,Z1760⟩,⟨(R u113 Z2614 113),(R Z6396 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3726,(R Z7808 u40 40),Z3726,Z3726⟩⟩,⟨⟨Z968,(R (R (R Z5227 u23 23) u79 79) u103 103),Z968,Z968⟩,⟨Z1951,(R (R Z5682 u103 103) u112 112),Z1951,Z1951⟩,⟨(R u113 Z2928 113),(R Z6600 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4133 u23 23) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4365 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,(R Z5361 u20 20),Z1355,Z1355⟩,⟨Z2254,Z6006,Z2254,Z2254⟩,⟨Z3183,(R Z6963 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4727,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1496 93),(R Z5466 u22 22),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6180,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7697 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5159 u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1812 u103 103),(R (R Z5563 u23 23) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2678,(R Z6448 u64 64),Z2678,Z2678⟩,Z3767⟩,⟨⟨Z1029,(R Z5249 u79 79),Z1029,Z1029⟩,⟨Z1976,Z5776,Z1976,Z1976⟩,⟨Z2976,(R Z6630 u108 108),Z2976,Z2976⟩,(R Z4179 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4452 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1407,(R (R Z5394 u20 20) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3261,(R Z7130 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5076 u20 20) u78 78),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5487 u22 22) u103 103),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2526 49),(R Z6228 u123 123),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3585,(R Z7743 u40 40),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1839 u40 40),(R Z5586 u23 23),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2769,Z6534,Z2769,Z2769⟩,Z3854⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2115 109),(R Z5810 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2995,Z6664,Z2995,Z2995⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4587,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1444 96),(R (R Z5418 u22 22) u23 23),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2360 109),Z6090,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,(R Z7312 u40 40),Z3331,Z3331⟩⟩,⟨⟨Z478,(R (R (R Z5097 u22 22) u78 78) u112 112),Z478,Z478⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5509 u23 23),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6286 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,(R (R Z7774 u40 40) u123 123),Z3651,Z3651⟩⟩,⟨⟨Z923,(R (R Z5207 u20 20) u79 79),Z923,Z923⟩,⟨(R Z1870 u108 108),Z5640,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2795 56),(R Z6567 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3880⟩,⟨⟨(R Z1196 u88 88),(R (R (R Z5313 u20 20) u22 22) u23 23),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2182,Z5852,Z2182,Z2182⟩,⟨Z3056,(R Z6708 u64 64),Z3056,Z3056⟩,(R (R Z4294 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4340 u22 22) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,(R (R Z5339 u20 20) u23 23),Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z5978,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3105,(R Z6857 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z221 65),Z4663,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1484 93),(R Z5442 u22 22),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6146,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3455,(R (R Z7544 u40 40) u123 123),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z547 76),(R Z5125 u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1765,(R Z5545 u23 23),Z1765,Z1765⟩,⟨(R u56 Z2645 56),Z6414,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3733,(R (R Z7813 u40 40) u123 123),Z3733,Z3733⟩⟩,⟨⟨Z979,(R (R Z5232 u23 23) u79 79),Z979,Z979⟩,⟨Z1962,Z5690,Z1962,Z1962⟩,⟨Z2952,(R Z6608 u40 40),Z2952,Z2952⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4392 u23 23) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,(R (R Z5377 u20 20) u112 112),Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6014,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3206,(R (R Z7009 u40 40) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z5059 u23 23) u78 78) u79 79),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1507 29),(R (R Z5473 u22 22) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6196,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,(R Z7707 u40 40),Z3503,Z3503⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5166 u78 78) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1817 u103 103),(R Z5569 u23 23),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2687 49),(R Z6502 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3794⟩,⟨⟨(R Z1036 u88 88),(R Z5256 u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1996,Z5786,Z1996,Z1996⟩,⟨Z2983,(R Z6638 u108 108),Z2983,Z2983⟩,(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4476,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1411 u123 123),(R Z5401 u20 20),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u109 Z2325 109),Z6062,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u96 Z3297 96),(R Z7149 u40 40),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R (R Z5083 u20 20) u78 78) u112 112),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1594 93),(R Z5492 u22 22),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R (R Z7747 u40 40) u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5190 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨Z2779,(R Z6542 u108 108),Z2779,Z2779⟩,Z3860⟩,⟨⟨Z1139,(R Z5296 u79 79),Z1139,Z1139⟩,⟨(R u109 Z2128 109),(R Z5820 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3005,Z6674,Z3005,Z3005⟩,(R Z4251 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4602 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1448,(R (R (R Z5423 u22 22) u23 23) u103 103),Z1448,Z1448⟩,⟨Z2382,(R Z6098 u64 64),Z2382,Z2382⟩,⟨Z3341,(R Z7369 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5102 u23 23) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1723,(R Z5514 u23 23),Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z6362,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3670,(R Z7789 u123 123),Z3670,Z3670⟩⟩,⟨⟨Z927,(R (R Z5212 u22 22) u79 79),Z927,Z927⟩,⟨Z1894,(R Z5646 u112 112),Z1894,Z1894⟩,⟨(R Z2835 u120 120),(R Z6574 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3884⟩,⟨⟨Z1200,(R (R (R Z5319 u20 20) u22 22) u103 103),Z1200,Z1200⟩,⟨(R Z2186 u108 108),Z5861,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3066,(R Z6724 u108 108),Z3066,Z3066⟩,(R Z4306 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4316 u22 22) u23 23),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1287 93),(R (R Z5325 u20 20) u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2194,Z5872,Z2194,Z2194⟩,⟨(R Z3077 u64 64),(R Z6798 u40 40),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4624 u103 103),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u76 Z1453 76),(R (R Z5429 u22 22) u23 23),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2393 45),Z6114,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3359,(R Z7514 u40 40),Z3359,Z3359⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5110 u23 23) u78 78) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1735,(R Z5520 u23 23),Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R Z6376 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3680,(R (R (R Z7801 u40 40) u108 108) u123 123),Z3680,Z3680⟩⟩,⟨⟨Z936,(R (R (R Z5217 u22 22) u79 79) u112 112),Z936,Z936⟩,⟨Z1934,(R Z5667 u112 112),Z1934,Z1934⟩,⟨(R u56 Z2841 56),Z6584,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4123 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4345 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,(R (R Z5347 u20 20) u112 112),Z1341,Z1341⟩,⟨Z2243,Z5992,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6876 u123 123),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z247,Z4688,Z247,Z247⟩,⟨(R u93 Z1489 93),(R Z5448 u22 22),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),(R Z6162 u123 123),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,(R Z7596 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5135 u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1786,(R (R Z5554 u23 23) u112 112),Z1786,Z1786⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,⟨Z3759,(R Z7835 u123 123),Z3759,Z3759⟩⟩,⟨⟨Z988,(R Z5238 u79 79),Z988,Z988⟩,⟨Z1967,Z5696,Z1967,Z1967⟩,⟨Z2964,(R Z6618 u40 40),Z2964,Z2964⟩,(R (R Z4160 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4414 u23 23),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1376,(R Z5384 u20 20),Z1376,Z1376⟩,⟨(R u109 Z2314 109),(R Z6024 u123 123),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R (R Z7021 u64 64) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z5067 u78 78) u79 79),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 Z1531 93),(R Z5479 u22 22),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R Z6206 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,(R Z7725 u123 123),Z3564,Z3564⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5173 u78 78) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1826,(R Z5575 u23 23),Z1826,Z1826⟩,⟨Z2731,Z6514,Z2731,Z2731⟩,Z3829⟩,⟨⟨(R Z1041 u88 88),(R Z5279 u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5801,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2988,(R (R Z6648 u108 108) u123 123),Z2988,Z2988⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5407 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2332 45),(R Z6074 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,(R Z7165 u123 123),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5089 u22 22) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R Z1654 u88 88) 96),(R Z5498 u22 22),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2551 113),(R Z6266 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3637,(R (R Z7753 u64 64) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z5196 u20 20) u79 79),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1857,Z5623,Z1857,Z1857⟩,⟨(R Z2784 u120 120),Z6552,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3873⟩,⟨⟨(R Z1145 u88 88),(R Z5302 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,(R Z5837 u103 103),Z2150,Z2150⟩,⟨Z3016,(R Z6684 u123 123),Z3016,Z3016⟩,(R Z4266 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4324 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1304,(R (R Z5330 u20 20) u23 23),Z1304,Z1304⟩,⟨Z2203,Z5958,Z2203,Z2203⟩,⟨Z3096,(R Z6840 u40 40),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z182 76),(R Z4640 u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u96 (R u76 Z1458 76) 96),(R Z5434 u22 22),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u45 Z2397 45),Z6128,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3417,(R Z7531 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z529,(R Z5115 u78 78),Z529,Z529⟩,⟨Z1755,(R Z5525 u23 23),Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6386,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3716,(R Z7805 u40 40),Z3716,Z3716⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5222 u23 23) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1947 u40 40),(R Z5675 u112 112),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6592,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,(R (R Z4130 u22 22) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4360 u22 22),Z35,Z35⟩,⟨Z1348,(R Z5357 u20 20),Z1348,Z1348⟩,⟨Z2248,(R Z6000 u40 40),Z2248,Z2248⟩,⟨(R Z3180 u64 64),(R Z6909 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z283,(R Z4702 u112 112),Z283,Z283⟩,⟨(R u93 Z1493 93),(R Z5453 u22 22),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6170,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z7625 u123 123),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5154 u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1799,(R (R Z5559 u23 23) u103 103),Z1799,Z1799⟩,⟨(R Z2675 u120 120),Z6440,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3763⟩,⟨⟨Z1023,(R Z5244 u79 79),Z1023,Z1023⟩,⟨Z1973,Z5705,Z1973,Z1973⟩,⟨Z2970,(R (R Z6626 u40 40) u64 64),Z2970,Z2970⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1394,(R Z5389 u20 20),Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3258 u123 123),(R Z7087 u40 40),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5072 u78 78) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1566 29),(R (R (R Z5483 u22 22) u103 103) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),Z6216,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,(R Z7740 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5178 u78 78) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,(R (R Z5580 u23 23) u112 112),Z1833,Z1833⟩,⟨(R u56 Z2745 56),Z6524,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3848⟩,⟨⟨(R u93 Z1076 93),(R Z5284 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,Z5806,Z2083,Z2083⟩,⟨Z2992,Z6656,Z2992,Z2992⟩,(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4572 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1441,(R Z5415 u20 20),Z1441,Z1441⟩,⟨(R u45 Z2337 45),Z6082,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,(R Z7264 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z465,(R (R (R Z5094 u22 22) u78 78) u103 103),Z465,Z465⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5506 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6280,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3644,(R Z7770 u40 40),Z3644,Z3644⟩⟩,⟨⟨Z920,(R (R (R Z5203 u20 20) u79 79) u112 112),Z920,Z920⟩,⟨(R Z1866 u108 108),(R Z5631 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2789 56),(R Z6562 u123 123),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3877⟩,⟨⟨Z1193,(R Z5310 u79 79),Z1193,Z1193⟩,⟨Z2157,(R Z5845 u112 112),Z2157,Z2157⟩,⟨Z3052,(R Z6696 u123 123),Z3052,Z3052⟩,(R Z4285 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4334 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,(R (R (R Z5335 u20 20) u23 23) u112 112),Z1322,Z1322⟩,⟨Z2211,Z5966,Z2211,Z2211⟩,⟨(R (R Z3102 u108 108) u123 123),(R Z6849 u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z195 1),Z4651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1475 29),(R (R Z5438 u22 22) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6136,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3451,(R Z7541 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z541 76),(R Z5121 u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1761,(R Z5530 u23 23),Z1761,Z1761⟩,⟨(R u113 Z2617 113),(R Z6400 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3729,(R Z7809 u40 40),Z3729,Z3729⟩⟩,⟨⟨Z969,(R (R Z5228 u23 23) u79 79),Z969,Z969⟩,⟨Z1954,(R Z5684 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2939 113),(R (R Z6602 u40 40) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4134 u23 23) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4367 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,(R Z5362 u20 20),Z1356,Z1356⟩,⟨Z2259,Z6008,Z2259,Z2259⟩,⟨Z3195,(R Z6984 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R Z296 u72 72),Z4728,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1497 93),(R Z5470 u22 22),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,(R Z7704 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u76 Z605 76),(R Z5162 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1813 u103 103),(R (R Z5564 u23 23) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2679 u120 120),Z6494,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3769⟩,⟨⟨Z1030,(R Z5252 u79 79),Z1030,Z1030⟩,⟨Z1989,Z5777,Z1989,Z1989⟩,⟨Z2978,(R Z6632 u108 108),Z2978,Z2978⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1408 u123 123),(R (R Z5396 u20 20) u103 103),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u109 Z2322 109),Z6050,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3263 u123 123),(R (R Z7145 u40 40) u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5079 u20 20) u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5488 u22 22),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2527 49),(R Z6231 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3586,(R Z7744 u40 40),Z3586,Z3586⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5184 u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1844 u40 40),Z5588,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2770,Z6536,Z2770,Z2770⟩,Z3855⟩,⟨⟨Z1127,(R (R Z5289 u79 79) u103 103),Z1127,Z1127⟩,⟨(R u109 Z2116 109),Z5814,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2996,(R Z6666 u123 123),Z2996,Z2996⟩,(R Z4243 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4588,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 (R u76 Z1445 76) 96),(R (R Z5419 u22 22) u23 23),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u109 Z2361 109),Z6092,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,(R Z7352 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z479,(R (R Z5099 u22 22) u78 78),Z479,Z479⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5511 u23 23),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,(R Z6288 u123 123),Z2575,Z2575⟩,⟨Z3656,(R (R Z7775 u40 40) u64 64),Z3656,Z3656⟩⟩,⟨⟨Z924,(R (R (R Z5208 u22 22) u23 23) u79 79),Z924,Z924⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨Z2828,(R Z6568 u64 64),Z2828,Z2828⟩,Z3881⟩,⟨⟨(R Z1197 u88 88),(R (R Z5314 u20 20) u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2183 u108 108),(R Z5854 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3060,(R (R Z6710 u64 64) u123 123),Z3060,Z3060⟩,(R (R Z4296 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4341 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1328,(R Z5340 u20 20),Z1328,Z1328⟩,⟨(R (R Z2238 u108 108) u123 123),Z5980,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6860 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z4671,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1485 93),(R Z5444 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6148,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3456,(R (R Z7545 u40 40) u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z548 76),(R Z5126 u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1770,(R Z5548 u23 23),Z1770,Z1770⟩,⟨(R Z2652 u20 20),Z6416,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3735,(R (R Z7814 u40 40) u64 64),Z3735,Z3735⟩⟩,⟨⟨Z980,(R (R Z5233 u23 23) u79 79),Z980,Z980⟩,⟨Z1963,Z5691,Z1963,Z1963⟩,⟨Z2953,(R Z6610 u40 40),Z2953,Z2953⟩,(R Z4143 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4396 u23 23),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,(R Z5379 u20 20),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6016,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3207,(R Z7013 u40 40),Z3207,Z3207⟩⟩,⟨⟨Z300,(R (R Z5060 u78 78) u79 79),Z300,Z300⟩,⟨(R u29 Z1510 29),(R Z5474 u22 22),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),Z6198,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R Z7708 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1818,(R Z5570 u23 23),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z6504 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3797⟩,⟨⟨(R Z1037 u88 88),(R (R Z5272 u79 79) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1998 u40 40),Z5787,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2984,(R Z6640 u108 108),Z2984,Z2984⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4492,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1412 u123 123),(R Z5402 u20 20),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2326 109),Z6064,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u96 Z3303 96),(R (R Z7150 u40 40) u123 123),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z5085 u20 20) u78 78),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5493 u22 22),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u49 Z2531 49),Z6254,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,(R Z7748 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5191 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z5597,Z1850,Z1850⟩,⟨Z2780,(R Z6544 u108 108),Z2780,Z2780⟩,Z3861⟩,⟨⟨Z1140,(R Z5297 u79 79),Z1140,Z1140⟩,⟨Z2136,(R (R Z5829 u103 103) u112 112),Z2136,Z2136⟩,⟨Z3006,Z6676,Z3006,Z3006⟩,(R (R Z4254 u20 20) u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4604 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1449 76),(R (R Z5424 u22 22) u23 23),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2383 45),(R Z6100 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R (R Z7370 u40 40) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z5103 u23 23) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1729,(R Z5515 u23 23),Z1729,Z1729⟩,⟨(R u49 Z2579 49),Z6364,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,(R (R Z7797 u40 40) u108 108),Z3671,Z3671⟩⟩,⟨⟨Z931,(R (R Z5213 u22 22) u79 79),Z931,Z931⟩,⟨(R u109 Z1905 109),Z5650,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6576 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3885⟩,⟨⟨Z1254,(R (R Z5320 u20 20) u22 22),Z1254,Z1254⟩,⟨Z2187,Z5862,Z2187,Z2187⟩,⟨Z3067,(R Z6730 u64 64),Z3067,Z3067⟩,(R Z4308 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4317 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1292 93),(R (R Z5326 u20 20) u22 22),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z5890,Z2197,Z2197⟩,⟨Z3089,(R Z6831 u40 40),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z175 76),(R Z4627 u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u76 Z1455 76),(R (R Z5430 u22 22) u23 23),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2394 45),Z6118,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3395,(R Z7521 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z512,(R (R Z5112 u23 23) u78 78),Z512,Z512⟩,⟨Z1736,(R Z5522 u23 23),Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6378,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3684,(R (R (R Z7802 u40 40) u64 64) u108 108),Z3684,Z3684⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R Z5219 u22 22) u79 79),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1943,Z5669,Z1943,Z1943⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6586,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,(R (R Z4124 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4350 u22 22) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1342,(R Z5353 u20 20),Z1342,Z1342⟩,⟨Z2244,Z5994,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6893 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u8 Z249 8),Z4691,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1490 93),(R (R Z5449 u22 22) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R Z6164 u123 123),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,(R Z7604 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u76 Z593 76),(R Z5136 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1788,(R Z5556 u23 23),Z1788,Z1788⟩,⟨Z2669,Z6430,Z2669,Z2669⟩,⟨Z3760,(R Z7844 u123 123),Z3760,Z3760⟩⟩,⟨⟨Z1017,(R Z5240 u79 79),Z1017,Z1017⟩,⟨Z1969,(R Z5699 u112 112),Z1969,Z1969⟩,⟨Z2965,(R Z6620 u40 40),Z2965,Z2965⟩,(R Z4163 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4416 u23 23),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1380,(R (R Z5385 u20 20) u112 112),Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R Z6026 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z7029 u123 123),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z318,(R (R (R Z5068 u78 78) u79 79) u112 112),Z318,Z318⟩,⟨(R u93 Z1533 93),(R Z5480 u22 22),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R Z6208 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,(R Z7733 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R Z694 u16 16),(R Z5175 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1827,(R Z5576 u23 23),Z1827,Z1827⟩,⟨Z2734,Z6516,Z2734,Z2734⟩,Z3830⟩,⟨⟨Z1042,(R (R Z5280 u79 79) u112 112),Z1042,Z1042⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R Z5802 u112 112),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z2989,(R (R Z6651 u64 64) u108 108),Z2989,Z2989⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R Z5409 u20 20) u112 112),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2333 45),(R Z6076 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3323,(R Z7207 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5090 u22 22) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,(R (R Z5500 u22 22) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2552 113),(R Z6268 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,(R Z7758 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5199 u20 20) u79 79),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1860,Z5624,Z1860,Z1860⟩,⟨Z2785,Z6554,Z2785,Z2785⟩,Z3874⟩,⟨⟨Z1146,(R (R Z5304 u79 79) u112 112),Z1146,Z1146⟩,⟨Z2151,Z5840,Z2151,Z2151⟩,⟨Z3018,(R Z6688 u64 64),Z3018,Z3018⟩,(R Z4274 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4331 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R (R (R Z5332 u20 20) u23 23) u103 103),Z1307,Z1307⟩,⟨Z2205,Z5960,Z2205,Z2205⟩,⟨(R (R Z3099 u108 108) u123 123),(R Z6841 u108 108),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4643 u103 103),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u76 Z1459 76),(R (R Z5435 u22 22) u103 103),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2398 45),Z6130,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3422,(R Z7538 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z530,(R Z5118 u78 78),Z530,Z530⟩,⟨Z1756,(R Z5526 u23 23),Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6388,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3719,(R (R Z7806 u40 40) u123 123),Z3719,Z3719⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z5223 u23 23) u79 79),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1948 u40 40),Z5678,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2895 49),(R Z6596 u123 123),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4131 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4362 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,(R (R Z5358 u20 20) u112 112),Z1353,Z1353⟩,⟨Z2250,(R Z6002 u108 108),Z2250,Z2250⟩,⟨(R Z3181 u64 64),(R Z6924 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z292,(R Z4704 u112 112),Z292,Z292⟩,⟨(R u93 Z1494 93),(R Z5464 u22 22),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6172,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R Z7689 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z599 76),(R Z5155 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1800,(R (R Z5560 u23 23) u103 103),Z1800,Z1800⟩,⟨(R Z2676 u120 120),(R Z6442 u123 123),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3764⟩,⟨⟨Z1024,(R Z5245 u79 79),Z1024,Z1024⟩,⟨Z1974,Z5707,Z1974,Z1974⟩,⟨Z2973,(R (R Z6627 u40 40) u64 64),Z2973,Z2973⟩,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4440 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1400,(R (R Z5391 u20 20) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3259 u123 123),(R Z7099 u40 40),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z5073 u20 20) u22 22) u78 78),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1569 29),(R (R Z5485 u22 22) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6220,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3581,(R (R Z7741 u40 40) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R Z748 u16 16),(R Z5180 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1834,(R Z5584 u23 23),Z1834,Z1834⟩,⟨(R u56 Z2748 56),(R Z6528 u123 123),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3850⟩,⟨⟨(R u93 Z1077 93),(R (R Z5285 u79 79) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),(R Z5808 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2993,Z6658,Z2993,Z2993⟩,(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4580,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u76 Z1442 76),(R Z5416 u20 20),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2338 45),Z6086,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,(R Z7269 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z466,(R (R Z5095 u22 22) u78 78),Z466,Z466⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5507 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6282,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3647,(R Z7771 u40 40),Z3647,Z3647⟩⟩,⟨⟨Z921,(R (R Z5205 u20 20) u79 79),Z921,Z921⟩,⟨(R Z1868 u108 108),Z5637,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2792 56),(R Z6564 u123 123),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3878⟩,⟨⟨Z1194,(R Z5311 u79 79),Z1194,Z1194⟩,⟨Z2158,Z5850,Z2158,Z2158⟩,⟨Z3054,(R Z6700 u64 64),Z3054,Z3054⟩,(R Z4288 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4336 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1323,(R (R Z5337 u20 20) u23 23),Z1323,Z1323⟩,⟨Z2212,Z5974,Z2212,Z2212⟩,⟨(R (R Z3103 u108 108) u123 123),Z6850,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z201 1),Z4652,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1476 29),(R Z5440 u22 22),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6138 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3452,(R Z7542 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5122 u78 78) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1762,(R Z5531 u23 23),Z1762,Z1762⟩,⟨(R Z2626 u123 123),Z6408,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3730,(R (R Z7810 u40 40) u123 123),Z3730,Z3730⟩⟩,⟨⟨Z970,(R (R Z5229 u23 23) u79 79),Z970,Z970⟩,⟨Z1956,(R Z5685 u103 103),Z1956,Z1956⟩,⟨(R Z2942 u123 123),(R (R Z6604 u40 40) u108 108),(R Z2942 u123 123),(R Z2942 u123 123)⟩,(R (R Z4135 u23 23) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4368 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1357,(R Z5375 u20 20),Z1357,Z1357⟩,⟨(R Z2266 u12 12),Z6010,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3201,Z6988,Z3201,Z3201⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z5057 u20 20) u78 78) u79 79),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1499 93),(R Z5471 u22 22),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z6192,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R (R Z7705 u40 40) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5163 u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1814 u103 103),(R (R Z5565 u23 23) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2680 u120 120),Z6496,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3773⟩,⟨⟨Z1031,(R (R Z5253 u79 79) u112 112),Z1031,Z1031⟩,⟨Z1990,Z5778,Z1990,Z1990⟩,⟨Z2979,(R Z6634 u108 108),Z2979,Z2979⟩,(R Z4183 u78 78)⟩⟩,⟨⟨⟨Z88,Z4467,Z88,Z88⟩,⟨(R Z1409 u123 123),(R Z5397 u20 20),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u109 Z2323 109),Z6052,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3291,(R Z7146 u40 40),Z3291,Z3291⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R (R Z5080 u20 20) u78 78) u103 103),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1590 93),(R (R Z5489 u22 22) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z6232 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3589,(R Z7745 u40 40),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5185 u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1845,Z5592,Z1845,Z1845⟩,⟨Z2777,(R Z6538 u40 40),Z2777,Z2777⟩,Z3856⟩,⟨⟨Z1128,(R (R Z5291 u79 79) u103 103),Z1128,Z1128⟩,⟨(R u109 Z2121 109),Z5815,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,(R Z6668 u123 123),Z2997,Z2997⟩,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4592 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1446 96),(R (R Z5421 u22 22) u23 23),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 Z2363 109),(R Z6094 u123 123),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,(R Z7355 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z5100 u22 22) u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5512 u23 23),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6292 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3665,(R Z7776 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z925,(R (R Z5209 u22 22) u79 79),Z925,Z925⟩,⟨(R u45 Z1873 45),Z5642,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2831,(R Z6570 u40 40),Z2831,Z2831⟩,Z3882⟩,⟨⟨(R Z1198 u88 88),(R (R Z5315 u20 20) u22 22),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2184 u108 108),(R Z5855 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3061,(R (R Z6712 u64 64) u123 123),Z3061,Z3061⟩,(R Z4302 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4342 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1329,(R Z5342 u20 20),Z1329,Z1329⟩,⟨(R (R Z2239 u108 108) u123 123),Z5986,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6862 u40 40) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4676 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1486 93),(R Z5445 u22 22),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z6150,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,(R Z7559 u123 123),Z3458,Z3458⟩⟩,⟨⟨Z554,(R Z5131 u78 78),Z554,Z554⟩,⟨Z1782,(R Z5550 u23 23),Z1782,Z1782⟩,⟨Z2662,(R Z6418 u40 40),Z2662,Z2662⟩,⟨Z3738,(R (R (R Z7817 u40 40) u64 64) u123 123),Z3738,Z3738⟩⟩,⟨⟨Z983,(R (R Z5234 u23 23) u79 79),Z983,Z983⟩,⟨Z1964,Z5692,Z1964,Z1964⟩,⟨Z2958,(R Z6612 u40 40),Z2958,Z2958⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4397 u23 23),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1368,(R Z5380 u20 20),Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z6018,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3208,(R (R Z7014 u40 40) u123 123),Z3208,Z3208⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z5061 u78 78) u79 79),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5475 u22 22),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2515 113),Z6200,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z7709 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5169 u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1820,(R Z5571 u23 23),Z1820,Z1820⟩,⟨(R u113 Z2714 113),(R Z6506 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩,⟨⟨(R Z1038 u88 88),(R Z5274 u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1999 u40 40),Z5788,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2985,(R Z6643 u108 108),Z2985,Z2985⟩,(R (R Z4192 u20 20) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4504,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,(R (R Z5403 u20 20) u112 112),Z1413,Z1413⟩,⟨(R u109 Z2328 109),Z6066,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3311 u112 112) u120 120),(R (R Z7151 u40 40) u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5086 u20 20) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5494 u22 22) u112 112),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u49 Z2532 49),Z6256,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,(R Z7750 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,Z5611,Z1851,Z1851⟩,⟨(R Z2781 u120 120),Z6546,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3863⟩,⟨⟨(R Z1142 u88 88),(R (R Z5298 u79 79) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2145,(R (R Z5830 u103 103) u112 112),Z2145,Z2145⟩,⟨Z3009,Z6678,Z3009,Z3009⟩,(R (R Z4256 u20 20) u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4612,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1450 96),(R (R Z5425 u22 22) u23 23),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2384 45),Z6102,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3352,(R (R Z7376 u40 40) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5107 u23 23) u78 78) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1730,(R (R Z5516 u23 23) u112 112),Z1730,Z1730⟩,⟨(R u49 Z2586 49),Z6366,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3672,(R (R Z7798 u40 40) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z932,(R (R (R Z5214 u22 22) u79 79) u103 103),Z932,Z932⟩,⟨(R u109 Z1906 109),Z5651,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6578,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3886⟩,⟨⟨(R u29 Z1255 29),(R (R Z5321 u20 20) u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u108 108),(R Z5866 u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3068,(R Z6740 u40 40),Z3068,Z3068⟩,(R Z4310 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4318 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1293 93),(R (R Z5327 u20 20) u23 23),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨Z3091,(R Z6838 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4632 u103 103) u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u96 (R u76 Z1456 76) 96),(R Z5431 u22 22),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u45 Z2395 45),Z6120,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3399,(R Z7523 u40 40),Z3399,Z3399⟩⟩,⟨⟨Z524,(R (R Z5113 u23 23) u78 78),Z524,Z524⟩,⟨Z1749,(R Z5523 u23 23),Z1749,Z1749⟩,⟨(R u49 Z2591 49),Z6380,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3708,(R Z7803 u40 40),Z3708,Z3708⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R Z5220 u22 22) u79 79),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R Z1945 u40 40),Z5670,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6588,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,(R (R Z4126 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4352 u22 22) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1343,(R (R Z5355 u20 20) u103 103),Z1343,Z1343⟩,⟨Z2245,Z5996,Z2245,Z2245⟩,⟨Z3158,(R Z6894 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u8 Z258 8),Z4692,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1491 93),(R Z5451 u22 22),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),(R Z6166 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3465,(R (R Z7605 u40 40) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u76 Z594 76),(R Z5137 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1789,(R Z5557 u23 23),Z1789,Z1789⟩,⟨Z2670,Z6432,Z2670,Z2670⟩,⟨Z3761,(R Z7846 u123 123),Z3761,Z3761⟩⟩,⟨⟨Z1018,(R Z5241 u79 79),Z1018,Z1018⟩,⟨Z1971,(R Z5700 u112 112),Z1971,Z1971⟩,⟨Z2967,(R (R Z6622 u40 40) u123 123),Z2967,Z2967⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4419 u23 23),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1382,(R Z5387 u20 20),Z1382,Z1382⟩,⟨(R u109 Z2316 109),(R Z6028 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z7045 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5070 u78 78) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1535 93),(R (R Z5481 u22 22) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z6212,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3569,(R Z7734 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z695 u16 16),(R Z5176 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1828,(R (R Z5578 u23 23) u112 112),Z1828,Z1828⟩,⟨(R u56 Z2736 56),Z6520,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3843⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5282 u79 79),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z5804,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z2990,(R (R Z6652 u64 64) u108 108),Z2990,Z2990⟩,(R (R Z4223 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R Z5410 u20 20) u112 112),(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u45 Z2335 45),Z6078,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3324,(R Z7249 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z455,(R (R Z5092 u22 22) u78 78),Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5501 u22 22) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z6272,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,(R Z7761 u123 123),Z3641,Z3641⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5201 u20 20) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1863,(R (R Z5627 u103 103) u112 112),Z1863,Z1863⟩,⟨(R Z2786 u120 120),Z6556,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3875⟩,⟨⟨(R Z1147 u88 88),(R (R Z5305 u79 79) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2152,Z5841,Z2152,Z2152⟩,⟨Z3021,Z6692,Z3021,Z3021⟩,(R Z4276 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4332 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1317,(R (R Z5333 u20 20) u23 23),Z1317,Z1317⟩,⟨Z2209,Z5962,Z2209,Z2209⟩,⟨(R Z3100 u123 123),Z6842,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4644 u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1468 29),(R Z5436 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),Z6132,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,(R (R Z7539 u40 40) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z531,(R (R Z5119 u78 78) u103 103),Z531,Z531⟩,⟨Z1759,(R (R Z5527 u23 23) u112 112),Z1759,Z1759⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3724,(R (R Z7807 u40 40) u64 64),Z3724,Z3724⟩⟩,⟨⟨Z967,(R (R Z5226 u23 23) u79 79),Z967,Z967⟩,⟨(R Z1950 u40 40),Z5679,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2927 113),(R Z6599 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4132 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4364 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1354,(R Z5360 u20 20),Z1354,Z1354⟩,⟨Z2253,(R Z6004 u108 108),Z2253,Z2253⟩,⟨(R Z3182 u64 64),(R Z6951 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4708 u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1495 93),(R (R Z5465 u22 22) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6178,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,(R Z7696 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5158 u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1811,(R (R (R Z5561 u23 23) u103 103) u112 112),Z1811,Z1811⟩,⟨(R Z2677 u120 120),(R Z6444 u123 123),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3765⟩,⟨⟨Z1025,(R Z5246 u79 79),Z1025,Z1025⟩,⟨Z1975,Z5768,Z1975,Z1975⟩,⟨Z2975,(R (R Z6628 u40 40) u64 64),Z2975,Z2975⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4444,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1403,(R (R (R Z5392 u20 20) u103 103) u112 112),Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z6038,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u123 123),(R Z7120 u40 40),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z5075 u20 20) u78 78),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5486 u22 22) u103 103),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2525 49),Z6224,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3582,(R Z7742 u40 40),Z3582,Z3582⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1838,(R Z5585 u23 23),Z1838,Z1838⟩,⟨Z2768,(R Z6532 u64 64),Z2768,Z2768⟩,Z3852⟩,⟨⟨(R u93 Z1082 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),(R Z5809 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2994,Z6660,Z2994,Z2994⟩,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4584,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1443,(R Z5417 u20 20),Z1443,Z1443⟩,⟨(R u45 Z2339 45),Z6088,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3328,(R Z7285 u123 123),Z3328,Z3328⟩⟩,⟨⟨Z476,(R (R Z5096 u22 22) u78 78),Z476,Z476⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5508 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6284,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R Z7773 u40 40),Z3649,Z3649⟩⟩,⟨⟨Z922,(R (R Z5206 u20 20) u79 79),Z922,Z922⟩,⟨(R Z1869 u108 108),(R Z5638 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2793 56),(R Z6566 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3879⟩,⟨⟨(R Z1195 u88 88),(R Z5312 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,Z5851,Z2159,Z2159⟩,⟨Z3055,(R Z6702 u123 123),Z3055,Z3055⟩,(R Z4292 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4338 u22 22) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1326,(R (R Z5338 u20 20) u23 23),Z1326,Z1326⟩,⟨(R (R Z2236 u108 108) u123 123),Z5976,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R Z3104 u108 108),(R (R Z6856 u40 40) u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4656 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1483 29),(R Z5441 u22 22),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6142 u108 108),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3454,(R Z7543 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z546 76),(R Z5124 u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1763,(R (R Z5543 u23 23) u103 103),Z1763,Z1763⟩,⟨Z2628,Z6412,Z2628,Z2628⟩,⟨Z3732,(R (R Z7811 u40 40) u64 64),Z3732,Z3732⟩⟩,⟨⟨Z971,(R (R (R Z5230 u23 23) u79 79) u112 112),Z971,Z971⟩,⟨Z1957,(R Z5688 u112 112),Z1957,Z1957⟩,⟨Z2946,(R Z6606 u40 40),Z2946,Z2946⟩,(R (R Z4136 u23 23) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4384 u23 23),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,(R Z5376 u20 20),Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z6012,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3205,(R Z6991 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5058 u22 22) u78 78) u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1506 29),(R Z5472 u22 22),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6194,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R Z7706 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5164 u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1815,(R (R Z5567 u23 23) u112 112),Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6500,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩,⟨⟨Z1035,(R Z5255 u79 79),Z1035,Z1035⟩,⟨Z1993,(R Z5781 u112 112),Z1993,Z1993⟩,⟨Z2982,(R Z6636 u108 108),Z2982,Z2982⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4474,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1410 u123 123),(R Z5400 u20 20),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u109 Z2324 109),Z6058,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u96 Z3294 96),(R Z7147 u40 40),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z5082 u20 20) u78 78),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1592 93),(R Z5491 u22 22),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z6244,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,(R (R Z7746 u40 40) u123 123),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5186 u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R Z5593 u112 112),Z1847,Z1847⟩,⟨Z2778,(R Z6540 u40 40),Z2778,Z2778⟩,Z3857⟩,⟨⟨Z1138,(R Z5295 u79 79),Z1138,Z1138⟩,⟨(R u109 Z2122 109),Z5816,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2998,(R Z6672 u64 64),Z2998,Z2998⟩,(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1447 76),(R (R Z5422 u22 22) u23 23),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6096 u123 123),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3337,(R Z7361 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5101 u22 22) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,(R (R Z5513 u23 23) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6360,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3668,(R Z7786 u64 64),Z3668,Z3668⟩⟩,⟨⟨Z926,(R (R Z5210 u22 22) u79 79),Z926,Z926⟩,⟨(R u45 Z1879 45),(R Z5645 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6572 u40 40),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3883⟩,⟨⟨(R Z1199 u88 88),(R (R Z5317 u20 20) u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2185 u108 108),(R Z5856 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3062,(R Z6723 u40 40),Z3062,Z3062⟩,(R Z4304 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4343 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1330,(R Z5345 u20 20),Z1330,Z1330⟩,⟨(R (R Z2240 u108 108) u123 123),Z5988,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6863 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z4683,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1487 93),(R (R Z5446 u22 22) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),Z6154,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,(R Z7589 u40 40),Z3460,Z3460⟩⟩,⟨⟨Z558,(R Z5132 u78 78),Z558,Z558⟩,⟨Z1783,(R (R Z5551 u23 23) u103 103),Z1783,Z1783⟩,⟨Z2663,(R Z6420 u40 40),Z2663,Z2663⟩,⟨Z3756,(R (R Z7825 u108 108) u123 123),Z3756,Z3756⟩⟩,⟨⟨Z985,(R Z5235 u79 79),Z985,Z985⟩,⟨Z1965,(R Z5693 u112 112),Z1965,Z1965⟩,⟨Z2959,(R Z6614 u40 40),Z2959,Z2959⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4404 u23 23) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,(R Z5381 u20 20),Z1369,Z1369⟩,⟨(R u45 Z2312 45),Z6020,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R (R Z7015 u40 40) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z5064 u78 78) u79 79),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5476 u22 22) u112 112),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2516 113),(R Z6202 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3524,(R (R Z7710 u40 40) u123 123),Z3524,Z3524⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5170 u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,(R (R Z5572 u23 23) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z6508 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩,⟨⟨Z1039,(R Z5275 u79 79),Z1039,Z1039⟩,⟨(R Z2002 u40 40),(R Z5793 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2986,(R Z6644 u108 108),Z2986,Z2986⟩,(R (R Z4193 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4508,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1417,(R Z5405 u20 20),Z1417,Z1417⟩,⟨(R u45 Z2330 45),Z6068,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R (R Z7156 u108 108) u123 123),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5087 u20 20) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z5496 u22 22),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u113 Z2549 113),Z6260,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,(R Z7751 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z883,(R (R (R Z5193 u20 20) u22 22) u79 79),Z883,Z883⟩,⟨Z1854,Z5614,Z1854,Z1854⟩,⟨(R Z2782 u120 120),Z6548,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3866⟩,⟨⟨(R Z1143 u88 88),(R Z5300 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2146,(R (R Z5831 u103 103) u112 112),Z2146,Z2146⟩,⟨Z3011,Z6680,Z3011,Z3011⟩,(R (R Z4258 u20 20) u23 23)⟩⟩,⟨⟨⟨Z139,Z4619,Z139,Z139⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R (R Z5426 u22 22) u23 23) u112 112),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u45 Z2385 45),Z6106,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3355,(R Z7390 u123 123),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5108 u23 23) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1733,(R Z5518 u23 23),Z1733,Z1733⟩,⟨(R u49 Z2587 49),Z6368,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3675,(R (R Z7799 u40 40) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z933,(R (R Z5215 u22 22) u79 79),Z933,Z933⟩,⟨(R Z1920 u103 103),Z5652,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6580,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z3942 u103 103)⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z5322 u20 20) u22 22) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z5867 u112 112),Z2189,Z2189⟩,⟨Z3072,(R Z6741 u108 108),Z3072,Z3072⟩,(R (R Z4313 u22 22) u23 23)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28967 ok28967)
