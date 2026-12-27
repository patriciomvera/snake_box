import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s25125 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211649) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 112155421147152) (lf 1400875) (lf 1400875)) (node (lf 1646791) (lf 138555109113976) (lf 1646791) (lf 1646791)) (node (lf 139104127639725) (lf 7305649321597894688782) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004101) (lf 810742501865848876) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333661712) (lf 8264925058224903012382) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16309182611) (lf 1130493676355878932) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028021) (lf 9002803831672416895012) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 1080971125838446656) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 136350985551916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1130511270958104632) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 10551960965571011592206) (lf 16107044931) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 9150485886046581620800) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 7305649318299359805448) (lf 7315693637) (lf 7315693637)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 116553870237712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 16107044880) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 891797947497889800) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 9076680867865308987406) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 80999653353768227677749252) (lf 918841538044854318) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308936883) (lf 9150539910550412492830) (lf 16308936883) (lf 16308936883)) (node (lf 14295802005) (lf 792716006044074006) (lf 14295802005) (lf 14295802005)) (node (lf 135805189939383) (lf 8707691961886615994416) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954862087519248516) (lf 13423370312) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184567) (lf 9150593962542034059310) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369885) (lf 1130538759554515012) (lf 8389369885) (lf 8389369885)) (lf 3211535)) (node (node (lf 15033958558) (lf 1008892084880637968) (lf 15033958558) (lf 15033958558)) (node (lf 4362543153) (lf 131954281152576) (lf 4362543153) (lf 4362543153)) (node (lf 7986864231) (lf 9002893888271801679880) (lf 7986864231) (lf 7986864231)) (lf 3342661))) (node (node (node (lf 11074117765) (lf 864780749122306076) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 7379508363183486566428) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302181903) (lf 747682759690207244) (lf 5302181903) (lf 5302181903)) (node (lf 7584210993) (lf 7305793440084505690132) (lf 7584210993) (lf 7584210993))) (node (node (lf 43432789811215) (lf 1008905283517022260) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973740181) (lf 95669054717996) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038103) (lf 1130504672546062372) (lf 14967038103) (lf 14967038103)) (node (lf 16712114361) (lf 8781541999571487998020) (lf 16712114361) (lf 16712114361))) (node (node (lf 963870386419851410) (lf 136350381572174) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548443) (lf 7822320306140008218676) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 1130538762775740532) (lf 6375989279) (lf 6375989279)) (lf 3359007)) (node (node (lf 125906229502117) (lf 1135001672419213328) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1080976068271784012) (lf 1613893) (lf 1613893)) (node (lf 1974503) (lf 6493929530858903093260) (lf 1974503) (lf 1974503)) (lf 3408215))) (node (node (node (lf 4765048839) (lf 783715955963707422) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 1080949679992717340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7584096333) (lf 698140415144149006) (lf 7584096333) (lf 7584096333)) (node (lf 16577880275) (lf 8707691947592964833302) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 1116999922186387510) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 7822338316140471222316) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159665344712) (lf 1062940781927301158) (lf 123159665344712) (lf 123159665344712)) (lf 8389599329)) (node (node (lf 1302683) (lf 1135024764781297750) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 1008906378532208694) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 9076437670186895654920) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 1368229) (lf 1116991671687872528) (lf 1368229) (lf 1368229)) (node (lf 47833655336967) (lf 16912449614) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906726059) (lf 8707745985290935238668) (lf 15906726059) (lf 15906726059)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 94568939094032) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 13690830864) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 698139315229851656) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091597) (lf 6494001589552452780046) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 94568939372588) (lf 9597722763) (lf 9597722763)) (node (lf 12953460911) (lf 9297969747952281223198) (lf 12953460911) (lf 12953460911)) (node (lf 51132995510293) (lf 828747553519894548) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 8707691955289546227748) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3557007381) (lf 1135014321366990912) (lf 3557007381) (lf 3557007381)) (node (lf 66524279136309) (lf 819750794927980590) (lf 66524279136309) (lf 66524279136309)) (node (lf 1663131) (lf 1071957876786708536) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 12819095703) (lf 16643981379) (lf 12819095703) (lf 12819095703)) (node (lf 4362592303) (lf 1116998268757852224) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 7305658325498614562824) (lf 6778560549) (lf 6778560549)) (lf 3473723))) (node (node (node (lf 2483101701) (lf 131954482479120) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 6346391615862070296604) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 1071941932593037320) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 9002686729286012026900) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093899) (lf 1080971124630487086) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 9150593953745941037086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 882790749182656534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 8781532981377116962864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2080563207) (lf 1008918477656555596) (lf 2080563207) (lf 2080563207)) (node (lf 16711622837) (lf 136351119769646) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 1351843) (lf 86866653331472) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 8265060189303468556360) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 9002902895471056437256) (lf 7986798631) (lf 7986798631)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 954848888547205148) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 100066027552796) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510207053) (lf 828747552983023628) (lf 6510207053) (lf 6510207053)) (node (lf 925745) (lf 9076689878363098628116) (lf 925745) (lf 925745))) (node (node (lf 43433863667727) (lf 1135006073083625524) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 8855247897879028072492) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1062939682415673380) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 9003074065242245660740) (lf 2072827) (lf 2072827))) (node (node (lf 1543675913) (lf 639043) (lf 1543675913) (lf 1543675913)) (node (lf 1564827) (lf 116560312827956) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 10847144907794593103878) (lf 900815587817930768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 123158993305676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974501) (lf 6125057699778824273932) (lf 1974501) (lf 1974501)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 878307491057238046) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688749) (lf 116558702215196) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583899665) (lf 792711607997562894) (lf 7583899665) (lf 7583899665)) (node (lf 64329148440629) (lf 9076861016248450646038) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1140973577) (lf 13087719478) (lf 1140973577) (lf 1140973577)) (node (lf 34638307581975) (lf 954857684640317484) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475966664) (lf 828759098861748272) (lf 136354475966664) (lf 136354475966664)) (lf 8389402689)) (node (node (lf 10478020865789331144716) (lf 14362894422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 116560447045686) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 7231790284410349322248) (lf 1925351) (lf 1925351)) (lf 3506477)) (node (node (lf 1515687) (lf 918834384642424848) (lf 1515687) (lf 1515687)) (node (lf 98531217821735768159698950) (lf 138552693194836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 9076861010750892507148) (lf 1941613) (lf 1941613)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 105564055535632) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 638992) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214667) (lf 747682759421771784) (lf 5302214667) (lf 5302214667)) (node (lf 139104127393965) (lf 8707655914397899292686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 1080958479508570156) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 9150485867354883948574) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262509879316) (lf 1062934734143586324) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9150688575524852891828) (lf 9076861023945032040484) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99516339626131) (lf 918844288233209928) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 105564793733166) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 1107986673805738040) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 8191210140077751713934) (lf 16913031292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 116561118134336) (lf 4228243487) (lf 4228243487)) (node (lf 1876133) (lf 8707655911099364409352) (lf 1876133) (lf 1876133)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 1335312) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 9297870667660967264284) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 1130538755527983112) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317913796782) (lf 7305649324896429572116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907278172292) (lf 11677491246) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638464533) (lf 131951999451166) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 1071941933532561430) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440393785) (lf 9076861030542101807152) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 30238650327059) (lf 1117004870861127756) (lf 30238650327059) (lf 30238650327059)) (node (lf 516147) (lf 9150404814656219037748) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 1071986464089030764) (lf 14832738461) (lf 14832738461)) (lf 3424537)) (node (node (lf 1351717) (lf 819749693805658128) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 9298113886230101524552) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 9076870015751124008968) (lf 1892551) (lf 1892551)) (lf 3211601))) (node (node (node (lf 1543577607) (lf 1116982328255512604) (lf 1543577607) (lf 1543577607)) (node (lf 97318524510351) (lf 105563585773596) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583948873) (lf 891797947766325260) (lf 7583948873) (lf 7583948873)) (node (lf 16175177905) (lf 6493992586751244533782) (lf 16175177905) (lf 16175177905))) (node (node (lf 96217938911371) (lf 878307492667850806) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 9150404810258172526636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868629) (lf 792724804284579878) (lf 16711868629) (lf 16711868629)) (node (lf 8389566573) (lf 9076897071433748742214) (lf 8389566573) (lf 8389566573))) (node (node (lf 1261038683465875464) (lf 1080980471888609364) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056371) (lf 136351522422836) (lf 2056371) (lf 2056371)) (node (lf 876645) (lf 8707493781512778776584) (lf 876645) (lf 876645)) (lf 3227941)) (node (node (lf 11745419399) (lf 1116988373152940048) (lf 11745419399) (lf 11745419399)) (node (lf 117111747289221) (lf 1008922871206674510) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040049) (lf 9002749775282748817420) (lf 2040049) (lf 2040049)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 1116999920575774750) (lf 11208417415) (lf 11208417415)) (node (lf 35737416605713) (lf 131951865233436) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473472877428752) (lf 882790748645785614) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 68727329169461) (lf 6789149506826970382372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3288473613) (lf 954868685058244672) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 11543363628) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007711) (lf 1130512369932877872) (lf 1007711) (lf 1007711)) (lf 7584096321)) (node (node (lf 85837127663780156267462668) (lf 1135030259721961539) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 9298167919530025418806) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 6124994647185017716744) (lf 1990891) (lf 1990891)) (lf 3178801)) (node (node (lf 1450149) (lf 105558351282192) (lf 1450149) (lf 1450149)) (node (lf 8486466154191170060422) (lf 9298240000213807661152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 6051207674188580175886) (lf 68726792233005) (lf 68726792233005)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 112161125400592) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 14362001424) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 828747552714588168) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 8781478919489890746382) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 24740957921293) (lf 1135001675037114412) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 9298077834343338311710) (lf 1466419) (lf 1466419)) (node (lf 16443416787) (lf 738675561106538518) (lf 16443416787) (lf 16443416787)) (node (lf 66528440148023) (lf 9076689888258703278118) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954848892909928580) (lf 963880282359513160) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 8855355985369596788782) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 1062957274601717828) (lf 8389369941) (lf 8389369941)) (lf 3195149)) (node (node (lf 15101075613) (lf 900805692213133328) (lf 15101075613) (lf 15101075613)) (node (lf 12819292335) (lf 9298167925027583557696) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 8781478916191355863048) (lf 16443547845) (lf 16443547845)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 878296495806578716) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 94568469331996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1130484879725854732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 7231952420594004721684) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980775231620) (lf 900818892459933748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 6715398563727063498796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134471) (lf 747687708499165220) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 8781541992974418231352) (lf 16712130805) (lf 16712130805))) (node (node (lf 118208171532423) (lf 13691805772) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 8265006135112823734324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338127) (lf 1108015261108060268) (lf 6510338127) (lf 6510338127)) (lf 3440925)) (node (node (lf 88255274414894044026257412) (lf 94563234840592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 6051198665889813790732) (lf 16577781959) (lf 16577781959)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 109961632350236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583948817) (lf 1098963530625744908) (lf 7583948817) (lf 7583948817)) (node (lf 111830139851395719213236274) (lf 7305658333195195957270) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 95667109314694) (lf 1008906383028650038) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 9298023798844391161900) (lf 1499191) (lf 1499191)) (node (lf 15101239497) (lf 882796796832153638) (lf 15101239497) (lf 15101239497)) (lf 1139548161054572732)) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 105565330604086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843843) (lf 6789041405042750504968) (lf 843843) (lf 843843)) (lf 3211559)) (node (node (lf 8486322024707295297670) (lf 864790088797028368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 1117015860944044110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 9002803818478277361676) (lf 1925227) (lf 1925227)) (lf 3309933))) (node (node (node (lf 4899020807) (lf 10603749406) (lf 4899020807) (lf 4899020807)) (node (lf 11215908654132681342992) (lf 8855211861385427648542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576213) (lf 7231916400593078714404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 963877535526600768) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 9150593961442522431532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1098975076504469552) (lf 2056413) (lf 2056413)) (lf 3187075)) (node (node (lf 121506572181645) (lf 1117024659922944112) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 136351656640566) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 8707538817509052563464) (lf 1990819) (lf 1990819)) (lf 3391797)) (node (node (lf 1515697) (lf 12885426192) (lf 1515697) (lf 1515697)) (node (lf 4899528713) (lf 138553498501216) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091627) (lf 6125057700878335901710) (lf 139104396091627) (lf 139104396091627)) (lf 3473789))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212852920336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1008918473160097808) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 129752774959212) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091621) (lf 8781388847497343172622) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109960357789828) (lf 900814494413422636) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702701) (lf 95668115193886) (lf 11879702701) (lf 11879702701)) (node (lf 8929188018558074372242) (lf 747682760227078164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641074869) (lf 9076590807967389319204) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7748434236364146507923) (lf 1116998271643877440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 138550008840236) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 891813891691561016) (lf 2056403) (lf 2056403)) (lf 3449251)) (node (node (lf 10551960982613777399830) (lf 16107724912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 9298059838636526469184) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 8707601867903835865096) (lf 7315693605) (lf 7315693605)) (lf 3359035))) (node (node (node (lf 1089541) (lf 123156241842192) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 1135043453861691408) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 1130512367248523272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110620845065368920025317422) (lf 9076689875064563744782) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000833945388945089052676) (lf 95668451000366) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 9298113863140357341214) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 1130500273559961622) (lf 16443416725) (lf 16443416725)) (node (lf 1117028513516142806) (lf 9002839867066505691184) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1237015) (lf 112163272900684) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9298167915131978907694) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 1062958374113345606) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 15033958556) (lf 10469212176) (lf 15033958556) (lf 15033958556)) (node (lf 11806208975238779568176) (lf 9298276011418640646208) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 9076680864566774104072) (lf 7449927751) (lf 7449927751)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 900809546141335580) (lf 13221601413) (lf 13221601413)) (node (lf 34637904994343) (lf 7527082315773431414812) (lf 34637904994343) (lf 34637904994343)) (node (lf 7449731087) (lf 792718755963994124) (lf 7449731087) (lf 7449731087)) (node (lf 925805) (lf 8707745989688981749780) (lf 925805) (lf 925805))) (node (node (lf 43433863553039) (lf 1080971125033140276) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025331) (lf 7084360466799689891884) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650887) (lf 882795697320525860) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 9002902928456405270596) (lf 16712114361) (lf 16712114361))) (node (node (lf 963870385950048390) (lf 136352529055822) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 109963242962996) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 5239505895649074839560) (lf 15101321431) (lf 15101321431)) (lf 3408159)) (node (node (lf 8412526040113556504708) (lf 11543085072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 13690847308) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040039) (lf 6789077436038792790028) (lf 2040039) (lf 2040039)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 810737553727979550) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 10469621788) (lf 1450033) (lf 1450033)) (node (lf 6510190609) (lf 738675560569667598) (lf 6510190609) (lf 6510190609)) (node (lf 16577880243) (lf 9076626829067826954262) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854093) (lf 1135007172595253302) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508503) (lf 8265060173910305767468) (lf 65424767508503) (lf 65424767508503)) (node (lf 136354475983060) (lf 1071947981182058534) (lf 136354475983060) (lf 136354475983060)) (lf 8389599297)) (node (node (lf 1269907) (lf 1135024762163740739) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 1116992771199713334) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 6051198663690790535176) (lf 1990885) (lf 1990885)) (lf 3375405)) (node (node (lf 11879637129) (lf 1135006070465789968) (lf 11879637129) (lf 11879637129)) (node (lf 98530627489893313900199942) (lf 123159530176596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943819) (lf 8707754992490189996044) (lf 16040943819) (lf 16040943819)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 107213926793232) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 131948912164880) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 698140414741495816) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 6789194530728616263694) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 107213927071788) (lf 11476770955) (lf 11476770955)) (node (lf 16174686383) (lf 98966650126366) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 8707755005684329529380) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5704491029) (lf 12886237248) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 7896026214343152943150) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 1130534360702631992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529)) (node (node (lf 14966579351) (lf 16644595832) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 12885540928) (lf 4362592287) (lf 4362592287)) (node (lf 1941733) (lf 6789194527430081380360) (lf 1941733) (lf 1941733)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 136350381572112) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 6641539521041959993372) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 1130534357481406472) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 9076473705580984451092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 1116999921649516590) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 9298167906335885885470) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130511268676403222) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 8707755012281399296048) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3691241495) (lf 1008918473160097859) (lf 3691241495) (lf 3691241495)) (node (lf 16711688377) (lf 138550143057966) (lf 16711688377) (lf 16711688377)) (node (lf 16980353237) (lf 1098987171132375110) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 1368227) (lf 1116979577059786768) (lf 1368227) (lf 1368227)) (node (lf 12953559217) (lf 112163608428616) (lf 12953559217) (lf 12953559217)) (node (lf 6912794663) (lf 9076689871766028861448) (lf 6912794663) (lf 6912794663)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 963859940924637212) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 8855301932278463594524) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583948877) (lf 828739305504964620) (lf 7583948877) (lf 7583948877)) (node (lf 16175194349) (lf 9076861015148939018260) (lf 16175194349) (lf 16175194349))) (node (node (lf 81604190059559036492267526) (lf 12080930868) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322458773) (lf 9297969755648862617644) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1130533259848810532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 9076861041537218084932) (lf 2056435) (lf 2056435))) (node (node (lf 3825393685) (lf 1597518) (lf 3825393685) (lf 3825393685)) (node (lf 2056383) (lf 9150593965840568942644) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 6789032397843495747592) (lf 1843423) (lf 1843423)) (lf 3522847)) (node (node (lf 10847144912192639614982) (lf 918829986595848208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 131955086458956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2040037) (lf 6493992581253686394892) (lf 2040037) (lf 2040037)) (lf 3440987))) (node (node (node (lf 10134610055) (lf 954852741804097566) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622097) (lf 9150593952646429409308) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096273) (lf 828747553117241358) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867093) (lf 9076870023447705403414) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3288473615) (lf 900827140743299136) (lf 3288473615) (lf 3288473615)) (node (lf 65424633159703) (lf 1008900880974069804) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 1130504673351368752) (lf 778333) (lf 778333)) (lf 8121098337)) (node (node (lf 10478164980977407000588) (lf 1080987066810892384) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 117659958689846) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 7305577260705321746440) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 1368201) (lf 100060793061392) (lf 1368201) (lf 1368201)) (node (lf 1035945575462789314) (lf 123159664394326) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68727060930637) (lf 6051198666989325418510) (lf 68727060930637) (lf 68727060930637)) (lf 3277175)))) (node (node (node (node (lf 1335431) (lf 107215269134352) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1117009263874179088) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1130494775062216712) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 9076590795872761413646) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7453250302387237781643) (lf 1080971124496269356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 109961766567966) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726246480931749908) (lf 1071941933398343700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298262528114529304756) (lf 6789194543922755797030) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339626117) (lf 109962102161480) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023605) (lf 7527172397661583638574) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389402717) (lf 1130538758749208632) (lf 8389402717) (lf 8389402717)) (lf 3440907)) (node (node (lf 12953313437) (lf 711654505045000208) (lf 12953313437) (lf 12953313437)) (node (lf 12953575607) (lf 117660629778496) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 7231952413996934955016) (lf 16443613413) (lf 16443613413)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 548880) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 86871887822876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990904631520952460) (lf 698136016963354636) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131957436268718) (lf 9002749779680795328532) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 918820095354028164) (lf 13087653934) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 9298275992726942973982) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 1130534358420930582) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147449) (lf 7305793459875714990136) (lf 8121147449) (lf 8121147449))) (node (node (lf 47832446984211) (lf 1135019269370642508) (lf 47832446984211) (lf 47832446984211)) (node (lf 516139) (lf 100067638165556) (lf 516139) (lf 516139)) (node (lf 16980353181) (lf 1130534364192292972) (lf 16980353181) (lf 16980353181)) (lf 3490073)) (node (node (lf 10773132750418740527108) (lf 864785690750451728) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 6051171644292049518604) (lf 1892519) (lf 1892519)) (lf 3244369))) (node (node (node (lf 2617319431) (lf 1134996726765027356) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221903) (lf 7527172387765978988572) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302198289) (lf 1062934733606715404) (lf 5302198289) (lf 5302198289)) (node (lf 132507124990128) (lf 6789140491931134230550) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 96217938911367) (lf 900819991971561526) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 100067101294636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 1130500274633703462) (lf 15101255881) (lf 15101255881)) (node (lf 114852565098911132447113276) (lf 9076870070726705397868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 153935386165268) (lf 1117009266760155220) (lf 153935386165268) (lf 153935386165268)) (node (lf 1400987) (lf 138550545711156) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 9076428662987640897544) (lf 827459) (lf 827459)) (lf 3309861)) (node (node (lf 15503581351) (lf 1135002771930857488) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 1080980466318344270) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974473) (lf 6789149493632830849036) (lf 1974473) (lf 1974473)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 1134996726899245086) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446957) (lf 136349911810076) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473472743178256) (lf 891797947900542990) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 112434676557187077582389300) (lf 7231871364596804927524) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3288473609) (lf 954868679756505152) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 116559775957036) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 1062946279485440048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1729450434685173824)) (node (node (lf 10537312397) (lf 15033720928) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 123157516910646) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 6493929528659879837704) (lf 1925315) (lf 1925315)) (lf 3211569)) (node (node (lf 1515685) (lf 1008911876090232848) (lf 1515685) (lf 1515685)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (node (lf 110016382146554406048989228) (lf 6493929531958414721038) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 112163272884240) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 1117015860944044048) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315497029) (lf 1130504670667014152) (lf 7315497029) (lf 7315497029)) (node (lf 9298226494919463764140) (lf 7305793436785970806798) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143965709) (lf 11544059948) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 1008893184392675358) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 747682760361295894) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 9076861025044543668262) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087519248530) (lf 1080973872671359048) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639157) (lf 1008901980485697582) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 1130533261996294212) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 12886196380) (lf 918820090991050768) (lf 12886196380) (lf 12886196380)) (node (lf 12819292319) (lf 123158187999296) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 9076626821371245559816) (lf 16443547813) (lf 16443547813)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 783715955829489692) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 7379481341585722294300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 698140415009931276) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946225) (lf 7305739396888977145876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828892453707908) (lf 918841538447507508) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 7527055302971760164908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650899) (lf 792723704772952100) (lf 16577650899) (lf 16577650899)) (node (lf 2040055) (lf 9076689898154307928120) (lf 2040055) (lf 2040055))) (node (node (lf 118209782210711) (lf 116553870327875) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 9150449850652492824628) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1108015258960576620) (lf 6510338079) (lf 6510338079)) (lf 3473693)) (node (node (lf 12148121765) (lf 954857684640038928) (lf 12148121765) (lf 12148121765)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 6493920523659648335884) (lf 16577781927) (lf 16577781927)) (lf 3424597))) (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 918820091125661724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510190665) (lf 1107970729880502284) (lf 6510190665) (lf 6510190665)) (node (lf 16577896691) (lf 6789194535126662774806) (lf 16577896691) (lf 16577896691))) (node (node (lf 95668115988618) (lf 1008913531129298998) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772796967) (lf 105564659515436) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950549) (lf 1130511269750145062) (lf 16711950549) (lf 16711950549)) (lf 1139548160517701820)) (node (node (lf 237595) (lf 14227767363) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (node (lf 942147) (lf 7231763262812585050120) (lf 942147) (lf 942147)) (lf 3227943)) (node (node (lf 11879637157) (lf 918833285130780688) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172895966150788) (lf 15033172046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 7231952416195958210572) (lf 7449976939) (lf 7449976939)) (lf 3342701))) (node (node (node (lf 4899020805) (lf 13087522846) (lf 4899020805) (lf 4899020805)) (node (lf 11216124835161333678124) (lf 9297933719155262193694) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 7305703376888051138596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 1008911880586788928) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9298167914032467279916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1107982275759226928) (lf 1810587) (lf 1810587)) (lf 3195139)) (node (node (lf 8117414155484147122316) (lf 1117024662070427760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 138550679928886) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 9076473698983914684424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424565)) (node (node (lf 1450121) (lf 918844280247222288) (lf 1450121) (lf 1450121)) (node (lf 4899512329) (lf 9298276037806919712880) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873101) (lf 6493992582353198022670) (lf 132507057873101) (lf 132507057873101)) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 89620801110032) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1080976068271767568) (lf 11745468587) (lf 11745468587)) (node (lf 13490512009) (lf 698134917183275016) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823949) (lf 9002749776382260445198) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739467) (lf 918828892922937388) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783085) (lf 7822230222052832739358) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 7231952429390097743908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 1135012670153392192) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 98967723868206) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1130512370469748792) (lf 1728667) (lf 1728667)) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 1135043456478969976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 6494001586253917896712) (lf 7852564549) (lf 7852564549)) (lf 3391803))) (node (node (node (lf 872488965) (lf 123151745310736) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 16643981328) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 1062934733338279944) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143666798638) (lf 9076861011850404134926) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81000834017446539126980612) (lf 107214061289518) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 116558836432926) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 828747553654112278) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117028513516142774) (lf 9076626843361478115376) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 2080563219) (lf 954875282128011340) (lf 2080563219) (lf 2080563219)) (node (lf 12953526453) (lf 123156980039726) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 1130533262130511942) (lf 16980386013) (lf 16980386013)) (lf 3326223)) (node (node (lf 303139) (lf 774706000279355408) (lf 303139) (lf 303139)) (node (lf 12953575609) (lf 136352327729216) (lf 12953575609) (lf 12953575609)) (node (lf 7449927719) (lf 8707754990291166740488) (lf 7449927719) (lf 7449927719)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 918841536836894748) (lf 11074183301) (lf 11074183301)) (node (lf 26941189316623) (lf 98966515908636) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 1130500272888872972) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194609) (lf 9002893894868871446548) (lf 7584194609) (lf 7584194609))) (node (node (lf 25840603750411) (lf 1116991674574110772) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447573) (lf 7527082324569524437036) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430036119) (lf 891802896575283236) (lf 14430036119) (lf 14430036119)) (node (lf 2039993) (lf 9076689904751377694788) (lf 2039993) (lf 2039993))) (node (node (lf 963870386419851398) (lf 138549404860494) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 7822338320538517733428) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 5460866824533992112136) (lf 15101321375) (lf 15101321375)) (lf 3440927)) (node (node (lf 1368103) (lf 819750793317302288) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 8265096220299510841420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892553) (lf 8707538819708075819020) (lf 1892553) (lf 1892553)) (lf 3539287))) (node (node (node (lf 10134560903) (lf 819744752982736926) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 8265096193911231774748) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583932433) (lf 747682759824424974) (lf 7583932433) (lf 7583932433)) (node (lf 9224480056519836713138) (lf 8707745990788493377558) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973581) (lf 12215148598) (lf 1140973581) (lf 1140973581)) (node (lf 30239992635415) (lf 9150503889449974857772) (lf 30239992635415) (lf 30239992635415)) (node (lf 136353804878024) (lf 1130537658029604902) (lf 136353804878024) (lf 136353804878024)) (lf 8389533793)) (node (node (lf 1269899) (lf 1135024766928781398) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 12214452278) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 6124985639985762959368) (lf 1876163) (lf 1876163)) (lf 3391789)) (node (node (lf 1450151) (lf 12080021520) (lf 1450151) (lf 1450151)) (node (lf 98531217785703672605851654) (lf 131955623329876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943787) (lf 9002902897670079692812) (lf 16040943787) (lf 16040943787)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 95668450738192) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 136347495546896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646729) (lf 1130485978969063432) (lf 1646729) (lf 1646729)) (node (lf 132507057627309) (lf 7231916388498450808846) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624254603) (lf 954857689941966892) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607919) (lf 100066161770526) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879364) (lf 882790749048438804) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298276040563618513076) (lf 8781541981979301953572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704687637) (lf 12885450816) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023607) (lf 100067235512366) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 1098979474550980664) (lf 1810525) (lf 1810525)) (lf 3227913)) (node (node (lf 14966579343) (lf 16912769148) (lf 14966579343) (lf 14966579343)) (node (lf 4228309039) (lf 8855392024062220468288) (lf 4228309039) (lf 4228309039)) (node (lf 2007269) (lf 7231916385199915925512) (lf 2007269) (lf 2007269)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 136352529055760) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 7526983236581629083676) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 1098963530357309448) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268774) (lf 6125057704176870785044) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112711552835717) (lf 1135014320159031342) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 123155906297886) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 1130512368188047382) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 8781541988576371720240) (lf 2039929) (lf 2039929))) (node (node (lf 5838725143) (lf 1080976071694614604) (lf 5838725143) (lf 5838725143)) (node (lf 1116998273120780468) (lf 7084369478396991160372) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832803997) (lf 1107994370387132486) (lf 14832803997) (lf 14832803997)) (lf 3375385)) (node (node (lf 1400995) (lf 10603446288) (lf 1400995) (lf 1400995)) (node (lf 12953526449) (lf 1008916274136858696) (lf 12953526449) (lf 12953526449)) (node (lf 1958119) (lf 9003074032256896827400) (lf 1958119) (lf 1958119)) (lf 3457357))) (node (node (node (lf 1105927) (lf 963856087936163868) (lf 1105927) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 9150449837458353291292) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231057) (lf 882790748511567884) (lf 5302231057) (lf 5302231057)) (node (lf 132507192107185) (lf 9076897043945958047764) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81605370723237347941498886) (lf 12080144436) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 6936804533563976614036) (lf 98967589650476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255893) (lf 1071946881670430756) (lf 15101255893) (lf 15101255893)) (node (lf 2056427) (lf 9076861042636729712710) (lf 2056427) (lf 2056427))) (node (node (lf 3825393673) (lf 963886879429279828) (lf 3825393673) (lf 3825393673)) (node (lf 1466539) (lf 123157382692916) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 7231754255613330292744) (lf 1843421) (lf 1843421)) (lf 3178789)) (node (node (lf 88859811120685952352403462) (lf 95662746484752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 136353133035596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876169) (lf 6789140486433576091660) (lf 1876169) (lf 1876169)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 1080971123556745246) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 9298167905236374257692) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473472877428808) (lf 828740405016592398) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 68727597867061) (lf 9076897045045469675542) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175837705) (lf 918841539252813888) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 1080958476085739564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 882802294390292528) (lf 761939) (lf 761939)) (lf 8121098305)) (node (node (lf 10478164998020038606868) (lf 1117015863829921888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 8855446061760190873654) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 8707529810309797806088) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 12416589989) (lf 1116992771199516688) (lf 12416589989) (lf 12416589989)) (node (lf 963880284776317062) (lf 131955757547606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68727060930605) (lf 6493920524759159963662) (lf 68727060930605) (lf 68727060930605)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 109962102112272) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 1135023662652096528) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 792718755695558664) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 7305739393590442262542) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 1116987276527599660) (lf 1155085) (lf 1155085)) (node (lf 16174817457) (lf 8265060166213724373022) (lf 16174817457) (lf 16174817457)) (node (lf 12544308438262509764628) (lf 1130537656821645332) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9298276040562678857908) (lf 9076590809066900946982) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136348821) (lf 109964249645128) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 109962840309806) (lf 8120639541) (lf 8120639541)) (node (lf 6510321693) (lf 891820488761327684) (lf 6510321693) (lf 6510321693)) (lf 3457291)) (node (node (lf 15100797085) (lf 774704900767711248) (lf 15100797085) (lf 15100797085)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 7305739390291907379208) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 1597456) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 7527046286976412385308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 698139315498287116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436235950) (lf 6789194534027151147028) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828891447050372) (lf 819754099167117364) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 136350046027806) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419007622332438) (lf 1107970730551590934) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131065) (lf 8707746009480191049784) (lf 8121131065) (lf 8121131065))) (node (node (lf 47832447049751) (lf 13691543628) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 7527136372163099492404) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 1099008061853302892) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 10773348923200854310916) (lf 900814488306286608) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 9298122893429356281928) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 6493893502061884063756) (lf 16040911047) (lf 16040911047)) (lf 3342673))) (node (node (node (lf 4764803079) (lf 1134992876326379548) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 900805692616146972) (lf 131403384971407) (lf 131403384971407)) (node (lf 7584096335) (lf 1130533258238197772) (lf 7584096335) (lf 7584096335)) (node (lf 1990771) (lf 7305649325995941199894) (lf 1990771) (lf 1990771))) (node (node (lf 783713206178758790) (lf 100066497511478) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 864785691690139692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950551) (lf 828753601303609382) (lf 16711950551) (lf 16711950551)) (node (lf 1139548161054703836) (lf 9076897092324469669996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 153935386165256) (lf 1135023665269669972) (lf 153935386165256) (lf 153935386165256)) (node (lf 2056363) (lf 864791189248278582) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 5534662808028219293704) (lf 827427) (lf 827427)) (lf 3326245)) (node (node (lf 12282290311) (lf 11677319184) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 14227767374) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040009) (lf 6789194529629104635916) (lf 2040009) (lf 2040009)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 1135014319085289502) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672337) (lf 138548935098396) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 1130512367651176462) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187076642734132) (lf 7305658340891777351716) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10035244958226898321416) (lf 963875884313002048) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135801968320663) (lf 117659287601196) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130533260654116912) (lf 1810643) (lf 1810643)) (lf 1729450434148171840)) (node (node (lf 12684861589) (lf 15033172035) (lf 12684861589) (lf 12684861589)) (node (lf 12953559197) (lf 131953610063926) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 7231799291609604079624) (lf 1925283) (lf 1925283)) (lf 3244337)) (node (node (lf 1351817) (lf 1080969471201902608) (lf 1351817) (lf 1351817)) (node (lf 4899528773) (lf 9298276029010826690656) (lf 4899528773) (lf 4899528773)) (node (lf 110016824881924623630434348) (lf 6789077437138304417806) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 13086867472) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 15033171984) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167947789) (lf 882790748243132424) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007367613317292) (lf 8707745986390446866446) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42334217707533) (lf 11543273516) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 1080950779504345118) (lf 12282405043) (lf 12282405043)) (node (lf 16443482325) (lf 1130494776001740822) (lf 16443482325) (lf 16443482325)) (node (lf 136905775308983) (lf 7231952435987167510576) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 954862087049461892) (lf 1135017070347386952) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 11677581358) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369933) (lf 1071964473856475204) (lf 8389369933) (lf 8389369933)) (lf 3326221)) (node (node (lf 15033680028) (lf 85767141687312) (lf 15033680028) (lf 15033680028)) (node (lf 12819226783) (lf 9150666030031676768320) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 7305793433487435923464) (lf 15369543845) (lf 15369543845)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 810737553593761820) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 8264925057125391384604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 738675560435449868) (lf 5302214727) (lf 5302214727)) (node (lf 925807) (lf 8707691946493453205524) (lf 925807) (lf 925807))) (node (node (lf 1171471) (lf 954862087988478004) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 783720898397323308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134423) (lf 1130500274499485732) (lf 14430134423) (lf 14430134423)) (node (lf 16712130745) (lf 9076861034940148318264) (lf 16712130745) (lf 16712130745))) (node (node (lf 819742003734659206) (lf 117653516173379) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548467) (lf 9298023803242437673012) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 1130538762238869612) (lf 6376054863) (lf 6376054863)) (lf 3490077)) (node (node (lf 11611185285) (lf 1080958476085461008) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 136352864600136) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 6789068428839538032652) (lf 15503777959) (lf 15503777959)) (lf 3539285))) (node (node (node (lf 2617434119) (lf 774708756708950046) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 7822338307344378200092) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583932489) (lf 698139315632504846) (lf 7583932489) (lf 7583932489)) (node (lf 16443662547) (lf 9076590800270807924758) (lf 16443662547) (lf 16443662547))) (node (node (lf 95668115988614) (lf 1080971125167358006) (lf 95668115988614) (lf 95668115988614)) (node (lf 34638441930791) (lf 900814488709169196) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711852233) (lf 891803996086911014) (lf 16711852233) (lf 16711852233)) (lf 9335178535360133824700)) (node (node (lf 253979) (lf 1080981565829988419) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 8265060179407863906358) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 7305550239107557474312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260711)) (node (node (lf 12416508069) (lf 98961281417232) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 16107044942) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8707691942095406694412) (lf 16040960235) (lf 16040960235)) (lf 3162479))) (node (node (node (lf 4899086345) (lf 783720904101576748) (lf 4899086345) (lf 4899086345)) (node (lf 11216124826914795126800) (lf 94568603549726) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16309215443) (lf 698140415546802196) (lf 16309215443) (lf 16309215443)) (node (lf 134706483601589) (lf 8707655926492527198244) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 1008911876090257472) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 123156845821996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1130538758212337712) (lf 2056415) (lf 2056415)) (lf 3219847)) (node (node (lf 1302559) (lf 1135039058432458864) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 900825483825446976) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069)) (lf 3506485)) (node (node (lf 1515657) (lf 109956397858832) (lf 1515657) (lf 1515657)) (node (lf 13490512069) (lf 136355548954736) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873069) (lf 6789140487533087719438) (lf 132507057873069) (lf 132507057873069)) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 107212987154448) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 1135019264605519888) (lf 11611234443) (lf 11611234443)) (node (lf 1646789) (lf 698136016694919176) (lf 1646789) (lf 1646789)) (node (lf 132507057823917) (lf 9076536752677232869390) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 80396297311661228071944203) (lf 918841537910636588) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 132503030849709) (lf 9150395795362336374814) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 792718756500865044) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 7305739405685070168100) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1946329107) (lf 1135012667535679552) (lf 1946329107) (lf 1946329107)) (node (lf 3825655861) (lf 7379517380278345973806) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 1062950677531951160) (lf 2056395) (lf 2056395)) (lf 3383707)) (node (node (lf 10671546511) (lf 16644333688) (lf 10671546511) (lf 10671546511)) (node (lf 4362592311) (lf 112163071557696) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 7231871349203642138632) (lf 7852564517) (lf 7852564517)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 131952334995472) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 16912449552) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 1130533257969762312) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143398363182) (lf 8707538824106122330132) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 81000834017453136398098436) (lf 1008901984982138926) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16308920467) (lf 117658348077086) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1130504671606538262) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117028513516011702) (lf 7305793455477668479024) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 3691175955) (lf 963882476215304259) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184565) (lf 131953073193006) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 1071965573368102982) (lf 15101304989) (lf 15101304989)) (lf 3375377)) (node (node (lf 319523) (lf 918821190502694928) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 138551351017536) (lf 12953575601) (lf 12953575601)) (node (lf 7986798663) (lf 8781541966586139164680) (lf 7986798663) (lf 7986798663)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 954852741669879836) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060967) (lf 9150404801462079504412) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231113) (lf 828739301008433164) (lf 5302231113) (lf 5302231113)) (node (lf 7584194609) (lf 8707754996888236507156) (lf 7584194609) (lf 7584194609))) (node (node (lf 43432789794827) (lf 1116999922052169780) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025317) (lf 7822230229749414133804) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650839) (lf 1130512369127571492) (lf 16577650839) (lf 16577650839)) (node (lf 1024123) (lf 8781713136357328388164) (lf 1024123) (lf 1024123))) (node (node (lf 7896026205551422750854) (lf 138551552344142) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 12080234548) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 6051162634893771505672) (lf 14967038111) (lf 14967038111)) (lf 3473695)) (node (node (lf 10846928735012479320070) (lf 864786790262095888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 9150593979034708475980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081637) (lf 9076473701182937939980) (lf 16712081637) (lf 16712081637)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 864780749256523806) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365777) (lf 8855392004271011168284) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510157841) (lf 792718756098211854) (lf 6510157841) (lf 6510157841)) (node (lf 2007157) (lf 9076689879462610255894) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 12214362166) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633258023) (lf 112161729380396) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354475983048) (lf 1130538757541249062) (lf 136354475983048) (lf 136354475983048)) (lf 8389533761)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 8265096208204882935862) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 6789068426640514777096) (lf 1876131) (lf 1876131)) (lf 3457325)) (node (node (lf 12416508041) (lf 864791188308672528) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 136353669906516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 9076689873965052117004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 98966985670672) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 138546787237904) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 738675560167014408) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 7305703364793423233038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 1008900885470511148) (lf 11476787339) (lf 11476787339)) (node (lf 12953460909) (lf 105563719991326) (lf 12953460909) (lf 12953460909)) (node (lf 12544200348022960848916) (lf 891797948303196180) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298276040563618382004) (lf 9076689887159191650340) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46732801187861) (lf 13087801408) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 9150449847353957941294) (lf 8120639543) (lf 8120639543)) (node (lf 6510321749) (lf 1130537659237564472) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 122606218043535) (lf 16912449603) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 9298113881832055013440) (lf 4228309023) (lf 4228309023)) (node (lf 1876165) (lf 7305703361494888349704) (lf 1876165) (lf 1876165)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 138549404860432) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 8855148809891132719132) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1107970729612066824) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 6493992585651732906004) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552966797) (lf 11678277678) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140480991253) (lf 9298239963929923944478) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 1062934734277804054) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147509) (lf 9076689893756261417008) (lf 8121147509) (lf 8121147509))) (node (node (lf 5838921751) (lf 1080976073842098252) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 7527091336166825705524) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1130538759688732742) (lf 16980353229) (lf 16980353229)) (lf 3408153)) (node (node (lf 1466531) (lf 783720896249823248) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 13422411848) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2023655) (lf 9076861008551869251592) (lf 2023655) (lf 2023655)) (lf 3178833))) (node (node (node (lf 1006706695) (lf 1008892084880957468) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 9298023790048298139676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510207049) (lf 1130511268005314572) (lf 6510207049) (lf 6510207049)) (node (lf 16175194289) (lf 6125057705276382412822) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044590043142) (lf 864791194952532022) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9002857885867424759972) (lf 8264961094718503436332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150857) (lf 1130537657895387172) (lf 14430150857) (lf 14430150857)) (node (lf 2072701) (lf 9076870049835984470086) (lf 2072701) (lf 2072701))) (node (node (lf 3825377289) (lf 963886874261880899) (lf 3825377289) (lf 3825377289)) (node (lf 1466523) (lf 131953475846196) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 7305541231908302716936) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 12282355879) (lf 1080959575597105168) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 138552156323916) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081609) (lf 7305649320498383061004) (lf 16712081609) (lf 16712081609)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 1116982328389730334) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 123155772080156) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716463577138528272) (lf 1130504671069667342) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 66528305913909) (lf 6494001601647080685604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957193) (lf 107215269249088) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1116987273641574444) (lf 105015777091735) (lf 105015777091735)) (node (lf 778323) (lf 891809493645049904) (lf 778323) (lf 778323)) (lf 8120967233)) (node (node (lf 10478164998020038606860) (lf 1117015865977405536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 9150593966940080570422) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 9076464691784659927048) (lf 1892515) (lf 1892515)) (lf 3506479)) (node (node (lf 11879620745) (lf 12214255632) (lf 11879620745) (lf 11879620745)) (node (lf 1035937878814244998) (lf 9150666047623862812768) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129722466349) (lf 6789068429939049660430) (lf 62129722466349) (lf 62129722466349)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 112155286593552) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 14227767312) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 1130500272620437512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8855504637150434525356) (lf 8707691943194918322190) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42333143932939) (lf 1116999921515298860) (lf 42333143932939) (lf 42333143932939)) (node (lf 1080969475564880044) (lf 8855355976573503766558) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916741) (lf 1130538756333289492) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 8707745999584586399782) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 954873083104755784) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705081) (lf 8265060175009817395246) (lf 8120705081) (lf 8120705081)) (node (lf 6241820749) (lf 1130512371275055172) (lf 6241820749) (lf 6241820749)) (lf 3178765)) (node (node (lf 15101075615) (lf 810733698323546128) (lf 15101075615) (lf 15101075615)) (node (lf 12953575583) (lf 9150593972437638709312) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 8707691939896383438856) (lf 15906676901) (lf 15906676901)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 774708756574732316) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 9297933718055750565916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097464460) (lf 666609718919331852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407344877742) (lf 9002803822876323872788) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828892453707914) (lf 864790095440904244) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248573974) (lf 1130538756467507222) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130805) (lf 8707755016679445807160) (lf 16712130805) (lf 16712130805))) (node (node (lf 118208171532435) (lf 13690830915) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 864790089736650804) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1108015258624950299) (lf 6510338135) (lf 6510338135)) (lf 3391773)) (node (node (lf 10773348927598900822020) (lf 918828887084204048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 6789041407241773760524) (lf 16040911015) (lf 16040911015)) (lf 3375445))) (node (node (node (lf 1543626759) (lf 1135014318951071772) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 7822320292945868685340) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510206993) (lf 1071941932861472780) (lf 6510206993) (lf 6510206993)) (node (lf 7986896947) (lf 6494001593950499291158) (lf 7986896947) (lf 7986896947))) (node (node (lf 86871016292486) (lf 963870386754863158) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 8855301941074556616748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711868617) (lf 1130504672680280102) (lf 16711868617) (lf 16711868617)) (lf 1139548161054703804)) (node (node (lf 153935386148872) (lf 1135023662652096579) (lf 153935386148872) (lf 153935386148872)) (node (lf 2056347) (lf 9150449851752004452406) (lf 2056347) (lf 2056347)) (node (lf 876647) (lf 6493893499862860808200) (lf 876647) (lf 876647)) (lf 3162407)) (node (node (lf 15503646887) (lf 819754091852234768) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 14362001486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664420122824) (lf 7305703363693911605260) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3244397))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 62126769446929) (lf 7527046288075924013086) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 1062934733740933134) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028083) (lf 6789194542823244169252) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 963875879145463872) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 8855446056262632734764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1071953478740197424) (lf 1810635) (lf 1810635)) (lf 3162371)) (node (node (lf 12684861581) (lf 15033983072) (lf 12684861581) (lf 12684861581)) (node (lf 16980123837) (lf 9298276005921082507318) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 7305586267904576503816) (lf 1990851) (lf 1990851)) (lf 3309873)) (node (node (lf 12416589961) (lf 1116998268757737488) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 136354475212896) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824881924623227781164) (lf 9076473702282449567758) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 116559171977232) (lf 1597587) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 1135039055815114768) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7315496973) (lf 1130511267736879112) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 8781532962685419290638) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 918829992434565166) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 10603839518) (lf 12148170899) (lf 12148170899)) (node (lf 16443416773) (lf 792718756635082774) (lf 16443416773) (lf 16443416773)) (node (lf 135805995245751) (lf 7305739412282139934768) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 8855446057362144362542) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 1107993270875504708) (lf 6241755165) (lf 6241755165)) (lf 3162383)) (node (node (lf 123158188507292) (lf 954848888546885648) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581121) (lf 9298239982621621616704) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8707745983091911983112) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 819744752848519196) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 7084360458003596869660) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1130493675819008012) (lf 7449731143) (lf 7449731143)) (node (lf 7584210993) (lf 9002839851673342902292) (lf 7584210993) (lf 7584210993))) (node (node (lf 25840603766799) (lf 963869287243235380) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 8264925065921484406828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14967038151) (lf 828752501791981604) (lf 14967038151) (lf 14967038151)) (node (lf 2040053) (lf 8707755023276515573828) (lf 2040053) (lf 2040053))) (node (node (lf 963857191810515078) (lf 131954482479182) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548459) (lf 105565196386356) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130538762373087342) (lf 6376054815) (lf 6376054815)) (lf 3522845)) (node (node (lf 12148056197) (lf 1116987273641295888) (lf 12148056197) (lf 12148056197)) (node (lf 1728707) (lf 138551887888456) (lf 1728707) (lf 1728707)) (node (lf 16712081639) (lf 8781316788803793485836) (lf 16712081639) (lf 16712081639)) (lf 3359063))) (node (node (node (lf 4764917767) (lf 878296495940796446) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 8265060165114212745244) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5167980561) (lf 666610818430959630) (lf 5167980561) (lf 5167980561)) (node (lf 16443662515) (lf 7305739397988488773654) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 1116992774085738550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 109962706092076) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950537) (lf 1130512369261789222) (lf 16711950537) (lf 16711950537)) (lf 8389599345)) (node (node (lf 1286299) (lf 1117010363385823299) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 112162400469046) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 8707502788712033533960) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 11208532105) (lf 954862082686615568) (lf 11208532105) (lf 11208532105)) (node (lf 47834058006599) (lf 16643981390) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 9076626823570268815372) (lf 15906726091) (lf 15906726091)) (lf 3244399))) (node (node (node (lf 9740205138888510980100) (lf 878297596391964716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124835161333678096) (lf 783713201815928862) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134419) (lf 738675560972320788) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028053) (lf 8781442902787499622436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013723795) (lf 1080969474624847936) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 131952938975276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 882806692436803640) (lf 1826971) (lf 1826971)) (lf 3293443)) (node (node (lf 10551816850382935736334) (lf 16107462768) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 8855337980866691924032) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 7231862342004387381256) (lf 7852630117) (lf 7852630117)) (lf 3408183)) (node (node (lf 828759099600830600) (lf 13422362640) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 138554572243056) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639757) (lf 7231862345302922264590) (lf 139104127639757) (lf 139104127639757)) (lf 3178881))))))
set_option maxRecDepth 524288 in
private def p25125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d6a1f2c415086d0f260318082878f00cc1d987590ec21fc43c6879b0f560f1c1e483e707ca1224243853d081e13cc3e184b29dd31ae479346958b721a523dcc7f70f71129677483a282033d5428581010905126e252849aa01b0ec41e44ffb8d863fea0e5c1a70395089e2f08226a0170df41ac4faf834e3fc41258faea013038403f4fa7834e3e9a803cf1305f91f0e3e187ed0f9540161148358a0070c940d1470f8e1e09f43e787769f2f01cc7cb43ef8b620eec1f744c9877601cc26483f087df0fcc1f75001873e066a38fc7ef0e3d1f7e3f487de8be7086c2c084210be53ffe3ab827c9ffb08fc13e4771834e1dc27fdc49f09c93ede2c78fb69ff3061c09f4fb789423eda3c1c7fd0f060ce27e6c5b11f993ed60d38fb49fef02bc08c4ff58cb61a8a7f9c58b0bba192c30b4ff18b4611147bb4fef85be3ee27f6c40d01053fae1dd85b1080a0fba7f4c69d05f93f9e25184e89fcb00e40414fe386e608ca1ecc3b907b13f867bb8fdf819a1c8c3d34771839209fc3abc7710ead3f7619f82589fb700dc0414147828e03522aac5550a9e0b7c0e54fd38772010c7e942c58592128c34842c1858a0b041ac4f7d834e3df22f9c5db0be53e5e2d883bb08023e5a7ecc56d0ade00827ebc3b305d63e7c7dc84c189821ea27eac3bb0b16010c1fe8fd3885e0f5a216c42d084e142a7e6c58f1f993f4611f80d89e7f0eec2d784011e7d09460b9803f0165089e1288227011e083232fc65f06b11f56325862e8abb1fc43ea855c9f9f022406c4f7d8b523df27e6c3fd0bad3f2e32585ad0c613f263258f149f8f0e8413c4fc5841e185a7e1c65b0d493ede1dc8fb69f83192c3184fbf8e6e1d0a7b6cf6d0f353ef62d88fbb877610041f74fb7808e3eda7dcc1a70b56072a7dbc40707b13ed612281c89f670ecc0d385ab03960f9c16c84ab0d513ec611f80de9f5f1ea426081c89f5b05cc01f80ba9f57001400a8599093e0f62117c173000a00442508118844b08bc11283589f533c0c3d244c18f9e1d7a25ec4c1097a142a7d3c24703913c4e03a8f129f4b196c2cc857a9f47166424f8f668c6b0ee431a4fa1807e05cc7c24f9f8b4e12bc1f3418b83163e2217fc7cf0e1d0bf617e834505fd3e7634582a10ac53e6e0658f998eb61c8e3f487229f2f13141f84b3d8012001409e4acb800a04fa1f5c3bb07d50b5e03783ee85a70b5c19e82d28d2b130c1f5468f828a2cf41b68ac2828b0d8c1ae835f159505060a280110281187607d81168ac71a542b1868e8c3318742b086189f2b1fe43b3c7e30ecd3e4e101824e9f2316740e1449b8936142a317c5dd0c5d3e3e04480b083b30e6c1ce81d89f1b0e6417b4f8b8af200827c4c0fb027d06d60d2802f043a06d27c3c08901a91aae04480b48d4f1a9c2b586aa8f031fb43c04207846a08f410380b29f0b02240594f8382ca057c0594f8188f219923f3c7f10fcd3dfe04480d69ed701547b54f7d85c2072a7bdc23f0c613de62d58f7787660f927bac29d06b13dce1a08353046516de0d585b70af53dc63198708942b09144e649e3942a278c33589de942b19b43378a149edf125c7b3474f80fe1d3c7b6c7f10e151dd63f487748ee31fbc3b84f6b87660f943d1c07f0f461fbc3844f3b80223cea7b4c20504b1325668782b119291eee3f687ba9ecf0ee4204803d07b13d9620385d69ec70ec41e34f618fde1e8a7afc4fb0a1210ca7aec1a503693d6e03280829eb309643184f558d963d527abc71b0ea13d5632e850a9ea71a2436c40bb81f6046205bc0b7000e02ea7a8c15d071e04ac0c14f4f82ba0e4406481849e9b1a1433c857a9e9714fc0ae812d03023d262598f478e061d127a2cbf30dbe2fda37ecb9b17e61b9c5fc46db8a5e1b6a090c6c90db21b6c32d85930af5046e08d800902411bee00186fd0df53d0e2f184168e631fb43984f418b1e0f4a79fc4c307e13cf61ba819c9e77005c06b4f398a5210da79bc29d05f13cd61dc81a900920082799c3fd1e451f763f787dc9e6331ec63c850a9e5f167402483d68f3f1f3c3cf4f2d830e04f400b80d49e571fc43a74f29830e036a793c65b0d513c96155832c9e4716c47904f17808a0b2c08e4755830e3c5a380c7010ea9024e0b2809287db0eec1f64f2187760fba789c3bb1e253c7e77e8c669e3b06f40104147802e051a78dcb010dc22c0a78cc395075d3c5e06b801702793c562ee862c9e2716f41f74f1183560762787c371075d3c3607d813c8e371fa438d47d78fd21f5a785c65b0d153c2629184329e0f14941be8f058d921b6a781c7f10f351efe3fe87be8ecb1fdc3b247038e061f0a780c289075d3bfe3bd87ed0e713bf60b0816501ad3bee2ee86149df3081412d4ef78b5e175a77ac55f0d493bce2b585710c593bc60d681af06b13bbe10282389ddb0cfc12d4eeb80d6035a3e9c3870fa53ba63c887378fee1cda773c1bb06f208ca772c2bd0f221de63fb87789dc70ef41df850a9dc311d42594edf8bda088a76ec20506f20d6276dc15b0a4205b2383c7070f7e12ca3e9c29b05d918d62cc83d88c671fbc3ab40dd8c6615a431a40db81b6003c06e46f98df21f4c2ae476d8fc61db23b5c7fd0ed51fd63fb87f49db31e3c3a0c7fd0e811d263e887488e7b0de411a47058e0a1cf2394c7370fee1ca276bc4130861179e2f383530a15) (q (ReplayFast.packedGroup 6 0xb7c0e54ee983d23af2743c17303393a160318fda9ceb01a47f54e739d9a01a4791477f9f6e3b2a27bc14b1cd112ce1298fce887700d480681b7090a12ca157c70b0e123cac31981b71eba07240e58365055e080c1c687130efe0bb221ac43509ee10ea738c5ab00c2091c21f87ea9cab16ac03086331fa20722729c39b05f5198e24086630205393e24282ab02350bd62dd82f49c5b19dc2bd42f585ea3ba2703c64908dd08a61148df18bc237c2702c393075d0f16018841d08de1ec43d78f031ec20f1202dc05b1f7209247ef4e01853a0b326fec20b0af537e612489cc9be3022c1064deb8a4a1b52548c0651f111fde3c4873480af103402b40f780b21fda063c5230861015e0f580c701ee015c0fd8dfb198e38046fc85ab1be201740fe87cf1bfa381c3e5875f0f520f9c35d84e709ca0e840a5812d1bd6128c70286b51522065c5c049fd87260ebc19e82f680af031c07b81fb00ad15fe2c2900c80af07f402b84411fae15fc73780eb13f915fe02d8f2d1f4a39da02bc1fd198e395473a8e7b1d0e015c075857e8983072c26083e68e4b066c14780b0818f03dc0638df1198e3ecc7db8deb03fa052c6fe40c783d6031a33ac33b0601033639280cc8aff0b7c7274471807a033e2c783d6818f331c07b81fb03fa11c406780c701ca03ac6e58e771cf60fd43e58e790eb23e8c2c78fb70ec21f9c7408f671c5e39f435a8485056a15fc3688674819f07f473a8e7107ea39cc7db814b1c59031e07b8cc703f607f423880571ca63a147438e77007a163c22085ab048a033c3da864907ae07243b884190eb60e7c3d980c69ca703dc66381fb03fa11c402b82df1c9e0fd422080f708e2015c16f8e4f0b561f2c3af87a907d2394c09680ce9ca739e47db814b1c5d393e73d82450c920e847b244719caa394c7278e5100b616ac07582450c923e7a063c17d018e06842a484708f6b09143f6472588e21c943da4fef8f5204b41f44fd780b6393c7968e509f4b0b7c7d24f53853e040a742ce8707ea3a126ffc5af0d6e3fd26e4c9dd141a0c4c4f8479d8f661e726d9c74b09e5129e2538634998f01a41f64093882a024a3feccc5198e142a391c41d1ec50f167b1854f1eed03de0328f5b0012050c16c813f02fa1c8c1f68039006e00f401181fb03d603dc6e484410ffa36cc6ff8df91bf603c420e8f910eb23c0c1e28485021613840ca89989b9338046e78e7b1cea03ac7a940f783d607ec7ad80650012050c16c872307da00e401b80f71f4a37246fc40f79c02373c07280f68e4701941f68f5b006e00f4004813f028605f416c8fb300ca07ec0f5872308a611046e78e751cf63d4e0428059048a3d4a7d9ce0107ea37fa391c72301d603946e547238e460fd473c8e730b56033a6e4c9fd01d603946e581e31b913ebe04684271e853e662da83f0819f016412281c91f32033a7d2cf4f09823e427cfc3a10ee13d9613f8757038d3d4e0658f99038d1c8e7008dcf010a39d473d824500b203dc06680fb0e46050c3ad82d9038d3cb62d582450fd71fac7a74f278b2a0f5a76fc5cb0d761afc718c6650af503de73d8e011cea38c46e781a7048a01640168085019a1c84391875b038e072416c8559028603dc37d4e8d8fde38042218e8c8ffb40447178deb1c5a1fde7f885ab048a1faa3f8c5ad1e291fbe220843f1c051fb60668f9903911fae3d58489039116f62de83f08fd301847d941019dc604023f2c03f1e4d1f8e2d18fae8fc301ac796475580d61d522f3c6cd0bcd1f4e1b68ede890f01c424345f38c7617ca3e8c0531f69155602e85548d870ee47d242c58d860b123e7c0611fad1f361d98f9e8f9701847f747c98d923d4a3cbc58f1ec905b60ad816c82ff05740bf418582ba0612369c6c70da506e60d281b8836706940d941b7834a06da0b7c15b02dd05c60ad817082d3056c0b4416b82b605aa1e2c3b107890f2e1d883ca8f1b0c143e9418382ba060a0c0c15d030107360d381cc838f069c0e343e787660f9a0e4c1a703910f8e1d983e287d30ecc1f4474b8f2e1d2a39fc7970e7d1cce3e887328e4b1e34392471d8f1a1c72388c78d0e211bfe3e786fe8f531f3c3d446f78fc61bda3d6c7e30f591cae3f1872a8cb31fb432c477b8fda1dea3c3c7f70f0d1c4e3fb87128f131ff43c447c78fc21faa3d9c7e90f651c663f8871880071fbc00146598fca1962279c7cd09e51e2e3e584f28f131f1c27947878f9213ca19cc78b06711e163c383388e2b1e2419c47138f0a0ce2043c713010d1bde38a808680071bdc00146ff8dfe000a7f8c5ab00c211047bb4fb980b63fc27c8c0611f710b5e1dd82d683b306ac0ec4f8183523e427bcc6cb1f0106d62c181b49e9f01847bc4f43877a3d0a36dc6c90db53d062a08f4e8dbb0ee47a0410382c6040a332c6cb0cc908360d6820c882f0ef420b417b82be05ea0e1c1a903850f561dc83d487b70ee41ed46d98d921b6236bc6c90dad1b5636486d487e30eec1f842a9835e0aa2241c3bf090506460b081908b731b2436e43d787720f5a1e9c3b907a513262dc84c8844f06b41134f2f87723cba808c05b00c237e211ec5510c4508de11b833f0479403e1ff8f209fa701a47904f2782e6045c3e1c01701611e6e2da8f208ec316547e9448781f6121a259c2ab023912263c68760890f0bd40a1440f8072) (ReplayFast.packedGroup 6 0x28c0438eb1095b094c0fc8ebd014639cc6d7814d1e51021e7398daf1d9600ac1d885d307e61e6c0ec85ad014602f469b8d3b08023b34712806d00d63a6c73481a70b563cb438587091e063cac3198f610f963e440e48f4f07ce3af409982e5047e090425681f30df618c474884110bb216242ae9031201a06dc3348659010d389676584011d9a39cc6d7802b07e61e6c0518e251d22162472a8de901123cb438480a31c9e0762796c3f30f3639cc6d78f0d81e601fa72acfa501da1d3a727ce5501b2095c74d4e259d9610047668e731b5e00ac1f9879b014607840f980bb1d363af438485ab028f18cc7b08f2d0392072c1f38e69047e0b6425581468f3739cc6d7805100aa39a47cb8ecc8c3b3b5424f8eca828f061c035814683db04bc7c840bb9ce636bc03f877f014639cc6d781ed03b63af474d814d029e39a4725806b017515fe12b80d88aab093c3b6871489ef11642328fa8898301bc3cd443b891615fa05dc0fb0b5639cc6d780530146061c7fc8f0d09560b6426040a389ee3a6c7398daf1c4a013c81b90211d9600ac816807f0e1218cc05d8fb51d6207e405140bb814640dc7398daf1c4a013c8108ecb005640b403f870b1e563c0c7f5854f201a12140f98e91036e0aac08d81f91d623e940b98de881473af405d90371ce636bc712804f20423b2c015902d00fe1c2c38c8feb02ce05cc6f48085083a028a05dd0371ce636bc712804f20423b2c015902d00fe1c2c7958f031fd602ec0228e910b12403472781b6817740dc7398daf1c4a013c8108ecb005640b403f870b1e563c0c7f58555029a39a407d80bb08761214748900d0596161476a4555a06e39cc6d78e25009e4084765802b205a01fc38486330e163c0c7f584f71d36046c30e84851cd21554806502da05a389281bce731b5e408481e503382621bea816ce7301d236ba813c7830ec6088a810cfb71fd7392c7398daf1fd640ca80ec2b103653fae7f58e4a9f533d8c7d48f4e9da716747694feb9ce636bc01384f71d3638940278feb1d9a16ac0fc8eb101ce3ed43af82ff1dd30fe403f44f79dd239cc6d790211ce636bc0f28eb103c23a440148e25009e039c27b870b1e56189476a814f1c963edc2518ecb1f5a16247d28de8a02f3b2c21dc589087540262208f6a9e8702347a14fdf8eea09f22f2c5e504193e9e2b885610d213cce012804f20113b4e02483d8897f12fc25c850a8eff03cc75847259efe39cc6d78149203907667398daf0e4a3ac407981d88e2f16247b18f5d0832083c35541d99ce636bc0ec8ecd07f23b4c0ec8ecd0e4a3ac438b8e711d351c5e76981d91d9a168c7398daf03c23a440149026894f011c25341d99ce636bc0ec80511fbd07660ec90168c4f161c7d241d98c4e01bc7398daf0e2e07640158f331d951c5e7398daf07f61dfa0ecc7251d623b4c313806f077639cc6d7807f0e161c243868f030c661dd43da8e9b03561c5c6f48089007e076401080fb1cd11c5e79183fd1d9640c40f08e9083b3048c76987251d621ed474d81ab0c4e01bc2d883bb011200fc38b8f1100420a8c0f482fb03b2037a3dac5a51f4d1c5e01f87251d623b4c3138641047e09f410781731f1d189e3928eb11da639cc6d78e25205a3af438b86330c4e07a474d4717a05a3af481b8e731b5e1c9475880e7009e3b4c38487170e9a01fc81c8de9010a40ec7258feb1d9a168c22281e90f6a3a6a81dd0391bd20fcc7398daf207640f61fd8ecaa07740dc2c7804703e60f5c7488419042e029281cd0371f663b347f58e4b03e63a443bf8fb31d9a3fac7258589036e3d74155820f0fc940de7398daf005207cc748502d9ce636bc81690358056009c7658fb71c9540b67398daf0e4a3ac40738ed30492013c27b87090fba40d431f85568c4f16943e84625856640b22abc6250aae189a81ac4431da513de7398daf09ee01fa810c14d1cd11c960fc8ebd20421c92814c0731e4540867398daf09ef3ecc76683fb1d963edc7cb84f71c95406620c90138b123d8a070c5a5004a038480947259da6079474d85a503e23a447398daf0e4a37a40129021202a40a480c5033829e3af2816c587036d40861f98e731b5e1c946f4802520423b4c077807f0e163c0c818902d1d9540c62c48722a05f1b0476a4f299e5239a2816c3fd1d9a40ae2d19029804a03bc813c43f1ed5409614e82faa04739cc0a78daea0333b3480c8e24a04339cc6d7805303ca3a6a392ced31ce636bc0fc81e51d7a3a6c029814d0e4a39a47128f971d9a3ecc3f14725811239cc6d7814d029e39a47258187007e05cc392501f829e392a80ec1871cd1406e0c3806b1efd1fae11f87eaa03301bc79150179fd6392a80ac5a500a603a4809c24b00fe3dc40e44feb9ce636bc0a48fdf9f2e39a27ebce73029236ba7e8c3fd07ad3ece73983f91b5d3d962a481a293d704ac4f54e739ce607f475e4e7383f63ac42068e731bd203c40fa8f651d2208dc73482171f2e3d6c4da8ecd007a0fd47654f65824607ec7588e731bd203c418181f503d63a4411b8e9b05fa085c16f89b09ce7103401b8f5b1cd239cc7658fb70296392a739c1f51d2200d42c481eb1d3639cc79687591e563d747b281b7041e392c15587e481ef0fd407b4e739ce607ac74d4e73881a16ac7394fa5805e085c7ae4f6580660ac40db4f2d80ba))) (q (ReplayFast.packedGroup 6 0x37c2218c329113222475e8c529113085c10d8cc8910f221c124824519c5221e28484ff09f6141463282471e6122160b2816101bd217e06f8c66908b0d041a982390a12058c27d816502c2217c6798c43108a32ec10e888508720ee401081ab0ade21746688f2d036a33bc3a685ab00c218cc0e4823f01be22240648c66910b32ec10e841f110921166218cf306820d4c11c850902c6057c27d816503523cd4010843919da108444388450132206a42fced506820d4c11c8ec902c6059442f8219043630f40d488ad00413c962208e9a915b086c0b28163043230f479a84fb0a1210e4620835306923bf412c8c33115a09142f888a0915b31041a98341069213ec12c8c33048a3c14456485f86820d4c11c8ec91daa3ca427d850908723bf442f488582c605944428887004121fe20f8f2490bf0d4c0b1834902ca058412c887f10be0084444885d1e9e221242fc1611116221c42f8f4f819231c42108c329e530d041a982390a12058c27d8165077200844448437110a11344044ed582c605946298ed5004206a4664821718a60d041a982390a1213ec794843711093ca60af8f29106d3cb61fe8f209e53026c4044ed586820d4c11c8ec919c2314c0b2816107720eec68c8d23006216ac0308f291992085c2c48f5d1daa1d32794cce10776348c03085ab07723464018816502c207d461280ed07ee01fc3848ed58c663ed4766c1c91f6231da764c50902c613ec0b281ab00420ee421c8ec918a63b340f08cc89d9b057c10b8ecc9d9313ec28483b908723b2427d8509077210e410c88871daa3c9620d8c4c9dab057c10c8839013608644054ec982be3b2410d8ecd910e20e4765c09b10153b260f08c3c90ff058c0b2887f10fa008275ec21918793ac601d8045180a30d40a781dd18913a6e77e8c329d2304b40c047c98a560df43e44e73813e05ba734c5fb0c0a15ea72cc7810f25393e36685e30a15392e0d681ab04b1389628a82809bd304dc09c802084c30b2c1304daf87720ef421846038c0617e42bd46878cf61a1c2bd4d718ad6157c3484d3d8a2a34da69dc17b094e10d2055c0ab02f534de1b5809902dd331e1fa83fb1b292f06296867f15d9177e2ef841695db0e0c36c4a6188ea124232cc5330cb11e6e1af82650f3509862cd81c284bb09841a3825c8f37080c111477f839e0bf23b8c5251e091dbe3b5824c8ed319c415e410388fe040a392c3771e091c5626485bd05f11c1612786f78e921dba0b8c7690e0a05c22cbc59b0b2e16e2334c20304d2088a28ec5f10a3a1b4a32cc3831e0918763b287790c390cde19b8211057518761118337057915fe34086d88aab13bc24842e987020ba2260c1bb059912ce14e82d0895b19fc208449b8b2a0f6221ec501086d10461c084058a4a1b621e3c7810e890ba629282ac85bb1cfc3de42af83760b3a156c60b1e090a06084816c84870d1c11a42418932142a10ac12f05d907661b28517013e043c0b8415182a2063e39b872e82f3073c12c414795da2f0404f8a6080bf01cc1f6405d828e0174030805f1ae101760a38d8900ba35da0a3c05100a6015472c41338b123e9207dc405198d02ee2c6858f1d91028e01f811f02be05e4285408783b2028c04384c11d9a02ec2d58e9b03d2063a05dc2af028e02ec33481d90146021c2608ecd0f3602f47398daf1a6e34ec07d8e6904863ac472a818f03d23a6c78681a507661c2c3848f2b0c663d847ae8f911eee0f9c10a821105d20b9409987150df6104437b418f814639cc6d7879b028e19a415780bb04863ac472a8de9011206c40ec81ff00da15fa07dc2af017619a40ec80a3010e1304766879b017a187c69b8d3b00d60a0438587091e5618cc7ae81b701f60d9475881e503f212cc74d8ebd1bd23e440e482ad04260b742aa40fb83b2028c04384c11d9a0a0438486330cb21c2c7958f030482392c07d806b055e051c05d86690f3639cc6d78d3d1a7239546f48089007e037c0c79017007e163c7d7849a855f090472580bb010e16242c38ecb094e3b52140c1470cd21e6c7398daf00fe1dfc121c0a3095a0762120c0bb0cd2028c3cd8e731b5e051c8118ebd03f23ac47eb8e6900d6090472a87251bd1090612090231d7a02ec04381d90b5a15f42c3902f0bad09061e381d90146021c2608ecd20463af40f48e9b0b5607e475881470176069433483b30f3602f47398daf1a6e34ec31c80f300fe3dac3b8870b0e121c3421e8241048618cc3ba8f910502085c10a82af01f20b9437d86f70e290abe0ec80a3010e130476690231d7a07a474d85ab028e1e6c3348e731b5e07e475880f300fe1c247b083e70956174405d8d371a760abc2c485870c3a13921e3c1d90146021c2608ecd20463af40f48e9b0b5607e47588147017619a43cd8e731b5e0e7c1e385d101e601fc38587091e5618cc7c881c905b2099479281b2878f0764051808709823b348118ebd03d23a6c2d581470f3616b47398daf1a6e34ec0a486c50bae1e5c2be85611d9618c41e38658828f0764051808709823ecc76640bb9ce636bc74881f31d7a407c0ec80a3010e130476681e11d3616ac0f98ebd0cd21e6c7398daf1f6e3b2c1fb80bb028e1c22334ce73206a36ba24dc49b07b1021e20380868cb31e6c05181d9047e095c74d85d98b5607222aec6910d160a74805408783b2) (q (ReplayFast.packedGroup 6 0x176c6768433083a24d22edc1a919760d040af834f1f6e101c64383d9093e33e416a82b7107a220404c880e8afb19fc36c443982c605947ec43c5887e18f41e2404b8afa33b462183530692012c2d685b30b6233dc668825b19de10e460a803b0072176a21cc06102ca05841fb80e110bd012e2be8ced0046031462183530682012c01c8045182a08cc65d843919ee03bc1fd902b206233bc3d08f970e22327c028807e8eaf0fcc200902b19dd10e62c5850909f6192c2ee84330c2d012e2be80c50b1610e432585dd0eae10347af804b037a185a21ccc870afa33b46218cf70fa200ec60a83fb205610e467747d18afa012c6768c430bb73d7c20e8cbb190e0d4c1a08349069e05940b081eb03fa096c67482cd01aa0ac463380e513b515f601180c518860d041a78049007a011c65d8c15190e101c2be80ef0bb633443ab87d10fae07a467482cd05621f6424f85630c121b723ecccf90d6a2d423ebc6c50ca91f4667b8c8719760d041a785a119f20b5415b863d169d1d5e005800d0b160d3c28286f98c96177476f85d68bb710e467785ab07f23dac2208f1e8afb321c60a8353069205940b0859f0b5a16cc2d88cf719a2096c67780530292327c21084ab167a0b647c8875f0f520fa4222885e8843058c0b0813e818b2114062842119da01240238407188633cc65d821d190e0d041a982390a1213ec1a784370dba107c24f8cf905aa0adc56244399f2e052464f4421818a310c67988450b02108421c821d197600ec60a80230df23d8c3cc8633008a321c01d8c1502c605840a4814f193e33a459e813f03ba0b642628cd11f2233ba21cc4fb0a120f0421c80c5188633cc210884506820d4c11c857d0076011460a8c870bb619560a78ce88bb7176c64382c70caa2b122edcc87078213ec2828cf90952176a2bec4fb0a120f0421c80c5188633cc2108581108a008c1a08353047215f460a8cbb084216040da87530f3e3d8c37cc3f307ee3c8c677457d9976057c51a80230072321c084815f03721d4c3cf86f9079503b60788756818b03141a08353047221142be8d1901da309401d888909f6142421c8c531dfa31dc0718757883a26da38dc1330ea61e7c81840ed818a21142be8d190046314c38d8cc9008a346407683f307ee3c8c69140ed9a321c6c6648c9101da1c2431987d70fb2348c3ab816502c216ac3e88ecc8fb33cfc04381e103e633847be8d068faf014c3abc1e119c103b6076814900fe32bc02a87519f2e348a38dc0ed02661d4c17f871b1a4601541fb807e8e3704cc3a9879f07de40c22becc530046012401e8047111233246128c9101da101c2be8023029232bc7cb8d2300aa3ba22bec70b1e563d740d9901d0afa161c1558d071a6a1b041a0849f07a61b6c2b146f9821628d213dc08501c60292062c34106a608e442280c504f6086c28484fb086e107c07889b684f714241a084fb069e301401e803b007210e4444827b10fe1afc0fe8ae518920b3418a8ac484f730d461e8c4d068213ec1a7850518b20b54254827a8b43163437c40c5818a168438d8c510b6a3eea38dc5a1108a3bf461983f90046039c02a807f0e161c2479586330e36078462085ab1f691c6e61e858311123d7461e46f98d7e175a32ac15f021228d22f9cf6d00fd176e2458ae08b4303b410d834106a608e428484fb086e107c4db427b89160adc56340c586a60d240628efd04bd0316422834106a608e43ec8889018a18ec13d85a10bb6303c07685f30eae32e22f9c7d904f6176c2d08c0f06820d4c11c8845018a18ec444816502c207a465f85f30e1a1dd455d871a8be703b4011850909fe13ec28285f300fe015402887fd1f2e32622f9c14f029a31fc64c80471f2e330c1fb8cc48bb7168413d834106a608e442287d9018a18ec444816502c206d43a887751576176c06a8c068bb716843ec80ed11120d041a982391385168613d834106a608e442287d9018a222427d84ff0a1214142f38023187a30142c18f5d0e9a18cc2d08c4100a61ed22d0c5db0c7630f42c180231eba1d340d2800b001a0d041a785b303d231242f98c4d0762168437c86550af616342e48c59059e0acc56445a18b42168c62d8f3f18a117ce6248c3d06820d3c0238c35059a0ac4566427b86820d4c11c88450fb2031444485f3187a160c31d802302be05847ae87510eea22146198249200209ea2f9c4fb0a12211401e843906820d4c11c87d9018a18ec444816502c21f7c0da87510fae1dd42f98abb01aa31c255dc24901c609f23efc03d02ca058466184211576092438dc0d518c503164448ccd0b06315c011850909f606d43a887530e361e7c3ef803d185203b421b841f0a1213fc27d850502ca058455d8a77014a0314456c0df1e611f7e62b80230a12057c27d84391a3a108451a8f6307960fec61480390216324a3ecc84506820d4c11c850902c613ec0b28f35007610e43ec8d1d18ae30a4210821b01da26da3ecc4fb0a1205940b18f35087221141a08353047218ec022803b02ca058c79a8023037e1f7c10d87d9183a323407688ad19b21d5e12385a500a609f43ab81c8915b05940b18f3503ba053c67f47d98436057c21085810be62aec51a8ac50fb2091c3cf83cb021e078464147df8c76176c01d8c050fbe3ac462047df82ca058412385a500a607243ad87df0c46) (ReplayFast.packedGroup 6 0x110450a40df86920d4c77e82590a12037c1a081b30466000402580c509f60f342cf843304f219dc10b80ec8cef03c465c901118c616ac2208085048a3f822cfc34906a609641e6816302ca00f401084091106244c10b844118c50f360b1816507ea09e401e8439004215d47e0888710fa228c10b87ee84f3330c6388cd9042e11041228abc847b27ec4cc809f1369038e1a9834910bd037e77e834106a606cc11980c50a1213ec1dc843300960d2412c80df01c63fcc44341b38002012c062850906a6058c1a484fb02ca06a479a803b086610e4010805b1dfa096406f80e3028f1f5444340e39142229420e844118e1037e6208c3308820914452405b8776012c6288d1501e2107440d40318b563daa000c05b047a00c47de81470002028420e8f2518a102860718d14800300c402d823d028e112c223804b01e610647de80c50a120d4c0b1834109fe0d2427d850502ca05841dc8f3504663fcc13c83cd0ffa349c10b87d708861dcc3bb8c730e323cac17f80df036601fc12d8001035602840108109008e323a1e6c50909fe13ec282816502c2015421f8441199a3cc410b80df00fe08fc38742799262314211ec16302ca203c79a8844828f016c7de814718a20fe402580f300621064062858b068213ec7b5859f0b4616ac2d38c571882316c2ee864b0356184c40e8120828f012c7de8031083a051c11e805b1a2a0fe407980c51416192c488423d8c92012a0a3c05b004a012c079803108323ef4062835302c60d040af81651e6a08cc7f9823d028e190422e8ccd1a4e01547b5854f1ca908f620c8ff302ca058c79a80f30b16142427f84fb0a0a08f43fe8d27042e1f5c3b985d31e560f4c7d2849f115908f60b281631e6a0fe411e82170f4508f62e98adc80b700c420c804b1f7a03141a98163068205946028c2101e2107460e8f350466303c7f982170ced00c6062804b1f7a14240b184fb02ca09e460283cd181e3cd42198c1d00623fcc32581a902c60594324892f1e3900c661083f5006203c40b281611852190421f85a300b62b8460387b10f5e037c78187dd047e08f47b143cd84f20d041a981b104663014025821701e23ef461083cd0cef30a421f89b8879b0d041a981b1046630140258217018a162c0b181650bba192c2d68ff30c2a3d7c33b83b90fa20f3445d80208fa30d0427d85d70d8207fa13cc0c500963ef42c5850906a6058c1a084ff09f614140b280f304f20fcc1fc83fb18a234547db8f35191e08cc3fe8217014e1f5c69385dd0c9616b43e886148faf05940b08641157609f47d88c72814f00943b987191e56029c08481b284f3012c0798fbd04f21f5c6284931887e315a3ebc05502c605943eb8c3d1e6a2114626807f0e163c0c7b1854f1e4a3daa3ebc055018a162c0258353068206c4014823300fe1c2c384870d1e063d843d99013189a2b8462b85dd0c963fcc30a867718823fc474d427980963ef4062850906a60d0427d802504f206c438d82330fae10cc68a8ff3122340ac68e47d7958a012c13c834106a606c411980f3136e0ee41a08353036208cc025816302ca1f5c01088830ba622ee3248890915b161c69547d786820d4c0d88233009603cc1e689b484f3012c7de80c50a120d4c1a084ff09f6141413c82330ffa1e8e02a802501e6162c815807f199a1c242ee864b1fe63d843eb4279958a009402580f3018a3ef4284816309f6059479a84330f4607840f98cdd1a06014c03f870b0e121c3438c86330eea09ec3da82788f47009402580f300aa1e8c02a850909f605940b18f3508662b14012804b01e60314564807f20561c2c38687190eea09ec13cc1e10352058c0b288ad0bba192c2d68ff30c6206f40dd823f004222ec13c89110626175449848ad8a120d4c27f834909f614140b2816104b622b2570c641087e11ba564c1e103e633547f88efd18d52b1656287091ec218cc385804b042e083c07980c51f7a162c5648ae120562b9466685dd0c963fcc3ebc6151ebe19dc65c8ff10fad19de1dc85ad02c60d0427d8165035616dc01083cd0cee175a572d02b1e06083c012850902c613fc27d850502ca3cd42198ff31a3a3d8c2a78f6b08823bf47984ae1842e083c284816309f605946628f3508663fcc69387b503c23372564cfbd15912b1602582171f7a2b14564c05500a633740f08cc4958f340c0a78c8e958b012c0128f0c946b33340f98d088e370fec38d419f82be05840cf49f5980a142427d8433183a107458985d31631276e1fd8cd8938f0fec68e46778cee1b62099c0250266336438d8cb882670094029807f0e161c2479586330f6a33340998d1c911331046718cdd00b6319242fc25b11092116012802b189909b6422826d136609a44fa426d84ca09b44de4845935e273c13989c6863b0c7416846c18d821b623e8c34109f61f42407c029004a30f2130c04504c11f7e34386d88fb310647e247d79dfa318a071c4411dfa31c202dc08501c6111402d45db875e066a1e2c16302ca15dc7c5404b98860314284816309f6059402585db00420ee41dd8ced19de10cc20e83f51222103460a80ef00aa1f5c32583c519ed1f5e62183b919da10742b9858b06a60d041a484fb0c2e184c49782330db21afc49881f30dda0ebc47647d18b421b622edc34106a606a4119804b018a162c621850909f6)))) (q (q (ReplayFast.packedGroup 6 0x37e0d98efd00da338406f8cf302c2077412980da83bb348c2d580611dfa018c61283f902c234c421f87eb01b506ce0018c5301be33cc05d816502c201bc14180d481bf02040018c5306a60d0413180c5846a02ee284815f09f6059405b80b1008610c2040c00318a614240b184fb02ca010405d81dd1a460314670800318a60d4c1a4808118ee110406f8cf304b203ac50a40df8082057c0b280de8103000c629804102be05940408cf301bf08ac058408180c6309404080c519c2077469185ab009a06cc0018c5302c203cc11787090c66037a117c04d00fe009c1178c9083bb01340d980c519c2000c62980410a12057c27d816500d201bc0398c2518ee32bc07481dd1a3210c401580b9045633cc122807f0e1218cc0e382df03e6341a0eec07300de06cc0628caf18ee33841a98349069e0ff40f881f319e6096468382f7048a0b7c58341b383ea03e661280ed87f61d4468c8caf1f6e03e2062c0c500ce01c461280ed195d02060018c530a12010427d808081f3052464840ed83ba03b2062c00318a6059402084fb0a12058c05dcf35010310c47c1400381760204612800318ee025407c81f1018903e603581f3036502ee66480f91a3202ec1a98095068208ec11e40bb8b1e0ee40408c250a1213ec04a843709fe0d3c28283f307f202ec1eb86dd1a46179c002800b0b623cfc24f8e30847b020461280ef0a1213ec04a843702be101c11e40f98102309401280ef07f61c6c8188cf30f4207943888ce100a601fa040c0030f5e31da001c50909f6025421b816302ca03940018c2501f2110c2208d311a460eec2da806907fe3c8468c841d0102206401043ff80d200f42cf83ff0ace0f5a07cc003184a039428484fb012a10dc1a9834102be03e468c86f90476102479740f9883a2802001c0e50a1213ec04a843706a60d040af800301f2000411c80750f62348a07cc1e50007338402780e5010a02540988d3101763ccc7b880028177142427d843707e60fe41fd8d231a32163c7e886dd000a03147cc864f09a23f32001c08501ca013c670871f195e069c0128f330e161c247818f2b1ec2000c7f882451a4633cc39181cb0ab21bec07c81f91922341c05d81f1199102ee28484fb012a10dc81886251a3202ec0238fd08e470b7c0fc8d068e3f3384012804f0ea23ccc38587091e063d847f88d230e4618cc0e582d90e3d1c8e2a785a91a7213241fe87231a311d461fc87508e3f1c247b0816302c23fc46918073027904c612585a508861fb2001c1a70e3e18cc0e481c70196156409880028f9709144e547b188821be23d7c0631df91e8e12d80da8f2f10fc67747778cee110c2208d268ee71e441d147198ece1e52387c44318ad1be64ce89b9013e280235ec6bd01ca03a460246bd980e03bc61946778a1213fc27d85051e6210fc63943cd82be05840cd41d582be05840ce41b3995e03b60a68d0680b7000402d8c0700da30440358c0b036607cc60c82df180a30540768c2504360d041a98239069e0d2417b804b136106ce000805b180e01b4076804d184a30140378c21182216ac60781b50e9a18cc0d940ed982a03b40ea85dd0b5a03b431c858b0002016c603806b181601b4608806f1842012c009801506a60d0427d83cd03e608cc30a87d107e61f3c0908c2e879b17742d6858b00da30547e081ff079a083c0358c0b00de30840368c1118321f2c3ad8775047e3f1a1e6c01500261774002834109f618543ef81c281db000402d8c0700de30840368c110b56301460a804b009a0f3410b8c0f03e630640768c11182a30a41238f9e879b000402d8c0700da304460a804b009a09e461480ed8002079c1f980ec84f3091c7ff87b483cf162c0098015069e14142d686f881db000402d8c0700d6302c0368c1100de30846028c150096142427d87cf1ce230bc61485af0d76192c3cb8c1d08661074502405b982a000402d8c2100ea30441228349017a0d4c12c8c0500960d040768239184a086c4d740ed982a000402d8c2100ea30441228349017a0d4c12c804b01da192c6148443139903b602d8c210b6230540008075182209141a480bd06a6096407683f307fa18bc4fa81d58c8230a2076c0ed0b16016c61085b1182a000403a8c11048a01cc6058349017a0d4c12c804b009a0d042eb81d5183207cc35e8323046630bc1758ab883ab091460582df038e1d6c3ba8fc681db016c6108c15000201d4608824500e6302c1a480bd06a60964602804b069e085c60781f318320bdc16f89c480b7012c000816100b601c460581d5088227ac4d4405b817a305402583530692304412c80ec8097016c02581e701e630120f3c0f1009506ce0b080df839208fc06d405b8096000403180eb01e230ca025c0011886012c0728c668097018c0778c1480030004025834102be0d240b081e70bb5012e77e8353009603141a4825900b6221c2ee8fca80b7012c1e6834906a6096406f8341036608cc000815f00b615bc43e883b042e027c662889f201e3d7a02dc04b079a03c41a4835304b2037c000850902c613ec0b2859f0866016c13c80208b3f058c0b283b9007a00821e6c34906a6096406f8001009631446208c3301d609141dd816302ca09e4406802084f3142427d803d0866272c4e684470102272206fc04b06a60d2477e825901be310461980eb01db) (q (ReplayFast.packedGroup 6 0x1c247b081e50eee015403f870b1e06000c0af81651ed61fac2d1820f0172106421790131a3908460b081e780da3dfa0eec3530692058412d80db02b20f7407987771ed5028601880810006162c2ee864b0b5a07743098615083210bc107823103ce000c21785ad0c961774318823f042203cc0e880a08423000c21780f300aa01fc0d9870919b218cc2ec41e780aa330c079807f0e161c2478186331ec6153c7b584410c62318c11f82570bb232e20eec0030062039c0ee40a180aa01fc3858f2b07ba3d740d9854f01423daa0eec15f02ca02cc30880b08063000c3e8803081c316b42ee864b06a60d247ac85ad0c96177411e800080630154025807f0e1218cc00080810062038403881dd0a9e168c62b8cb11caa053451a41dd8a1213fc27d85051ed610fc2208f308063012c000806d006210fc02a804b00fe1c247b0800100da05641f3806b0c66338c0f68cb082b3168c2d58ce281c30f740ac88870bb100c60188f6b0b46338a040c00303ba09fc67b808103ce0002040c00303ba084407380e119de0fe43b08ced0006057c0b280b301621064107823119761624040427f800608440ee80e701c233bc1fc805502be05942d1879720563dac7bb8c4301d21e943b080b118ce3c0c7958ced04621c5c65d4211804a0ffc62141dd81ce038467783f9080e33b401581dd0b5e09fc21c41dd83ba101c676802b01c233bc1fc83530692058421083c50422319c03687a300260054001858b068213ec2ee864b0af6048432d86130c2a33e420c820f046216140408cba8423004c00a802b0006038467783f900aa162c1a084fb01d2110403f8f6b0e16153c2d18f031ec633dc20c85dd0c9608421e2c4210d7607742038ced0056000c07380e119de0fe402a835306920f14076848900fe1c243198f610fd233442048c671f72110467b83e30c9618c425581790d5112260b0859e8843101c676802b01c233bc1fc8cfb0b4e09fc2108cf70f2e15647b5442181c233bc02a800307f2101c676802b04fe108467d85a703ba177432584891ed61104318825718cd12260b080e918ce095c7c3442199f6169c0b1816119a21f3c64f842109560f9c09e87ab05b212247c8427f99f609fc0748c6700da01ac66887cf193d09fe67d85a700aa01fc7b5870908823d84633806b04fd07762038ced0056000c0708cef07f201542c5850906a60d0427d80010096310c2198015002601fc3ab841d0e161c2467b8f030c6617742d68ff31ec615ec119858503e6078467c8ce919a2196c7be8cfa81c303841f981dd00de319c1dd80e704a63344029800303ce33dc327804b18860214098464f9faa0fec67640e183ba01bc63383bb01ce094c6688053000610040f38cf701c2310c1ff901483bb0eec07382530006058c0b2800100423f5467683fb03b911ce20c847283bb33441a4834f1e7e3e5c2008cfb0602327c17588d281cf0014000804301ce33b41fd8005000200fc0738c8703ba07a432a41dd81ce077467780050002008c0018cd10c9e33dc80a85e718cd193e2d88fc883bb0014000803f01ce321c0018055029e33a40f487d119a233dc07187e318cd039e0028001007e008c39187cd0fae1ec43ef81e9158e039c0a78005000200fc0118c930c9e31742d181dc81cf342463585a301cd1fae38587091e563d847bb854f0b463d7466647df800a179c00047d78f9a16cc7e480028f9b1f3439180030fa20014000804319b233741fb802319c6038c2d18c6501cf039c0ee47cd8e46000c3d887cd0fa3192c3f847cd838a008c00280e30f9a31cc7388c788f9b014c073807f0e1218cc7b087b51fe2349a3d8c0050002010c3d7c3fb07f234523bac58b06820d3c32d86b70d221a9418d82cc8ea3043408589968e9f00147914723800a3ef238fc5d70d8a07fa38dc1a900820082380c231008202c237cc42f1f05193e64380e718b9179e0b08f7e8b3f03a47bf8c668ab303a478f44d1846202c21ffc15f02ca0ffa239c20f01710ff6284815f09fe13ec28281650ffa0ff468a43ff80460ffa204c06d1df90ffe015802919da32ec1fec42f046202e2141c0051df909fe64f87cd19f509f60a68c48847b074431842118242184a0f2cc631f7233320eec4451ed5071e2d287b50392092c63341599112334207cc6510b16185a076c16302ca15cc2ba802081bf0fcc03f40c5806a020680987a10e023d72001c0df03f6000c629808106a60d0406240df8006314c0ee80430772037c63b80811992309401480e9009e03b40ac825319c2071c68380f900fe405438587091a623cac319864f0c4a3df47e68d350d6e34e20e3c1f901d905666128d2307f2037c63b844101da03a40408cc900523dac2d581e519c103b661280ed02ca000c62981dd0086057c1a98081068208d405c8419199233cc06f8c77009e03a401483b9180605641a4807f0e161c243868f2b0c661dd43d9823d1a461924239825319c209647da82450a9e071c13f827d07fa06dc14d835f070e084451d87830a2a1cd40b7425382c605940d58075004108f60408cc9005233cc06f8c7701d2013c03f870d0f6605940018c5303ba010c0af8353068208d405c84190882381a117c03f0171077627d85090862346406f8c77010233240018c5301763e0c1078037184a03a41fd804f0367162401a874f1eb9) (ReplayFast.packedGroup 6 0x74c3158ef881db3d240c140e78a7e04b40c140e3851a3bb41d740e1873205e2062c6810dad028e290816e8143184436d40818a92068203fc09b02dd01a616d824c80a71094215850a809f058c0b2871a804f16240624025804a009c0348403009d00960138401004a000c013805b0776162c2d8874f04a6014c050871e809f3f6c0004027804e174c0128027081a101c60e8c21182a0fcc001858b009e304403f85dd0b5a02040f98c0f006a028c3a6879901c61f6480940a38b5601843198f7b039102062d680030bba00942068407183a016c1f9815f02ca028c38080808147016c2c581ff035208c402081c30c2a028c343404f804a009c2068407183a308460a805b07e6000c2c5815f02ca06ac2d981e103d230642ea804f0102196c0708c290c8210fc49f857b01ce1a2c3ba85ff0c0208ba073c4cf09460bd4604814b1815038632d85dd0b6e028e60c8c1506820d241d7864907422402040cc19181e00d42c483570a12058c1a084ff069e14141678c2d0c4a1d4c3cf900d087612140518c08809f07a42068025185e175460c8c1506820d241d786490d660e845ce4027804a0d041a4834f004e013c2d981e10b4207ac0f482cf182a30b46078c19075e0acc1d08b3e809f000c3e880270006162c01283530692096c04080e101ce018c443804f009627344e784511391013e070800502be0594027820f0161013e00180e1000a00942c5802701020134073876100c603b4001815f02ca02c4118804e81db142427f84fb0a0a338c68e8d2701ee3cc2027c88706a60d2412d804f01da04cc071874d0c661ed40758c64826703ac63840ed81d6318a073c0250006016c3b0807e81c700d42c48f5c81c3000c0008761004a0382040c3530692096c1a78505182a33bc67b8cd102b2020400080e3006e319c0768439088a092c2eb88a3114a3b7a040ccef00c233dc0b0806300ca319c0e38c9f088a092c3af8fef14fd009e001864b004a009c000876101c2014c01b808081c3038c0708cef19ee33446768c6700c20fd43f140e180023f6c03f4081982a0d041a48c211852307421f83f503d230641d783a116f9009e001800500a6009a03fcc211852307460883f51ce1014e0af8165016200c630680b2804f009402d83490682057c0b081fd0bb50096001835302c60d041a4834f0a0a05940738081004a0fcc0138053035616cc3e8803100fe1ebc1dc87611e4e126c7db8021009639a424f806d0cca097c35d804f03c207a412482cd075e31ac33b8dc880ff000c012802700a602041a0834903c207a41d780e103a201fc0258f7304d901fe1f9807e81c30fcc000807f8ec21eba029c0030fa20094013807f010200c4123805280ff0fe466e40538006009401383530692096c1f987af0ec2012c027c16101b61ddc4e6403187f2349a013c08101ce000c1a983490776094c0138001009601bc12c80e1110e2752013c02700de179a013c0030776039c129835306920964070802507e640a41dd80e704a60204443834906a6096401283f300061d841a789db138e1a5418083fb18e232a468f844305d62c22012c0270102039c0b08025006203cc02981e1198a00a40a38d270c8201fc68a8133009a013c7bf8c7280ff06ac001816302be05941dc842f004202e4026806d041e01fc639870d04923f7a0a3c7d10005014e0408027006203cc01280e70006162c1a0815f0692059466e8053028e06a40d8823107fa07cc05c802b1a06106403f870b0e123c0c3198f630f6a3df42c28d271a5a34ac2ee864b0b5a196c32483a10af60ebc48041478062009c66e8053010203cc01280e70006331409986f91a2904ce014807f0e163c0c0af8165036611cc8094031804a04cc2f383bb01ce094c0188053009e3192018c3490776039c129835304b202040b28163026600840d480ed004a000c7ea85b11f8200c2099c02500063f541dd80e704a602041a9815f06920594026807300de03cc12c80e1110e00c411881f301721064099802b00fe1c2c3848f030c661f747b1854f0392319467185510c92110c31141339952053467f40e18b621f52018c0f30062057c0b28ccd1a3a00a40d9807f041e1c2c05c8f03203100c60af81650c8200c410780b9083203843da875b0ebe1ecc17f846f00fe110c0158c7081c332e466c80290be6404a018c279197206cc66c40258102039c001858b06a60d24000804b002a00c4012825300de3f440a382591ee63fcc4438133139a1c3c61940258102009c000804b009a000c628802500fe1c2431980e100da33743da87d11a4d03860258353069231cc0708d270eee097c6fc414781ce0204000804b0062013400a80030b160d4c1a4825300e601bc7e88259108a01fc38581f3028e09f461d4147869e0d2417b8161028e336464d8c65076210740428817134e40cc4f4414783ba0534654814718c1077667f8c6b028f10743e540318832000400a804b0102039c00183530692077401885b104a601bc12c8147139100c6000804d0096009c040800318a21f44012807f0e121c3431987b3006107762038f5e8063013469386410f6a11bc66e806d0eed009e0188025004e07744228fb71869077600180e7006200a401581dd0df2330a0eec00301ce02860af816509a100c6050803100aa0f7404080e703ba078410880f300fe))) (q (q (ReplayFast.packedGroup 6 0x2dcc0958069074e1c8a110c7490671087e0148193155a102c2f488890052087c1bd823d052a0ebc1a2838507260b3c0d88b2504060bd43a1876504420db45fc440b8052064c2058aac843f00a40c98aad00520dec0c98b25043e17a444486670912025421c85d109e3174c2744489817e080c133883b17f20db411187630ece1d043fc818509d61b4a130c50506b1087e014837b043e02540c9852d047a222404e840b152a14c40bd826101b6122414a8e11043a37ea205c295164a02fc4448203047a00a41bd819310760ebc1c982f50e8e1db4127861f0ca50bd62058b72847b188c592421f852a00a4592837b03260ebc1a283930ba22fe42968afd06da2ab42968667047a20ec57e820304ce00a41bd84f10ec6087c0d882cd0ba605cc17a423d95fa080c133823d15562dc45fa80bf061e37542ee8e0a847b08f45e446238a5a099c57e4029805229ba268c3af072e0672014c52d1032188c1be80290f921b5c36c85e90a5e134457e481990322c7c311837d00521b642978465162d2066311837d00521f2436b86770bd2206444484d186d60264133820309a2220e2f382229033188c1be8677162e113458d46238c4629ba3e9c13b0f61188e0d18b2506e200a429688ad110e188c14e82cf05a206c408287d315f620641b588828fa7221c1b78edb0e761d9c57e80990406087a311cb25115a0dc4014888917f2080c04c836b0a5a221c0ad86c707fa1cd439d8767043e1f4c0d88b6d059e0e3431148a18b663c42441c203110605a2312c0431f1d160e2a3819086af1aa45cd4029834629bc1ab86890cce14b41558b250c4a2bf4450809906d6080c133873b0e721cac3b387bb01ea088c10f802900fa160c0db87530f3e09245f184958a361252124c41b0491125608584948c4b030c5ed435794de2fe431288ad11120264101852d110e0ff439d87670fa62fca11ec36d047a3e541ab48ad852a22b245dc54702760642456c19d072e3c3a312c19d072e0dc4333852d113e1892452c38d16e515663108558914304cc5f1489f852a0eba278c4f116e513461b5813309a122262968afc910f09bc1338af69107179c10f40698e861d1c389876d00d118965918a3d157e2c7c312852106de17b43bac73f0ee9217e04c871890770e44556481995f60264536481781de3562296c52d102e0794296883b0d022064354c6a917ed21163dc84909077181c5cd48198a5a153c40bc6070345203e34c80ed88ea14fc07647fd831e055a3f4c51b0fd11fbe32c81a28fdb07940d147eb8a360d843f4c10b02d9181e1bc828f064a0ebc0dd8325051e0de41a28347072e181a3f1c60b0fbf090c1d742c38d920de429981e50cb20b24161900502f51f66164817a8faf042c53047d5872a0a141d7462d8ada15cc31647cd813605aa3cbc7970e891c3e1b78eda8a5b14b45cd870f074a1c3c3e68397068e0d141bc81bb0c0d1f361d3870e8f970c941d747b1853a0bda3d1c07d02a91e5e39881548e1f14b45cd83250e1d1dd63fd86d2806300c4119470f8a5a2e6c3878379075d1dc66ab80ef1b691d6e6ab80e51a911d5e2e0857a8e9f04ac18787239c161f8472d471f8a4205e408587168e37001c06a471981461ca407a471785ba29820a8c36f02a23b6a387c28f05221bf2386c06502851c2e3dc872e8c0f0b347438ee68a5b0e7c29686fc8383181c0e047098d3a04ec17d452d97f2174420444398a5a10e234ac45317b510ee21d86948bef0df433b45f5894a05a22a8c5f70aa217d2382c68103c91c0630682368df3051c355c7190f35153e305865889e31d0405f854f09e20612354c6ed17e51a565fa86ed17e119de30486da8cab183411a407f86c201fa327c38b088918c61a282cc8a9f05743a0876b0a9e1e0a314c5ed0406088228ec0af0a39189655f83fd1479188e14c87828c030e440c245a381a6168a089cb950dbe2e5a055c113015510ae05f8391085517ce03680d88bcf1d9c39d45dd9f0e001435545db8d160b422ecc12f02a516f601f8ff68b6f06ec16944ff869a0cfc1a984fe8b470344010459f8542199214fc29f004115667a083910e09153e12682e502fd1476298817a8a0b104c20a820c817713ec28480bb086d13fe7788dfd06b113de150835889a3299403f8bc48913122458d80c11501122605f80c3153511ce76c83a287b7010c1ed4471802e050a237c479095111160608541030910ee37186e717dd10e608a817a86af17c41ab442b8a7e0612210c37f015e08e2205c0bf025605fa1eecbf917360f74204c6e317ed100e09a853f03050ffe280843087fb148469b43e3840a1cf21eec5cf0df90f1636685e106b10d5e04e8222869f06c414c82ce866f0a74729431d8cce1a0c369851917c507061bc82870382081411a42ff8c5218ac2bd42f58a6234ea16dc46909ed038e1ca80e28263016409842af86ca0cda0d9c68303650a0629f8e9084ff0d9c140427d86f20aba136c06b1ff1094e1b581c8818b0df406240a386de028a124c0352025018603085d8847b0db428e422f87761a52108c3770ee107962998aec83bb102c238407580ea16f20e8c0491f01072628f8e72838f147c2528e7283670a7408a831c82f31464085836f02d905660e78f8c828f0d7c13883a28267146c69b407f8a3e01fa07bc0f70af61b2c1508edc81ef) (ReplayFast.packedGroup 6 0xbda314c37114020eba008c0110c511f7e1b987de957f0d1c1d74abd86ee1b5a55dc70f1f7e060a55cc6090ed12a6e1bb8676952b16c41f54a8189aa0672034c46300d11f3628f87cc893b0d8424e41b386f606ca3f0c3671c491c5615387e084730d4c01285e9068208e230ec3650c39071e1b581c680e701cc38a44a7859e129c1664a7f802e0462536c36b02dd299619d82fa893b0dac24e49eb8b1e27aa51ec38b01cd28ee0388f888c0302fc3004a3781d6156251ac0f301e2350a516c00f000a02c21edc42f07b528a61338ada942b09ac1388ac094030d1419d82ce93d306a44f449f58a6616e224ec36f15b110e61bd843885430a8424e49eb80860f624f4c1ad0469279e2f4802493b7170478849cf8b1e0f624e6c1bf008e0b4a4e5c9c313aa09944fc487d9a9603c46c544318a6210c2406c1a91395202604d8a288cfb19f44068265101119f6138826b10f9127633e8f78800f001c00280d48483127412049cb835607fa43fc87f00050f6e2ca83da86c70d841af8363146d176e04e8099145901b61a6833f05a901ae035806d0f610a7e778829f06b108f611e85da93930c3c4f34471801e11c24e3c5770aca1a423b4c52b0ed1072604f85ef039127161c880e6937314ac7a686d8936b04b418e80e6837b19bc0de49b1825a1e5a3b7c3750edd26be2c58efa93530c7c19282a88e37018c38d80828d2b0e1c34a4763800e1d8a4cbc007000a035a176c38f05d925be2958f048a3b0dfc28e49318d3a04fa311c3930c4524be14d81bc92270ddc2be491186ba0af2480c47d0a15236e34f84ca91a722b43a148bb871e2dca456c20306ca1c4a210c60d08411b4e1b486d2914b0a6c110489f86460562444c88917e51cce39982bc911311645ed48878ef20af241dc3070579141600c80130a091a5618286948eaf17243ab41bd86ce06f420148199f7e10aa3fcc019002603523fac091082d14a6209850a884f14a4285842709511fce77f827e8dfb0d9c2018eff0df90aee14d82ba8fc312043324339867207fa050c3810141188e19083ae8afb14ac2be41bd821e188a056c1bd015a08da3ecc28f06e61dc23cec6090da91e6e1c38b728f1b006400580b08f0b0e54144832b075d1df61bb86d88eeb14bc36d86d90bfe183c716477187261dbe18f83ae8ed716c42bd47698cfe1b523b1c00501b119a61cd88ba839319a42f381c88eb7196c6b886a48e9f1dec3c2474981820a0217ac2f50e7109561c38146811f095404747338e661df2391c10902a11c26084816882ff0e440bf46958d2a1e3237ec10f0ed11be6290827e8d2b39641d1440386ce146c087816c878f0e3c20142ed826a14fc17683c703051a061468f188c473bfc15e40a38a420dbc3ba80a286af006400580b283b7010401f82cc81532dcc5fb869917d500a601480a90c461a540d081db03ca1a041ab41db83ca19ec32c897702be0df4364839d1de2076a354c35f04451a560d18623864a188a314c0050231188e014839501520df4780461f808e0b322f2c00f000a02d22eec3951e01122600d800d016102a624485dd00520a2c37e4093841202a404945e1816a05ea2eec489051200a2244c5dd049e0ca424445dd864a12262ee84890df9177624485d1049d14b67508e77043a37520f3c25f03ce096a282c0d71c9513de0318f7e83a7074c12e448980520dc478c443b871e1112205c6cb09ed0f761be857e822710ec0898b98811f023c2f243c58f3a11b2127c24f17f100a620581a107ba0f140af852d06fa1b240148489053a0e6c28283588ab31d6c07487708a0b14cc1be865903ca37c43ec4489964a2224452840b07ba0f14299837d00520c0c32c81e50bd20b240bd80950df22e6a205c325005110260858dba815714c41bd80aa87bb2fe41e283dd0326093c194802887bb00a419281a0878b400c014434f8cb63bd434542158d3208520bfc7410ed605fc1268123038a0bda19cc5d501050c763a282f58e62054a173c39b0e1108f6166859b05a101a6226845f175900a6296806900520dec11e865903ca17a43408b9b164a2bf45fb8389062e051c3c887650f3602745e486770d51093e2048b9a847b01a41ee86951771087e101855880d300a40c98aad0a5a2c9410f888700d200a40f2867b0d0219642c985330f921b241bd819302be2bf411e8ef1049e0a742ae8df10bc208340bd800f003615ec0eb87b105f21a847c4424f9076080c05f82f50e8e1db4127863d17e508f605f839317ee2dcc1d3874e843f00a41bd8193164a01a40f2867b0d0214b457e889f155a0e4c32c83a7017e099c10f874f11b623640ed421f92de25b40edc5c10c0501a65fc802903262ab4014837b0326087c0348b25107614b457e820304ce0db4363815d047a0ebc5f981db0e861d94389834f0c51076e05f82f502fe0a7409182cf03b61ec2034c02903262ab429680290326087c57e8b2506722fe441d852d15fa199c014837b02be01a417387430fea2fcc1b685ed063a3d12173c36d017e080c133818502fe2fcc27581230bda1ec436981c50ede1fca034cafd06da1b1c05f883b0406099c0ae82f516e61d0c3a3812b00d21c4c3b68299049a0b9c2058593078a1852205c40b0fc2385c2f68bf28817398c35b8f4486732fe411ec19310760e4c17a80bf0406099c0ae86c706da)) (q (ReplayFast.packedGroup 6 0x250a463c45f089a2452461c933089a251a382c86d12ee0efc0cd45e1803e003400d83830a661c142a7857d023a1782459c2950656134233fc5330cfe04740bd48ab88e628f2454c19301ad1dae1b8876a912f243c377898a912702fc1338df290e32644374890e90db20d422b894a8f0b15cc2b287850c2d20b60f88cac9053042c3e641c986d6072240ec377075d16be14285ae8f0b14bc30a477f86461dfa193c371064d18ee3c2823088ab18ec22a846b1039206e3f4810b0ff9202e1c086d70c1625bc4e34807873e3d92318c5d3010515de0868ac08a63057c2988ee2864f0c9c1d7456d825e2b12162c2c5124614d622b881a858b118c224881c858704240a9422183260e540af801f0aee0a241d7832513520d641008983002a007c09e85350dd6225c43888e1118e20b4095827502ba0e3c7a8829b06ca328411042318f9e25dc11882c513060b0c2b686eb115515b600d8573014208341c1815f0d92159400f800d0aee15b2161c23101420b1400d8573041a0e0c0af86c90aca007c0068577058615b638281c305520d6419583a7140d0b0e3e78231014225dc4c182c30dd6225a161c7cf12ee064c4c1856d0f9e25dc4c18269043e0b0a162c01500361f3c32c89770462064c06a8573014208342f486970a660e0c0af86c9003e00343b88393063e098c1ac8299053a0b14489811d02f60254318886d105222a444988c312a205741c880bf04060d940868c5f204d18c6118819307061dc40508263116618c44058807043e2072318c45912950b1600d8573041a0d6414e829904c60b12317c7410c010b1616288ab0dd622a2162c00d0aca070c00a801b01aa14d4162886d1052224c461897b02ba0e4405f8315030a31b446942c5802a006c06a82c50adb1bac43842c58ada15942eb83f308320ee416186210192087c3178e03004e387a161c6eb128508c63e786590a660e0c0af86c90ae6159400f85770c2e0a3c162817b045208c416186310c460aa41ac83a5140f00542b68f11001a0ce2318c56d0aca005431883af07263c440ff893f881a175a318c01f0aee0e944d48358858719641c1853302f608c40af85d5074a0b0a2eac631075d0b163e786590ae6159430b828f03ca0e0c0b98565003e15dc25182c51e2e17523e7c1e5070614cc3e7817b0ba6007c00684a31fce1c1408e48e98c12196236bc3810c161b5a156c3810559237620182dd0921234651e812d06391d3e305872485731d3c15c47cf801a006c54d854f01691df61c1817a8ed70c6470242d186e20b42352c52f07b90bb614d83090d320bb234bc6c902be14cc77142d1853a0c64168463f853a0c641c982f68b6f0ca42db463b9052115c49f459193161b8c4c843bf8a4a1b241de83bf0b21175655f82328b2305842c845bb9d5639ec10e8dd68b5f0e547b445918a8a142a2b4c9830de2243a27ec98b0dc22642260c5231b5d122e14e837909810f2e39c87bb091d09ee24583ca836b157c2b48616805f085c017841f036a3d5c13d426d843609b21fbc5250ef90f16220843f18f50e862218c748697107449141f187f20fd460f41e183c207c213cc5bb0d4507c60f981f084db18ec13c42479e7609b20f8c24703ea0d2c1a881f1078a170c2e085af0b8a0be41d0834306960ebc5de8b5b0d920c345bf86df17050e860d485910b3a0fdc769835106960be41a183af1f6e127c16884fd0d6623746698c8519ca0e8415a8b3a89fb33f464b8d4107420ad435a8b3a87ef0d441a582f911a2237450f43c5835216442ce8697048e13f436686cb06960d441e2857b07ee337c2ea82f9140e34ba2eac6cb0ed50fde31f83f70baa1a94364898313161b7c4c845d58baa248231fc6cb0c7e1dac690463f8c7e336a34bc24709fa07d40d481f10b221a5c6098c1706aa0d2c1a885af0b5a0be4618825b15b230aa34bc6cd0d9615ec34b8c310ed71aec26386a28d2f304c31fc34b06a21a5c17082f911d1167636686cb07761daa123c2471a020f140f885c30b8216bc2e285ad19d6344c7698d0b093e343c31f86af17f9091e0fa8c1b0b3a34141fb8cd706aa0d2c0d481f10b2233ac3e785c50b5a096c685824716291f3e6758cd70d9a0d54365834b0af61f3c12d8d0b048e22ca3e7c62d0d4b174c490459d8d9a1b2c0d483bb0b221daa27ec1f106a20d2c17b835509fa140c35287cf0b5a16c412d84cb0b3a344c6738cfd196e34fc16f8ac88b3b0d2c1a882f70b3a2b1c1aa834b04b633c466f8d2915b30b84564c24716192b1e1aa834b04b62b2464e82e3158d2b261708ac919662c341238ca295930b84563c4af16d516761aa834b04b60d4417b8ceb19ae329c6828d0b05d612bc2ce48dd85c21acc5bc47cf83520d441a582f703ea164435286cd0d960f142bd83bb06a20d2c17b87cf1242234446e8a1f986234bc1fb8d2091bb23a417082eb194d23466098cdf07ee336a3e7c3bb06a20d2c17b834307e6174c3e783af11ba334c64e8ce707420b8c46848dd91ba281e17088e891bb33f465b82df0c9223723e7ccd7194e34143e78d128d4b1b2c2d786bb0d4916761238b0a878b1b3436581a9077216742bd42498492106c1e24a05940e287c2f88a04940f17bc2f68a06958b042c17a87e8843f032410f457f86fa14942bf4ac182563d44183831c89930cec19e84c900ea) (ReplayFast.packedGroup 6 0x298447a869d119e0b7c14d86fc8d3b06ac0d7839b02761a7418043238b12002c00e8485023a159c2bc809b0d26004c0ca88cb102a241443386710eee0c8c71484d5027d0c8e0d58123025a23d41918fe88eef219c009801d027a1ddc4674815931a21dc1888671102a38fa40fc6e712fd2056009801d064604f44728777825638a22c4c10d11950fc61918e3e85b7042c086883c8137137c00580130106026c2b784d507e2136c2b383d9003a047416d88b9103e042c3bb883c85b7137c0058013010615bc26a83f109b6159c1ec81ab0352043440f8815105a35ac6b48d631aca00d42c482db0ba2246a416c4df09aa136c2b3800b07b2004c2b783f10106043440f891908ea20543bb884306ae15cc0d480ef1b720acc3628dbc8eef137c292856f070607940bd87770b41207e40f83f907f6390240fcd6b07ea35a204dc4db003a1354005811d09be004c45e8917105a21ac041881f00fa065442383570212026c6a2482d929a004c2b783f1003a05f4096813f122e159c00583d90026020c40f807d1aea0fd46bb47778016006417486770169026e04c809b111a028449243578016006405880a106ad1ae6420840311e10d2622288d485c30c8c17b42df860e0c2c45b42b18356002c009801d02c2057c4098117069204f43bb82b110c604ac6528c9b05c21aec65a42b1803a004c0b08349027a06ac0d482b119aa32fc6528c8905d60adc68886b91a190ac60d581a9105a0ac464c82df197120b664182df18f91dde00e801302c20d2409e800b02be204c08b8865107e22d40848c7d025a2a0446b4349869205840d58013003a06bc3bb4813801600740d781a9059e0b3434181189017057c36483831de1200e44a87cf910219b444c47859102042441b477f8a7615045ed477785ee24c417c477591920c44482475786760bda394c8510132225238dc71b120a1b84481471b8dd21bbc4c2470d860a24ba382c1cf1e6d15662ac8a3714691a5e04e809b14711a1e50289b7137a17ac4e0464d85ea1c3a31dc6c70a321e1a316c58d1e15186e03e81568c0719bc24845e18e1a00247ad45d58a7618022d1c099110634f22b4ca610ad2039a2c8c31715890c7618e81828af70df436c45738a36043c46e40ed825a03b22b4c7bb0e890b8e17182df1d29159672e82e11cad14d64448822853f01bc1f6416f81ea1ca40b7400d801a0a7a298c00d1371149e006877489ff00342d144fd801a13fa07bc00d01ed013e006804e85ff003417f44f9801a37a2260c00d0c0512260068e6888ab00343434431801a3d32090c00d02410f16006857a8043003401043bf86e217521dec0e920110eee0c3871a877300344068756874307841d08cc1199e0ad464043a1992a0acc15b8c8a83e307840f88cbd188a087467a434b915a1e42162c2b7187107c60f082c503e2332a162c219042e31520f8c21b187d05ae085816a80370d3419f82cc802b0024565400d801a25dc00d8871112e15a41a581a2801b00341df801b0a961a5c0cd400d802a00341d082c509be020c0f88920874315342a58ee302c213021a5c3830cee1782163c69d0efd07c61dd83b903e10b16382801b80360f1422a8976803f0e4c00f420786323cda00dc5d1078a25dc27e801b05260f1400687cf0c162a6c55e880b06e6081c16384d084630a543b8422186d61fa200fc3192049006e1e2897707720b1400d83a1077a10cc297801f0695006e1a582c5078a25dc00d8a9b003f173c27e401b858a003400d80b1077a0ee421885730aca185424483bd058a0ee421885730aca18541e2823105120ef416283b9086215cc2b28615003e14c41ba83c512ee0884118448986ee0f1431d42218ee208821d0c3bd077210cc3c284348697248441a83c508ce25da162c3c5058a25da00fc4f907720ef41a58433002a006c4a5801f1152122200fc01f07410d2e00f83bb0d920f144bb85730aca00341dc801b0c3602d42938d251a66346c62a843f0695149e3648527089214d2293c947124617c444543c58a9a007c0cb80150036152c06b84c11dc6252c1d0c3c5003e0eec1d08d288983006c00a80d71296007c1dd877683e307c461183fb1a2d007e43689770982066443689770982149c0af801f002a003431686cf0c9a3b8c2c8870509be13540ca88eb010604fc47c8869102601f40968c0c8b2321b44bb84c1032a21b44bb84c10a4e057c3268ee30c5a1b3c1dd801f002a0ee443d859109be1354490813f12d204b465583f519591936436854b12ed18b6260886d12ee193443689770c5a135426f854b12ca247443689770982149c0af83bb003e005400683b91dc6065443a813f010604b4416462d90da25dc260862d0c9b152c34b462d8b222422260c86d12ee18b41de83b90c9a148c26084330c1a1222382c591121d193649c88030c9a1c1443689770c5a15cc2b2800d0772006c2a6854b0166215c30d887f1dc620e404f8eca90730ee462a841b189d200e326870510da25dc316800d003615342a580b3100620e442bc293118520e642b85730aca0ee430d883910fe17c404e8c551dc51c1638288ed1026113447748c3802a0004771834306aa0784119464d90da25dc2a5854d0c5a0054006801b0d920ba477180b9068200043268f048e0b20d446386e30e0a230a463c93910da25dc22688c709be))))) (q (q (q (ReplayFast.packedGroup 6 0xa54282430d921603561cf85650c8a0df406a8303061a195c0cd430d861a237c18288c481ab0fc417480d50c8a0df41ad83f105d21594009828b0cfa0e8c3c8873710b2226c46580990e1119f61c488ae8caf0cec2b2856f035615e40d782f905ee04ec351464587e20ba42b280130a4a0fc43288f0487e315941f845a98aea159c108828f0c2d15962bf809a8a0b06b40d4837704660002204c1610d9214121f8c97f0dda261a1d4c46308d624b20b6c3610a3e05b21bcc1af03520de4166434987361f4a194c32901350c36189830d11690bc640c83fc85df11d42b942db86361c12162c265131a174440f4265931a1b8c4c342558a763d420e5c265074504d609a880e82f7028c41841298a5e1e72051c0011216028c00980010652026c0d1800b003204a40e583830a6605ec05a8677111205d6378897e8253028c00980010652026c0d181750fca04a416281ca8253028c0098329013604a40e5c973028b1ba44c641298146004c000832901361fb2009c0a30002004c0e58129028a0b244c382db0336095437181e51131095616d8303020a0bbc12a87930e6221dc095815285df21941c581470f1e1d041a442db85b6226c472835f032a041418182550f221cdc42c82eb813205a216dc9870dde00a20a2c9870d26051436481cb06fa3bc40d781a905aa1a24094800b00320b6c299817b016a0df4376867712fd0b6e000819b073a19f40058019016221644ac889b013210220a2c98d01460c0c009812905b6225446f82550f1e1e443a0873707fa2144374896d032a051216dc6e302510ac615889850dda25f2158c6e30dce25e20e5c01301460004196414590de10ec4a04013802604a6000890a823f0b6c1f888bc8027028c18d83a900260354005801d0032226c3778973119606540588859022e026417540d584e2226a009c013056219f2009c00103360c0c009880b028a03541c583a30f1e1d0422286e31289035640586e310e5004e181801300320e1417782f10732226c0a380d50f1e1e443a0811f1c2621dc05f88ae823f0e641c2811f10c21114451411f802600641cc80d5070a0b640d588cb10ee057451e80bf023e31a47048129115a16a40e586570eba1f1c34d43a981460c6c1818001112a09c41d4856510de0e2c0a3878f10de0e2c3a08445128115961cd819510161c6c4b643a9918a002c00e801901621ca4428811705d704246dd42e3898e139a16fc5330ef90b16005801d0cfd00060008325014507660ec82c50aca396a162c2eb05c63a4a0eccea505c63972051c6b910190006000839703b20e54430885d0146218c1c9801d002604f4162826710090b161cb839310ca0c1c0d583a51d2615bc72d8ea305d63a9435b8fc283b300041ca889b072623941cb8013003a04f4095811f915e004c00c80d5112620c2051c11f131a028c000839507260e1436381d902ba232c44d88e5115e0da4101829b0e261d0c2ea883083b300041cb88768147028c04d8972823f199c05181e500160064000833b0db214bc05c801d1226047c1ca8393072e0e1444d88cb11ca21dc457893510b225641b2829b02ba080c0ec809f021e1cd461b87828147028c00089870cce0cec36c852b119619bc4ac40a3931a261c33688ca8003028c322800103e307c44b9400180021b244c641f18dc2261a051c89b07520004005801905be066405881f10bd21a7441888cb0352216404c80a3058a30fa34ec6c9119220bc4298099021230e2322c32b00020d0c1d743a980020d0c3e54001801606b400981af00320ea41bb880b06b2009400085e90db602e21d4c645035a004c0d783a90d3919163bb86450f1a224444c83710f0a225404d86e5111d1e1644c83710ace15e435687cf0d1a1e123c6c3711132159c2bc85d10d1a2254401878586e222041ba86e1111e0b7c3c283151c7d191632287768d3b0d640af878d000119161ba83710d3a06a43c6882d0c8a1afc40a464586e220b42e883750c8a1b444298099105d19162f481a90c8a14b46e586d105662322322c6d10c8a25f2416c5670af206a43468815106a20dc10c882d1b9920de2f481a9105a14b241ac1a9043a086c73b882d8da21ad44c24815902a087410d8e80902b374410c8dd88eef06b40d7869306b11c363868985119219bc4aa470d8e1a22f433588c48eeb3a2475082171bb91c36336867112a51a760128ef10d3a1ae600580131fd91a761d4880c8d27002c009801902be02c40004589835a06bc1b989e913ce0d622b6c611070227a2282c39706ee3bc2018c373001606b40d48019052600c44f443f18212211a1d0c81f13190ce630989e885bf002c00e8199022d0ac61cc85048137026c2b3800b035a00742bc81af05be066408b84db0d260ce41d683ab074e0ac41ac83a111950ce616f8323865606ac005801303520ce2170c66705790b7e16f84db12b10b7e04d8567001600742bc84850d2604742c4832303361a7416f839b05c2232c188867107e10b860d581af11921dd44298367158a048c17042df81361624191819b0d3a159c2bc84850d26135416f88c90eea214c471896106ce15b216fc01d0026050c0058485023a146416f86711c521ae441f812f10951ae63f5870d0e72235c3dd8a6085bf20f445a88bf05be04bc326469d890a22dc42089050d72146c33887390f76) (q (ReplayFast.packedGroup 6 0x26220c0c18110b6060c4c78833049e25d40d486e9121907c629c894883530dd4132824f12ea144c36383b7076a057429d84f30e961b942ea8f51130222c447383210d01044623f813702223d4a0c1c183049e19644ba89370c12260423588328307093c4ba845b089224f426b891e8303216c0f882570302060c09682648303095c0f8818110b606a4132c19310f106a60f8825710b6060e48686e90dde263c1c1895b0afa26220c0c3b3076e14dc25887c50e9605740c1833503521444289818104ca2084060893a84cb099449b898f1536244c1e2c9810dd626220f8c1f110b6093c1e5898f12ea21e437483c48797095c43c8305126e23a44c086f1078b064c486430588c620ca12bc24f12e907c612783b7076a0574182853f025a07c412b87c50e061d2c0c183350f16143c28b884f11fa25c449583750cee2224412424f849e247c419845312910ef62098018874b1c3c29087f683530edc1d981a886ff010c31a437987d60fb42af800507ad0c1629f81f11e8e28f2162c12f0609093e26c82c5049d0d5e3378572858b0b144ad833987620edc28d810b07961faa127c24f10f2065442d41a983521f0425843298f5a108a191c52107620edc08583cb02f10bfe16e87e8858b2434127819710f10ac63df87b6852f2a6c33b83830335095e29f815d076e0ed431d825684cb060c1c5890c84af1f040f8424f89b2134c26f82570f72093c29f81f10f8a1d2c51e8265052e0ec448683f70cce12540cc885a852f13644ad426589be134c26c82570f72093c29f81f10f8a1d2c51e8265052e255c47985210332212214bc15d076e0ed431d851b120e066442a42658a7e07c43e2874b02ba06a419a80e6849f0ec41db894f12be093c4b1866b0a321232127c24f0a2e146c493884d0706066447b86770dda257212bc4d304ae150429f893c84af1f040f88966849f0ec41db848d091e199c08581e5109907c61db83b3025a12c20d7c3711ee906ae12781ab035b1ba43778c008357093c5d386e1174906a61da83b70f0d05ee2ff801882ef0c1c1858b3a82eb28043d8408984ae02242f94145828a04240868a56828b29040858b40800300041de41218002167208fc0010a6103e600084fe81ef000407b40d580020bfa059c00109f1028e00084c081370004244403180021152013c0010d8500860008430803b0004090401980020f12009c0010041002e32f86d880030fc414b800100160c8c0a2400b81aa000614b817b035a06a4000801301460e0411980f903320d5a000c29702f6000400581990061002e005809b04c9002e000829702f606b40d485d10e7a1834005832504c9002e0d6829702f63b9c00c825106f100060d7829702f6083c2b785670356002c00e85790352000405981f103fe175c1f9811f0d1a009a08fc1ab03520a5c0f881ff058a0c940bb40b3852e15d42b3837f015e0ce2013c01901660b1408b84190a4605dc1b983a513d205d421785030952009a000c29702f606b40008ee7023d07c60d7856f0ace24fa0d7c29702f615d42b381ad003a06bc0d4809b065209f439e83791dce1a0c2de861281f303e440840d5852e05ec06a81f11319035614b80130146208c06a882a82ef20440098176823f026c15840278ace15e4346800b003a045c0d4811f0e1a38cc0138e4480030a5c0d681a91fc6000227ec6510cb102962a880a50e3a1f6a1d5c37d0d210a5e14b828b07e205dc1448297852e0a3c1d583f102ed0ac615888ff120a1b7c48143ab85220a5a0a2c14512e50a5e1f88831052e0eac0cc8295111214144c643ab87e2263427e883107562224282c6e512fd13f614a829687570a5c1d683ab09fa261c36f829512fd0a5e14b83f10ba20996132890a89fb204c04d440985361c4a1f8c013106103e6413801301f105160a2890a877b0ddc29343a98a5e16e21d0c3f907790d561438eee86970e0c4fa427b8b1a162c36a4269801200140a14135871e04d20b5c51b02d500ce019827a843f09a410f430d8c9626ba11dc3730fa9081e1c9820683830d1c11d40f7838203da182c35d0d290856187821485cb0c3c2ec428d87261dba11dc35509f907de1528664833f081421040a38702028a0bbc3a1121505d62c4800081f31bc437688230aca20aa05ac30505362442051c60b13d1004e00986c901460e0405a8ef1033e0a3c2c440b581460e0400981a9016a0e941d387e30ada0ea444440b581460e0400981ad035205d4305823b0cb20d5a051c00b0032028c058880b01f202d40bb80130cee05d60ba888881f30e9c00040a381f2028c00981f7031214d20fbc0f90146004c0ba8189831219da07cc013081214141d3880b03390356375897e81471b242ba85670146035407c837708120e9c77884fb0e4a185c14687f90d7906261c181a281b30a2c06c40f9814615d407c8013034505d60ba890a81f303e432c40d58146004c0d5800b003a07dc06a893508c600a444788c1022e02744058385074e23ec0d08311073606241ce8dc31ba6312c623814711b2229c172834a81ab028c00982df061a24a406a83a8861b118c232896b01ab0a540d140138aca035418682e90cb21944009430d87e203540cc890a81ab035448581ad0d920ddc0d783570a0a0e9c1ac850907ee065c18685250b520a2421987f91f461af2186c357061a) (ReplayFast.packedGroup 6 0xf3c21842618a0e0982284c5090862115c309867f86fa14bc33b83dd0aa1184e0b38549076e100c30983c48b6f0df405086a50cee167a284c189086216dc1be852f01421b6c33b83dd0bd215441dac59f0a120ed22dbc1670a92185c5c58be106e21b844598bde889317a4224453987ba12c227ccaf50d322b4a249c37d079d06b629c8bde831306b40c4839f100e124c279c8e908610f3e33b8492835b06240d643b5840611220c4c6f10311045634181150b6d06261e784f903120ed21e7c6e9079e2d3c279850587ba14bc21843cf879e2d4c0c4c431073e15240c443cf88621a9422b8504871b0e2c45542b985360e3415c43bd886a3ce41e783bc8ceb0cf433a467d8216146c38b46738a561b5432986850cf203522dac5b51e41187619e875684a70dac12944ed8212054c30e84ed0e59168e09585a28cdf1bdc7c9459786223b941d14041870614cc2cb804086af11d41ab445588ea1152332c9970791195e33d80a287d7195c1f5465f8a9e068a32bc29f0b6b16d412ecf1304b910261b484088c8b0c1c30ec61d04fd0bd617a827e89db13b4383463b8c76290c0868a5c8c7704240858b448c5b0264111462b8c561cd217ac109062a0bd21d1c31106ba0e8a0e5c35f0712072a161c311058518ae3df8ee08c3b042417a461797ba1b945f0461386e222ca305c3750461138e3e484e28beb0cfc1d744b3863612ca105c3191c01047e4ec831513ed03861c180e103a6082c08f45f38d322a322f8c12f025a2a32163c13b058d176623185d9082d0b9e19e82e68b330c2c52345958b2a166455e45ef86e20c942ee41d3851618ac0e945eb9e7a188a2f3ca790be22aba2efc993013e26922ecc20b04b5124e24986ef0de22ff22bbc53b0aed171e1bb82308b732ca43758b268b53064c29845a3861e2b122cfcaff0dd62c022cec12b061e0c722c4ca710dd629ca29bcb750dd62de2129c253013e220a29ac5370a6a2ff22bccb7b0dc22de22baca730dc229d22b9c09d101115be3708be08adb17ac2f78a7a8acb0c54161450984ce09bc57f44ff8a1215921d8c317076113061b384fe835f0e4c0d741138982044a1d2c6390749159e35b862c85b70e6416d40338b0a00ca07bc28b01ed11261b585a2886310c422445058dd22f82018c37d00621b62022ca29162101060e1804500820b7a01cc03700710d8e1b185050d1d15964ea89ad019228422a9c55313a9156e4e880c91419154e5088f411359154651086eb144914e63108bfc8a6f1bac3708bfe8a6b1b94600453195621bac55a45278b92006228bc66f1545145623e80528a2702442ef451188fa1a7c0fb44d1851e1342284c511017e1422288ca9f01862a0a287c187033914260608b1c8a0b0da41b38a4e8a07115c5c544ff8536042441d44f98de22882260c4c10dde1bc43748bfa896312c4279c6f10dd22ffa260c4c10dd61b945d144c1973a1b845cf44b197421b945d3449397421bac5d243ff89ea0ffa224ca0908922842247c389163911864f18461142512263a8899f0212277a153c3171391040e153810288c7178c3fa4177891205dc2318b568847108c550448982ee1222246c1bb05221cf2244c31706222cc2241c30b16ed118e18a8b2c88c3288c33889e082ef0c3c0bb445b88fa196c26544558cd61242218c45708c62f0a01cc03905bd10be23e8664884719c43358a86880728943708a2687e32ad43708ab6878b289c3728a20876f27e41dac6e9144d0ece6f68df30292355a189c09d021a18720dec311021217d2099c313026606f439b83310ee503fe07f8258876319bc086891086db0db410188a4874b1b94444433982120d9c175432386c2206a182c1bb077d050e0a183d8818b031437f4287818a1bea0f8c1f10ba628645db845317ad09963e1813e84af0a2418f8771067a05620f8ca1917da11645eb41a982562daa0cfc37305261dc20c1c287033d02be05787008303007c51d820682b714cc3a741438012120a087c3330bce1aa207fc0ff00e2050a062c25702b6043c0d480c5078a095a0adc98f018a060a010c52b00421b52087c0c504ae24343778988818b0ce41958339018a095c087895b131e1b944c08181072e056c44e837305260eba0c0c6c70302095c28a88790a760e9418281050212233434182d082b720cc062898f04ae1b1c0c0851502b60edc1da83fd0e6a07c43c4410f818a0604191898e818b0ce40c082570a2a0ddc48980c50e721eec4ad810f04ca24dc29783dd0db2233433383b284cb118412b410f8672244c062895b0e721eec36782650d5a060412b85150ab60ec41db85530de620043f3810f0ce61232087c10f12b5031619c891312b6060412b8403119a03141ee852f126e094c44e860b08c2260219cc26512190ca62e381f70031099612b86f10dd20ca2087c2570302100c08787390f760992194c3390302095c28a83b1076a263c4c0852b0ed21f2455c82ad0bd2233449b889d0fc2027c194873a8673256c19c8180874b06040ad83b7076a0e921f6c47d0b3d0f2e14d830903790ece0c083b1076e043c24942dd85ba12521a5c5470166064219ac58d0b160d2a182c3b7076a21e4473815d1b663d42132c3b1076e143c247424f83ae00620c0c24f12ea06044c486eb0dde06040c1898f121a26040d4ca9b060a24da0c1c2570dc2))) (q (q (ReplayFast.packedGroup 6 0x11dc23f811c85f70c7c17d457b8a4a15ea167c2cf172515de3768bbc8adb1bb45c244fb8dbe2f82211c3610b210986082826087af0c4408688d081db0e44076435395fe0d4658086df16050a0e2ed81930aed05c61b58171044508e63dc8228846b08d414489d508b22c7211ac289052a2c9a0b2c391017e19bc215415f82be389c730814f1af1057e0af8e3d0292365a0afc14d029635b2037c4730845018e2b68a770bda2a6202dc5e7152d012e0b2816305120a0c009806f00c6057c02d8239009600942f484fb0e4a08d434385d30b920f5c43f87af13f508d611c80bb804a17a405d415f86a60a240b281630506004c01285e90682057c516823503e60d0478c41e186a2078416645d5843e11222b4c77f060e04ac2248f510e8a1cc43d184570ba6087a149c3730526195214cc569062e0c5414c45698baa0c442e180290ad20c5c322424997762f2c223845f1415000600082488d0b000445d468380021e6a066c001019919fe0008bf48c8b00044f9462b80022f1a311c0011405188600086f48c3700045ae461780022dba309c00116e1181e0008b728bff00045e245fd80022d9a2f5c00117c5176e0008aa88bab00045cb45c380022d2a2dcc001159d16de0008afa8b530004575459f80022b8a2cac00115f116260008a6e8af3000452f4577800229aa2bac001134111b6000846c8ae700045e8456f80022d822b4c001143515460008b208a9300045ec453b80022aaa29bc001173514d60008bc88a6300045fb452f80022c9228bc00117510bae1b582ea8a0b145c4cc85051335145e28b8a5308a6296a28bc45f089a29521e7c3cf06430ed4190450588be111c4ce4503977a1b8c5df44ed862a13b212fc0d50382097a27ac0ed0ad21ac44da44f38d961b3400c44a586c212943f540ad8522183405644e380022fdc5b983091699135e13187750432086c6e644b180022fe2249c001155912360008afc88e711cc542866b151111ce336851688d7362c0778dd484bb0b5c12e44678d56072a22bc0011771115607580f31ab111260008a1c8847108c55944318a660ab600082ac879f30041e2cba50dce2ff21dac6e30dbe2e82190cba70dda2ffa156c2ad11110bde0008b4c805300040144299800227cc0148b3884ab1b8c5f340a9800202a2126c26b071211cc215421f8002222210acbdd142211a45d741c580022f6a0d6c3150c35020610f8a10800302040008457035900060008b46835b2794000c001035a1bc423589f8835b0c8410a845717b900060e281ad0862170c0004215864228820e2c321078906b619081c50b1216a419081ad0a6a0ddc14485dd0ee20c0c29b82550aee04ac1c787450e621e041908537053615442358bfd17ca08543d181f1099e2eea0e2c1ad064214d41bb84310a5e1b6433387e10e721dec14484c10ee214da0d6c3210a6a10c41bb85510b720ed42c485a9064214d41bb855108620ed42c480a10b3e099c10183650db617a42ea80bf072211243a187470e8a1d943bc876d0e62088c1268095038a0b7c0828299064206b214cc53b064214d41bb84310a5e1b6433380a10b3e0d9418a82bd1582054c14c853702460e4c18f82f6876b0c8436d80a10bd20ed2190c32109e60f3c7b24403851619ca1e7c3cf0643174420142e78642188c17385ea8807119c22b8402889f28b47ed4397872e2892224c5d5017e0e44337443d825a37ca1f8c065027d0e96146819c864f0cf453242cf974a1a645ac412f825e1912064cb1101922e2a130c51908a9011650a80448453146c3eb413386c204ca005c6cb001508363098a8283b32a6c2ca83d283ab0fec6d4418b8bd2009402941898ae6176c53b4111892e014a07cc36b110629b2040c0f9055602042a485ef034103e6218811101f20aac040818903260a2c1d241898a92068c08882ab05120202088c43101f21a9415580810ba20442089c0d504be074c0e04111873a0c9c25840f7840a12342fe80f6820313d421e40f988620aac04080f90a9217dc2f781aa81ff077c16740f9855602042f785490226124c21840e7869a03fa055cf9b0399024e1ce8111015603e4049834a810302042e8850507890206227808106e212ac28180e7020208c429a4101879e10c429783710db617fc01886d901421f243648393053a152422481d503ae06bc130863f0452083408082df001e062a073c44f0a06062404083f10722039c3a3876d0956050426b86a70af214d41c88549080602fc1928607052a3c6c1018267049a07140ec44d7889e12ac2a484e287e310c41f88a9b0a61113e22781f088930dc42db867f0d4a1b6c101826708921622227c44f0ae9119e2b78bde889f020428186170862119c54d84031422113c26b89fe88cf10c454d846708ae15bc5ef84d7175d185e31083c5878a115c30b462188621a942db8551017e099c1c8853b0c021d1c3b68f9308ae18f45ee4613953e18845584575831226b422b8a9e8a7316b431b450984f21ec2040c08103130624281c9d508ae2c721eec8a103fd0f3e54d8430831306245a3845713c90ede31587e8874b12c42978538872f1a644f741898a1206241b88431072e14bc33b83dd032616221cbc3970a92064c4d18a750aea0e94193829514e10626218818906fa14bc33b8539079d06260c48503076d141e34c8b64879f) (ReplayFast.packedGroup 6 0x1cc40d98a5902121304172866707ee13345da423996b61ce43bd81b314b2056c5de81cb8cda13020a2c1451775071e0a984ef108a1cba0d9c1cb025e2e120a2c6df177d04be0978457073e043c26a856c825f05140ad812f08ae2c545dd89ff071209ac0d98a590a060ba456f85f7013206f45a141b3828a2eec0ad88e90a0504be0978145866a2eaa097c145177e04bc0be81b3052e2eea0d9cbaf08b227fa0adc10f09aa115a097c12f177e051622b810f0dc613545de412f88ae2a4c09789ff04e214940ca8a59028a2eec2e88bbd062e056c5a1837d1e0a17a40b685f7175505b60e3833304a5056e138810f08ae04cc2668bb2828b04bc22b8a9313fe065452c810f0aee15fc5a182c7055904be56f8457073e043c09784d50c6904be22b82e901422eec2bb816d175611944ff411583320512087c457176e056c0878a59025e08e45a181b3032a27fc5ad819915260e3c1e38b850e820c2c3c7811506b908e622b810f14b20e0c0ad810f14b204bc5e08bbf06d22edc11c8b85062228f41c587410dce1e3c5dd89ff049a0d7458a833503062eaa097cbb702b6043c52c8bb304722e140978381177d08e60878a590397066422b412f88ae06542bf8a9316860f5c1c3410f82b62edc22b8239177e1744292857f17762d0c1b3810f1766146c3f482ef025e1ce439b866716b61cc43c883f708221b645c28adf067a0c4416181cb0246227c58a410f88ae15fc5a183670212244c2568769170a2b7c2f4827313fe02640b4810f037908e65db83a3170a0c145a18457032e2a4c11c89fe860b115c37c87350e82065c549830513fd0e8e0ad83818dce05b62e88bba82b70e8c5c28503176e2ef40ad8a5907462e142188361070205b40b48bab014227fc04c8ade8703129c5a1843108ae14941b083170e761ce439b87670ef61e444ff84cf06660cc448886670daa1b642f4838115be09c431644cf88ae051c3768adf05d22eea253c43108ae14941b0837d0f921b645d986670a361c5c3f444318212042c5d987c916850e8e0ad8a59176e2ef422b83a3168604241b3831508562a4c09689b50aca1934198872f177e1de4170c2e107ed10ae0cb84568747115c1d183b1832e2a4a1d1c9ff02b6296411c8bb6860b1d245d74239825a14fc22b85ef162a10ac3a18737060a2efc1fb87c90cce08e45d943058bde2c541c8832507fa2aec56f8105051e0c120adc45702b60e1e0cc8b8482b7056c2814383832a2a4a0adcbbd176e115c0ca8a9307160c5c51e87410f1e27fc0a38adf05d2056c5dd435d828e2b7a19ac9ff089a2eba0c4c1890bbe269a189c659157a37ac0d1415b82b61b9c5df415b82b609dc2bb857f16860d74188838d09aa07c216fced3094d0ab61388099055a06f2162c4cd07a90ab61c38b5a84bf0fec6c74113873a044a105c4490052087c17b85890c0e18e400585210cda155a0adc639043d0476118800a816b0dc4105409596a22f9c3388c008073002c36781aa80171124258815b0016047412f8533055a00e2034ce0b030e396a01cc5370552143c34183a30f221de41628607053623a401c80b5076201a404a40b58a92113431540958bfe11342b9406987461e5439587910ef2133c0f28667016a041416f809501ea01f40348516858b1a0c1d18791062223a432c81e5178217a433382c50b72186c18985fc858b07943338bc10d060e8c3c88779016a04342f542a980520bda12fc15b03450476258815b034610c4020c53704e21232005c4b102b6143c32f800a807307c405482c4801712c40ad81a3001613f4287400b8342143c00581a301d600a43038383007202a424682f70a6e15f40f2835f05361a0c2f58667021a165a01cc5d105321a9c1968ea48017068c1c185330a1e02f4005854702c200a4020811d000a00e4360832c823b00a4020850f04be003c29986c90cb223a42fc85e5082e0b7c08e850a84bf0e0c299850f04be1b0401c425f8a1e0cb401cc9db0071002e2a381610d920e740e98583026e068c01485330706002c19a825f0ae211f42858677082d002e1c185330d9208241ac800b055100e60ff80390c6114367ad855882b712c40ad82bd805211220adc50f057a14ac286815b0b1114363a7850d0dae199c17b85578fe61302295c50f153614ac22442bd857a15a424981930b110af62878a9b08920af4295c61b089a15ba15ec50f08922a6c15e859f089a16a215ec44905ee0dac2878a9b02ce15d405b8377073e0a6c183810902d21ce43bd82bd0cce2af436c852b023636f41d68dbb04ce18843ff87dd0a6a11342ab8ff31b7d15a63038449005215a417b432b865615e40ce450f843e28821ccc23f046a0e6418f850f067a0eba287c50f0cab0c7c0ac46459ede10b2311cab70dbe2ad2296c4d70a5915e61ba85dc8aeb15e4311809f0ae915e604e80990af118ee30f8a248b232d3c08485908adb15b42bb8b80859b0c9416646358a062e1230fca210dda27e2293c5c10a4d183e2b1811b0912118471f42a7854e27dc18589ec891702dc08d8177065a38d46ea84890d2e18ea059c47d0a8e02cc0098663099505ee307817a86370c6c2454323862e0c8a2f6c12d1725107675a841d1bb90ea6769861f09360f5431a83a88bcf0c544da42b185623b820dec3610379176e10b8de48b232d3c0868a66823b)) (q (ReplayFast.packedGroup 6 0x174c000401b89e62402009c39d02c20fcc00d80130072148c0cb832d01ee00cc35384e5032a0a842e0809b077a3e3c0218ed70a4d00ce01c8013032e0e7419685f702c203dc2a2828b0036034c1f98419099a024c79181f30b92170427980330c4a013401a805900bb16ec02e8dcf0432378a02ec21704363a2a02cca390166114c5748aef15aa01f4191404d8a2a026a01ac0130072065c1ce85c907e6133420c801b0516151419685f70126034c79180331f6e058407b81f303d207f4255830300be0fe40cb839d02c208fc036825b01aa102c0c3835b00ba00d403085ab0ebe1ea41f48453016500d66c2804d016500ce2e085c903e607a40fe832d05560e740b080f701a208fc02f805900660fd41fc82531afe361c2c380610eb23cac0db8627004602c46a6403383fa0164038825f07f6161427982ab073a05846c48d81006a06dc3a687530c661e7c0198d6b0582023c0e08da707da1ed4263805c80e33a9c6ce80f30165017e1a7868b0cba1d54265405980b20fd41fc8da080b3075476140398c7200e431c800b0892004c0148303032605f4224820b0506170c290807d007709fc08487fc8027004c00d80bd073a058401d819702ee03dc2fb8195054e016418b830f08a62d5202cc0590b32293202cc07d00b2114c5c440598616120c568827110bd00ee2248299032600a41058617060e170a009c6390076002c36780130036034c1f980831fb602b401e843503d60c3407180388077006c06983f31e46148c0cb8545002601dc145801b01a60fcc0c3819501063f947ed80ad007a00ec21a84330c12140402c8e9f07ea3a7202cc0b300b21a9c03882cf04e213e402f407181e2377a02fcb0104e22e9202cc4cd09960d3c1698363009b013402c8a7310362f9a02cc6e314a2206c5c8404d809a09c4581404d971e206c52740138516006c06983f3030e063403881970a46017c054823900b202cc36486090bee1b5433980130eb6013427240b3944e289437189f88153034c1f7405981e6034c1f98c1b01e2352c02c801381a2034c1f98161008610b4009847f08f612042c7814280e30a2c1f9801b089201c411c80b30d4e02a40798d9a8167006c069828b031a017c1f980710b1e061c0688161019a16cc2798fb709d211dc1e8842d00a602cc1de40cd8b1e1124014839d03fe074479a8fb71df2040c06a407181a63c8a02fc3f300b33c8c0df404d8202132a00dc01b009a065c1f984e6809b006c1f9839d02c20a2c026829902ee0a9c07b8138809b006c1f9828b07d607c431c8419073a058411f8137089215140ca86a7072e064423880e704d20134041805f04120cb407b80b103d2096419f80cd07c2016474c404d80360e7409b84490a8a0644134828b01ce11c40f883970d4e06541f983eb0c72106411f804d00ca01c402f8259065a0cfc10280b1041203361108dab1aa6110404280cc84430fcc1fc83fb1d8a07cc7fd8fb705a9082671183f91ac104de00d83f305160e740b08137065a03dc01481398a8a06540c8847104d202c4286413780360fcc14583eb073a044c2a281910bc209ca089c6390071017e00d83f3073a11242a286a7072e06446cd805f07f23aea00dc28b003501a607480e51a95006e00d8195032623a40d5401b84120e742c1813907e6048c135819700d20a9c089840f01063f6c01e803b086a182400d82208227148c0cb81d3073a160c09c83f30b6a04dc091854702c2172408984f308fa142c20a8013015a06fc11c842d07a23b4c02984d7132a26fc4d98423137506fe6638d9307f23aca034c39d0a8e160c0e9813907e616d40b080690ab2172408984f308fa10b41264069873a160c091826b032e04e41f985b5041201a40bb840f010606fc00dc01b03d60962034c3f304e63f6c03480eb01e236da034cdd501ca01a2139c455047109ae31c817d0892002c15e81a304160a0c30b85c300fa0c1c3914209873a160c091863902fa0c0c104832d032e064c224800b04160a0c2e1807d0e450826181839d0b0604e41f985b50246058407b832501260af42fb8209099a268c24e8ac5142d08260fe839d0126156413580b1041207a412c426b8ab2010c126c24d01e603a41fd8e0c849b093407582539b1e0fd46c6424d9aba0fd46ad42399b160fe474f4221899a183a0d9c41d0836376a0adc3c3000104be25b84ef0969000609780011709051624b83fe822b04242f34001822a00040d98a59028a27fc5d9810b04421f3456f80a11755051608a81b314b200045df81791765000622b83b108ae05141fb86670e721eec39a87410366296400087c91766042c28d849109de3d445ad876b13fe180411a400180022d0a0a2c145022b045422b414597662efc0ad8bbd036629641b7842b000205145498b430b460dc41188b5a821f0a3c0dd86288003043c22b84d5177a115c0cb8a93175e00040d98a5906ce1ce43bd87350e82115c5dd89ff0dbe042418a8445177e0cc4170400188ae000408ac4cd021d0006087845709aa115c0cb82ab0366045452c82390a4218e41b3873f0ff61ce43dd877b0e6a1d045de866d17662a4c3698495062a1bf415f89ff0662111400042398472171c5df42398ba208e45ad829b036629641b382ab0e721dec22b8bbd06120f2c126811505c22ec2126cbbd04722d6c22b87390ef6) (ReplayFast.packedGroup 6 0x2822046c0b1016e0234063425d95ae0264525425b88b22f2a0f0c1e104b5002e171800a84933c1c005405580aa002a069c0d30015031e063800a84431014005421f858a002a109c3f700150846108800a841f0ba4005420b9e12002a104c5430015080626d800a83db135400541cb89a6002a0e2c4df001506c62a2800a832b06540054197832e002a0d0c54d00150676292800a8333148c00541938a96002a0aec5b104b90446088849a81070b840418a088227136400540f5899a002a057c199001501ee16385d6808314e432940398e16055a014c43f0599002e2248041033a080402084930d0a0714060815d0baa18e400586cf0d8e00e405780290226138c303853103da123417b843b04160d943a18747043e1de4204872b05760abc10980f48073044c020832b007101061108113032601041044039815e175408981a100f606c410780410326162429082a904fe1ce43bd81cb0132174c01c41cb8b2a072c2dc420f8342124a0d8c5d50c72002c16c8041036209220d0c1a10a5e0e442ea863900161b1c0ae80af0052181c3bf848d05ee0db430042018baa182c08941b18226017c0ce41a182fa17540898295074902be05785d502260a5402083a4815f17542e880af04c9060e6bd80eb01e237dc27b8dc6815f175431c800b022600a40d082f706d2067427186c7052a14740578183084204140d8852f0402181c15c815d0925068610781138342175414c804102250a660d082218baa18e4020800b0c0e07142ea822105de1622110c2a905360c1c37e822100c5092629d80410c2509063118ab0843f01f42e981990ba9017e1ba86cf0332017c2ea40e381c635ca041c0830491047e08f8b86812b1ad404a41c9858e3bda0d5c53f1dc1068e0e489c2831b00447f241618dbe2882070c30b062e2d8a04ec21b1a8d02462a0812b0f2e3d42020c091008217540c985890892174c154848d013200e2048c04103260c7c1b984d08083112403d82e50736058410f82990a6e068c246804105ce1b240d585e90c1214d404e816d08ce162429781cf01c20a2c048818d048207920d5c7ef05cd068e03d8449043e068c2a781aa85cf01ec0d542e58baa0b94278829505ce173c27042ef83260b960d185d1035623a4132844885c7148c1f242e183a207fc5e542438676090a16ac0151eb50b3e13985dc843b08746a442cd9d5206dc75642c78b1616342e485cd0b9617546f582c703a2078450781e103a21b7c50642c78b92173451082c380c60852160c2c1036e06fc6cf42c19d7e07046d24115825a14fc08a8109062a159427683310e5e1abc443423f862e08fa15fcfbf0fd10af655a82b58dda2a3a156c667026d06d62b5855f036a03da044c0891d8606fc6d0408983820222150cd9b037e3aea0d9c41d083e06ca141c10b021a28aa13dce01067607ac79b427386763f72135c43f08823862132c535089a0712110c4dd0bd5083e0c98209841614c20f6c53105ee19b425840df9b4606dc6d54089836e36a202bc657026d01560cb80da8057099473d802b1afa103402a81b71cf204e401e84cd0792015a02ac05500f717442ea4055805635f420682651cf601540db8e7880ab00ac6be840d1f6e3e8c7178e8100aa39dc16982b50296170c72886b105c63a0a02ac02b03fa35f2015c2651cf606fc14184d30056169c2d58e831cde07a473b814f029a38bc2438e508057099473d81bf0b8a09ec2038e79005601541d08dfb011208243d287a70f563c0c3d9871101be03bc6e5807b083209ac139407b844201ec31e82a11cfd022601583a11bf606fc02a843f1cfe0a5c15082210f321e843198f610e22083c06f80ef1b96406c0448e5103da39ba150c5811e2a39f214bc44d08962882141c5d504f7099473d85d3037d09ce80d8e5082e705cc008426b9f4209aa132cf971ca2100473a826484d7052471742659afa07040a48e791f6e38ba12fc6ed170d096e0318a2084a700545168264849b29d419c8b0282df02fc07a816f0e4e13ac317423f86be0e3211cc27b1ded08861f98f62841f0fcc1f3420987e63dda03dc3f308d9000603d800083ff117c00041e188a200020eac44700010746234800083830fec000407980f200020dfc3f9000106de1fa8000835b0f84000418f86fa0ea20b2c26702c9011602289ca821f0c94087416986e20b32036c3b5078900c6036803082870d0c0f041398b1e3d9a09bc57b0579038614580e0812302442ec413384e204ca08fcbcd0dc62f3a08ecb290dc62caa08bcbdf0dc62f82081c10902560bd42758ac081ef3c141d586d481cf08141b9839506b101f603e800080c7114c000405b80c6016a071c0eb1aa9035623580f310f9034e2d6852504f6152c26c85d70c961b5401084991c9d01a603488171b6d034608f8311062e2782066c55b135502a600b811680e301c45284093837e0002047c6ed0bda2a3a041c45d000101c60858b9080db149415e406187be000202fc63902390166133885e8073083c0b381090002068c1b381690e721cc40d685d10072117c3154039953604240b3807d00b2026417587390e6206b433f819d0072154413387190186152201cc395052a00e40e7831f0732096419f85dc80b304242db85950df2063c0d64035872e286200dc6050036026a019cd951cbe052471d40138026)))) (q (q (ReplayFast.packedGroup 6 0x65c0898295022e284454f8bd700fa04b408f8b47062a0bb40aa8b650e5e0a340cf82310e6e298c1bb86f90499047e01e80f5032e2a7c5eb812d052a045c356876b0bde1a9c283814101b613fc6fb403d9716048408b86ad1422047c0ca8a63007a045c10785f70c122bc45a3809904e204cc0de8bd50806123a08fc19b022e047c090ca11022e1ab4090803d032a045c107808d03962e2c5788a9f03e209c411f4121822e0494089807d02421f240988a6317862d1c28f803a824b045c356803d022e083c0a581cb17162f0c5318af117ae0c5c138812502da057e2f48248829707fc5e14131862e0c5459b412794c62f545f0866b05ba05e2092ca6317aa0d5c5a3411f8d5a047a090c1170d5a00f208fc8e90079045e0418bde8223065c0a04107820e06fc0e08e1a820f35740db8d5a82030d1c2fa40fd810611f423c84e481d7020c51240e7844a03f42de4043846e010a05ccb8b1742112c5c340438a5a010a054c03f015202e2072c3db02261d82070c4431c2903660cc843681af273c04440d18d5a024c35a86b3058e022478580de80af015c12440cf81962f7406280cb852e096c50440c5942211945e140ab83620642052c5290031025e71c81b71c7502360ea8bc303fe2842042c0af0235020e0e285d103c2085203cc0db00960e5403c8285040a079c2d682c709e6039c79d8997015e3e1411d81f313520a4c779407986e6036c1428205046607cc11d405d815602ca005c00b132e0f52005c9971efe035c24d800a8093383c22182cc808706cc57340238ac60222001c32d0d3e149a000c001037e008a000c0010582008c7db8e471a4a000c0c9804300923aac0a781f91d6d01266f180ef04c601440f9804880a308dc02e89c28087010c06789cf028a10b2011c02300023694160805100f2127c07a8dad062607c40308a0d141e1ad4371866d1b2e27c419289dc80f30144011800105823edc6b680790106122412483250165020e0578659016501e600082c100a2008c7db8d6d1b2e01e424480af01a101e6769858f04920b4c7ce8169016501460118001058236947db8d6d03da1b1435d81f100f2021c2578d788047008c0cc8001058236947db81d100a207b410086c50d7e1aec0f88ed3139e365c1698dad010e12bc6c18043056635e40808437169e09a420985bf0651014601180010582014418982491f56127c1bf8d711aa2002c2d080e501e2357c06c8d9080a3008c00082c1184e000c0288043139e05140c9842c80a3018c00082c11f6e354407280f11abe364402889cf01ea00f40cb83ad048e057a028c997032e00f2011c001058236947db8d6d1e5e033c36e80831b06008c021849f01ea08046a881f11b5a06b42c382b7062601440ff80f11b220a5408f405183aa2824028850508722772028c1a5020e027c04b80c50ea606e2024c14f1d6d000600080511e46003c54a82090b620b5c1e08003034207b425c80f5009201ec2858085086a156420b82950ae215840ff80f7023d021600181a1152a082400080490972142c2d881ed00f63c8c00282d71e260f040428ed7014a0a5405780410b5e0232052cf2300a216c454a81ed000606841048001009212e42858085014a02ae031803c814f006407a82910ca6029c14c842f068a0d3412c8040814f0a440dd83e30c6d021603d8f430bca0a4432940518342029c0288f23001e2a540008003009203d425f81ed082e15c42b085e301ee021432940a780a23c8c54a85b105ae3c4c00083c103da10d476b80a5000a003c0598295015e01042d780b080a32a542d88050814b00140078659014202c2042c295016501260e08c268003012405290291cca0004055405183da01ea000cf23152a000421a80f502e5000602880a51e26021474b85b1152a3c8c81482d7001e387405384170bc60002055c1491c8502161bc821f000a3c842af80f507a5014668d858f02410006763824b0b4a03a47328051000205240558e43010a09446f040a78006068425f40a59b3e01262c78a951e46001407a83d8805f00bc7db81bf1ade07e46cd814b1af601245108651052a01e40688249016501e67db820103da1afc4e78ed3002a0b4c0ca848880933edc6b7814b1af6012410081ed139e005402181871aa603946b0404980c608543288295019600f432c83130336127c0c3866909c900f608b8b8a805f06fc31c863d0c8636c4016c7f1010d001e7db8e49005a36ac03e80790292053c73382a103d207e475786491d3200b46d581931f6e34bc6968eaf005e388c0c38007019e273c08880f5093e125c2138087028207dc6f3826d077a16b476740079f6e39240218049002a379c74780f5042e1b7420c8007014e3ff2017ceaf1d3200f402180491bce3a3c0428a21005e04c4043864b1d9d00f67578e99048a02f47db8d2f1a5a033c4e78111093e125c213808706263b446f386d1043628844e189d304e60d52016c1931f6e39242c78d2f1a5a07ec7d1803d03ba3abc76883c90832191408886491c46379c04380eb010a086c01686d10149037e06f81c1037e3b12065c0e117120c3c5aa40ab8196049409380aa8197069c06282870ebe1c840e6812b019504f638a85110279095612a8be8853703d454a401d833a007214cc6bf0ac509960ce8f04822b2f7c5eb8a63022a2d1a0eac06303aa) (q (ReplayFast.packedGroup 6 0x149a072c38f0b39037e06f809c81c3018c05940df810623a4057805c812f0c542f3812d065e025a06bc1cb02b5032614481cf059d02fe3ec81c2817b00f45ee40b98f920432055c60309220ab45a7408781061392016c02d024a17c4016c02d052a050435383ad1cc6001c5fe86430c7a021c3e88e6a805b1a9c0a08e5d005a03cc0c1402d8d4e050472e802d0156018454a8e66815739742e9802d94421904323802d1cd502a6060843c805f00bc51040258a7e04b4085851b09ea0cbc02c8ac50d620eda00dc0250035027e01e826b01c23ae201fc03f14fe02c2047cbe517421fac538408193620a02038cbdd0dda2e2a018c6ad058618ea017caff04e22e82003c0070d6a1acc356830300620c3c18a802f052a02041bb8e0500e1020614a80af01ea02045998a45023627942b18b49033e08c40858acd067a38dc7268267098e19545824081832e0a543b58371151a2da44f78a4916f61a041d7851902f2042c58683850e6a1ce405f87410f7615540c2407183962a6c03889d703fe2cba038c2110bf2084c33d8526806300c4038830f16e901c601886df005e017e187831516f627bc599821100be1f242f785e914922da4586810b0a3609bc0388ad3014211945af4071840602640b840318d5a00c40178197062a02bc038862314662a2c4d682110fb21dac3e485e914fa098c11a809f154901c60178031062a01c44f287d90ed6270c040823480e3001c01881cb03a100c618b83031742065c1c98a21062a2ac40578b4f14e21f643b5829d15fe098c11a820301320dac05f816f02fe053c39a82ea800f00c400386b50d660c3c18a8071015e023c0cb86df03e202a45228a3314ea1dac3e4823501da29a2054c6ad0fb202a41a88acd14fa1f2429f812d026a2bca054c6df0d5a0dac02c80ab021a188c5a9876b015208d2055c3770ee208d405587c913ca02a454540ab942e2a94054c63d02c9027e28d8203013203e2047cb4f14422fb40cb876b0d5a023c5f287c9048229c45ff87d9046a0bc41a9408f811e14fc096813514e1023e51780590fb20dac53c407196ea1b7c5b58b3316f617bc0cb87c9161a2a340768b6880b30bfc1144007805e001c35686a70d6a01643598303052a065c1c98315015e1dac1d7837303e22d4c5458a4513ca2b3409683fd0ba61cd403087bf025d016602c8dff04250166356830300b20c5c18a85d300c21a9c107819d09ca1f2459a8ac31bfe07941898221147e17e4264809f1bca149c07280a908dd01666ff8128800f1ab400385d309c9001e01786b30606065c14a805907260ebc19e83270226018403982d5000d016618781f1032e1ad43598111151a04b47368113094601847158e67029e03ec6bd4007800e037a017c315061e0c5c35a86b306062d6459f803100b201c401780f50ba6159c26184c7011e07d40f58174811f03444e680d6805f0c0c3598317061e2d6418a8b3f0062016407a8209053a17042e982c709e6023c05580df1f6e1b7476989eb05be001c18d8adb005e0d04026802a815707ac0fa827b081e0bf2047c3031f2e401a038c5c100ad01663568321026e19ec12487c9053a072c0c780590d4205ec05c405985b601640eb807a80b30d2417e8a8f098a037c1dd80c9026100c618b830f16b20c5459f829d0d6a1ab41818b9300b21f143a5803102b22c440558321026e19ec038808e81572c443e2874b0f821ee40558b91045229440ca808e81571f245d381050165023e4e28a8e806301643e2874b0f821ee418b830f16b20c5459f86b50d661ab4181808f0ad615c401880aa811f048c5478b93011e187c3a48b8a811f048c5478b93053a1ab40478b9108ea08a4528837b0296015c7a589c5017a074c588414b97221ab45d382610479023e3e4808e82472e4c356819514a208a45c887c901570c84047cba7029602ca02cc31717260c3c5ac8315167e1ad435986ad060601641908ba1026e19ec3e48b91011e06540388a51024604d429e8b8a811f0ad404781aa80e30e6c284833680b32e4c5ac829d060601c40ac8b1102a205340968a8f032a0e6c19b8a5101561ec405e827903ae27e42b8865b006209f45d3805915b505465c9812f0ba60182038cb93024604bc030811317223b84275853f151e0654528807113f208a40a587bd174e1cfc2fb820f1a6e1f34573414b9726048c082812f00c2044c5c88ee10a7e2a3c0ca871f14a104163e087c50e6e1d2c0828a51032a2a3c3a4803c820b1c3c1fe810506362b6a09ac2b10451047608e8b0e8263388c0db8e20824f0af4558412583522a9a090c08300b902760ea803c80c307c4030803c805700040df802b04320872015c09d0055047e0db843f0882387a04dc09b01fa062c254406f88c203040374049832e1dac59e40298052012203ccf7f00f228b2042c3250109045e0cb8664821b1b7c513409782a60cc4399403d821a2f5c01e8295012e2d1c3b58b65023e2f5408b8197026a2a7a086c117007a0a5404b8b470ed62d94187811f17aa072c0578a630216065c5088a9f00fa04ac2d1815106d62f841078af0812f174c01e8117015e298c04b822f20523c4c0cb8a9f02062d9433a8230812f048408f82ab007a045c057811b14c62f540868315012e0c7c5b28103032e2a7a090c03d023e045c05783c103b2049a08fc03d01ea) (ReplayFast.packedGroup 6 0xa02ac0990005014e060800280a300045d0404d80022ffa024c00117c9011e0008614808b000430c404381d2000a020c0f3000500f60778002806f00045c6403580022aba019c001169d00ae0008ad68053000457f4027800229c2011c001145d008613a8002803709dc001401388b2000a007c00101b9002e0008bca801300045cf400580022ff2001c00b0012289c0cb89ad0106289405789a3000a286400180f5142d000e001800b141202bc4d1851f001e279413f87390f76020c5128009144e065c4d680051432084c33380d70929003e000800b015e268c0018a09001e28843b587d9034608d2007c001001600245138197135a084c3338083144a000c5048a2113de017c1c7812b015e268c28f810313ca1f2450b810b038e0c72004c0010106058451240038002020c001839f0c75000e00180090017020c000863a8013020c51280010012072c04181990016289c10980f5047201ec2d982071ae1002e0008160801300045108a19032e02bc4d689a3021a00160128a1704261f2433389e50212025a001c9f9032e03ac4f789ad000202bc4d18a211422150407281090216279405c8a168003174c0c9808300060014009809d0332172400480f500021f64118831f07261dac05d833d0686158c288800b0c3a0c9c0eb84bb0149002e0cc84c7097a0be4209824e8003000400480f5142e01f40058007000200140cb800901ea2a9431c8b69012203e2005c001001203d40418be68013001401e819701060024031801a8013064c0048005013a065c16a8087033202bc00180830fb208c418f8257089e0d0c4fe832701b2019c0eb8ff500823f9404d40098326001404e808700c2000c2e480af032e00843ec8231063e0e4c3b580bb067a0d0c004807304a6005406c800b017e091c1dc8051019211e402984ff020d00260c98005004208c41a1809d00061f6405d831f010e01840cc81970106095c4fe832700ea075c3518661001215c4285803d01b6001c020842500c6003a010c00503e201840cb80030106050400d85f100fa038c14f8d76803700d40164013800a2a6c0464005800a0f34001812101a60174329400b80fa363c0788d4e801300cc2508092800b064c2e085c909e600240d080df03360f340018001010e001400581870026006c05185131201006e0c9808301ee0c4c32984631ea9004e0c980830c1204a422d80f68017170400085c901be066c043800500ae00240418669065a05dc04f864b01ee15c423e80130012020c2e0800101be066c043800500ae19a41968177013e192c10780030dba02dc04981f5008500260c980df0336000c00080830b823e5c16b819106760e6c1ce829b000a083c02b8677008a122a002c08304aa2e42001c19300060a5404381a1007a0f342e485c10ca213cc04e81450a16104c01080e0800700f400080f500c6285a000c0010006194400284350119001600180050012037c14a819b007a00040fd81f90126001c1458291010602dc5168fcf020e19a40bb82a70bee030c08e40038012001400085c101be121404181a1013a002c2808413007a149c00184350ca6006c009819b153601e431b81070bde01bc0114013832618dc009813b11b5006e000809d000610d42e080090342002c20a80df03fa07d422780371d0a1f7c121834b0335000e0c9809d0b82000400481a1001600f428080050b92037c24280830c961824306842900c6270c02e800309963c2c00d818d03fa07d408b83bf013e3a3408f8029012a176a00dc1930106027430485c9090a170400080090342002c28080050006132c785805d032e00f4031808908c217bc192805501a2003e0668106800702742e0800100120684005864b00ba065c01e8415000a3bac08f8003020e110c6d381c11d81000e00484c7013a170400081a10016104c02e81970c12149c06f8485010606340fe81f500ca0efc001400b8326031c2f4801a801312140434005890a021c04e800101be3c8c002843501f628b410785c105ae3c4c2e4822f014d001606f8f23000a003c2e082d71fa6020c32887d10c1218340ae80b10ab2270c059819713460dac15f8552800312144e780051e46121404381930002037c24286dd139e27ac06c85270012066c0c383cd015a04e476985c10b9213cc026800b03f215644e1802b00a1002e24286dd01be273c4f580d90a4e0004004819b0276002c2fb803d0272020c0138063054d009e04180d50165002e24286dd0002273c4f580d90a4e0024041832d02ee011a004c0050012020c0cb80ed009204fc26380038ac604f2000c193090a1b744f580d90a4e273c056800502723b4c2e085c909e6020c0018295032e03b405d808701fa0134265800b0002010401385590bde270c23088148007121436e89eb0006036620985fb01b1000e24286dd000617dc01e80e181060382001c52701be066c2428083025a07a4196839b054a0c040018086825b064c06f819b090a273c041804702ee0e6c152819102b21d8a023c485139e011c4f5813901be03543a88e3b037e359a06ac0d500d20a2c3b1405d81060234304805c80930a540244125833a06d207bc19d01ed034e04180d2805b020c0164071807a01c2009c0830025048e04186a681db03b40ec4105807a2a7207dc1991dad03e601e8bd281db084410986790bf2))) (q (q (ReplayFast.packedGroup 5 0x72014c0130106008400080278426021a00dc0130035008e0108001004603d40128021004603d416a8001063e07ac4fe4025805a004c00285f3154d008e00080af00260084552818d00460014009851b004201dc0008007103600ec545836b064a0efc0dd8a7c8047004c519400b802600140108077004600d41b7800a8043065c000401b80fa018c08240018002020c00981950125000e00380048003000c0008a508007020c0098093000a00040ca86ed004d000600280030042006c0f8803100021bb40898b9106ae01641568b3e8007006c0f8803106b60d9c1b0836b04ca088459f8adb0cce1a243088b91005e19f4001402180fa000200dc001039601f2005c007103500260858039045100060058083000201b4004400b800a0004371804c800301440028021062e000401980490a360d5c01d806103e100060008021014204dc005866700ba1ce439887bb0092001418b810b045200a40124001800a00840b38007003600dc048802b0a36042c0b5836b10361ce403d87bb000211d4014c1cb03e1006e00280070042059c1b08049011e006c01484a50e76015402f83330ece00cc0af82228063020c0374021822600c40024013800a004c03b80808027001404b8007011a01c4009805702ce0084029817d0112010401e81cb0226066c04c809b012a0ecc6f681110ed601ca04ac0211f5a02540f8409b82fa015c0b3819b0042014c1d383ad18d631bc04d8def01ce00fa04dc05702ce0084029817d029237d41478252813336d41d68066812f0234038805702ce05f406d8f3b132e072c08982470232066c020803d012e0a246e081491b75025e0be805702ce01e40cd408d800a020600380710042072c029808103e101c6031802080c3072c03d405780ae02bc009802680af015c009c0130041015e0288083000a001c010838b00c21d043c7805700de00a4050808c804300140108a63015e01c2017c00504be002a010c021012e0012010c083004202640b387c901ea2bc41b58114804302645ea802100aa2bc2010c005000e042c0b5873900421cc40e5802580f6055a010c005004a2f5a00dc02f0036008456d404b8096221204cc0bd018a0014050809789f602f2002c083000a004c5ef40039052000a000c001015502560548002805f0004017408f8002023a018c0010061024e00081268123000412e8002811b000406540898002033a043c001048101fe000812480c7018c001407d83a2000a03dc07d000501d600081c880e700042c8405b8002016a036c00100d901be00083ce80d30004106406780d2000a030c64f0005017e099800280bb01fc0014057828e) (ReplayFast.packedGroup 4 0x40cb80130106002c006811b0002128c013400d815e0002005c001015e0004192800b001a044c0418017059600040cb800b00223e2400e803f002a003c03f80251fea060200ac0170596004400e803f0002065c0058f89001a006400a401d800217bc00487d9051e0f7200cc2110cf605ec01281d70c7d005e000819700160034109810f0226004401f8f89001e00561638407041610d42098046801f004c004818900b601146e28d51029a3772006c0830002065c03a81810049002e0028013000200a41648197039601ec00485ef000e01a40078d988013008c0e58005002600840168aa50002003410981f1015e002c004837109660092005c001004202bc016800d1522005408d83710016009200ac02d010a0002005c29d01fe18fa004c473000a004c000800d0426002c0108077000e1b7c0048a30801b008c0e580230226000400c8123072600741b8800d0c7e0c640f183ae801b000400c801d06e2048c1c9802107e200540328a9105e6005c0b180b5028600340f78100803b020c6b8801c8033020c0108001005600941c9802d00320fc454882a3063e0be40f181df016a20742b14019810600b40008021005600941c9801f1f4e158c6b882110b26006415282fa805b044c011402b8396008e0fd8022803b020c2b18fa706ee)) (q (ReplayFast.packedGroup 3 0xe0008197000a00041c9800b015e0024006801100060c6405a806b001e001c033400f845628b2001c013154a000400580af0012000c00780151ace00f40218dbd00f237ba00ac011075a0002008c0010726004418f808300260014552800f0016000440e80030ac611cc71f40118ed60002006c001001a1dac0018001063e0042006c003000200341d6801180262a94007800b0012359c01e80431b7a3dfc6f7400f802600040578282801b004c0418003010e000400582d1016a166c18c8143053a0dc40578009042219ec116800d001e06bc03381db011602c2007c009009e019a006c0830726089c025855c8017) (ReplayFast.packedGroup 0 0x40cb80030396006a001c0030002065c0124003800600040cb81130035))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25125 : (runProg 6 (evenMask 217) (s25125,get4 s25125 0) p25125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h63 h64 h72 h76 h80 h84 h103 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25125 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3888,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,(R (R Z4868 u72 72) u103 103),Z1042,Z1042⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5872 u63 63) u127 127),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2769,Z7086,Z2769,Z2769⟩⟩,⟨⟨(R u84 Z183 84),Z4318,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1227 u20 20),Z5230,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2128 109),Z6180,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2985,Z7509,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z447 65),Z4540,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5507 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6496,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩,⟨⟨(R Z746 u16 16),(R (R Z4719 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),Z5714,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),Z6797,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4023 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1117,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1117,Z1117⟩,⟨Z1943,Z5994,Z1943,Z1943⟩,⟨Z2797,Z7135,Z2797,Z2797⟩⟩,⟨⟨Z268,Z4388,Z268,Z268⟩,⟨(R u93 Z1287 93),Z5295,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2177 108),Z6247,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3045,Z7638,Z3045,Z3045⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4588 u63 63) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1446,Z5578,Z1446,Z1446⟩,⟨(R u45 Z2339 45),Z6564,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3384⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4763 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u64 Z1624 64),(R (R Z5749 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2586 49),Z6845,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1149,Z5117,Z1149,Z1149⟩,⟨(R u40 Z1984 40),Z6050,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u40 Z2850 40),Z7248,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z309,Z4450,Z309,Z309⟩,⟨Z1336,(R (R Z5430 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u108 Z2222 108),Z6360,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u116 Z3093 116),Z7737,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4638 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1487 93),Z5610,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),Z6704,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3460⟩,⟨⟨Z927,(R Z4811 u72 72),Z927,Z927⟩,⟨Z1712,(R Z5792 u103 103),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2661 84) 116),Z6920,(R u116 (R u84 Z2661 84) 116),(R u116 (R u84 Z2661 84) 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4198,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,(R Z5168 u103 103),Z1199,Z1199⟩,⟨(R u40 Z2044 40),Z6106,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2933 113),Z7348,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,Z4504,Z354,Z354⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6430,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4686,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5682 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),Z6746,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨(R u116 (R u84 Z1019 84) 116),(R Z4835 u72 72),(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1774,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2714 113),Z6996,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1859 108),Z5962,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2774,Z7095,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),(R Z4338 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1232 84),Z5245,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2154,Z6190,Z2154,Z2154⟩,⟨Z2991,Z7517,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z471 12),Z4548,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1417,(R Z5524 u103 103),Z1417,Z1417⟩,⟨(R u109 Z2326 109),Z6518,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u80 Z756 80),(R (R Z4727 u63 63) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1555 29),(R Z5729 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z6809,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4036 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z5058,Z1131,Z1131⟩,⟨Z1960,Z6014,Z1960,Z1960⟩,⟨Z2817,Z7185,Z2817,Z2817⟩⟩,⟨⟨Z282,Z4408,Z282,Z282⟩,⟨Z1304,Z5304,Z1304,Z1304⟩,⟨Z2187,Z6254,Z2187,Z2187⟩,⟨Z3049,Z7648,Z3049,Z3049⟩⟩,⟨⟨(R u12 Z517 12),Z4602,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u84 Z1454 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2360 109),Z6588,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4776 u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),Z5756,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2590 49),Z6853,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,(R (R Z5137 u63 63) u127 127),Z1158,Z1158⟩,⟨(R u40 Z2032 40),Z6058,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u64 (R u40 Z2860 40) 64),Z7263,(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩⟩,⟨⟨Z320,Z4462,Z320,Z320⟩,⟨Z1349,Z5439,Z1349,Z1349⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7760,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z6719,Z2435,Z2435⟩,Z3465⟩,⟨⟨(R Z959 u20 20),(R Z4816 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,(R (R Z5810 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u116 (R u84 Z2667 84) 116),Z6946,(R u116 (R u84 Z2667 84) 116),(R u116 (R u84 Z2667 84) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4212,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1205,(R (R Z5177 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u40 Z2049 40),Z6123,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2956,Z7390,Z2956,Z2956⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4512 u63 63) u127 127),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1377,(R Z5481 u103 103),Z1377,Z1377⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6450,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z692 u16 16),(R (R Z4692 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z6754,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3533⟩,⟨⟨(R u116 (R u84 Z1024 84) 116),(R Z4840 u72 72),(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨Z1791,(R (R Z5852 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2734,Z7029,Z2734,Z2734⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4006 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1096,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1096,Z1096⟩,⟨(R u45 Z1886 45),Z5978,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2780,Z7113,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z4354,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1240 84),Z5274,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2159 u44 44),Z6214,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2996,Z7559,Z2996,Z2996⟩⟩,⟨⟨Z491,Z4556,Z491,Z491⟩,⟨(R u12 Z1425 12),(R (R Z5541 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2331 45),Z6526,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩,⟨⟨Z776,(R (R Z4732 u63 63) u127 127),Z776,Z776⟩,⟨(R u29 Z1567 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6824,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5071,Z1140,Z1140⟩,⟨(R Z1971 u104 104),Z6024,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2836 u103 103),Z7206,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4419 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1321,(R (R Z5309 u63 63) u127 127),Z1321,Z1321⟩,⟨(R Z2211 u44 44),Z6278,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3056,Z7680,Z3056,Z3056⟩⟩,⟨⟨Z524,Z4612,Z524,Z524⟩,⟨(R u29 Z1473 29),Z5595,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),Z6674,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3434⟩,⟨⟨Z883,(R Z4801 u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5772,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6879,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4178,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1177,(R (R Z5147 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u40 Z2036 40),Z6066,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u116 Z2879 116),Z7308,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z340,Z4472,Z340,Z340⟩,⟨Z1356,Z5451,Z1356,Z1356⟩,⟨(R u108 Z2271 108),Z6402,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 Z3169 64),Z7794,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4660,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5651 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2491 49),Z6726,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3491⟩,⟨⟨(R u84 Z968 84),(R Z4823 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1756,(R Z5818 u103 103),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2672 84) 116),Z6956,(R u116 (R u84 Z2672 84) 116),(R u116 (R u84 Z2672 84) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4244,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1215,(R (R Z5189 u63 63) u127 127),Z1215,Z1215⟩,⟨(R u40 Z2054 40),Z6130,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2965,Z7490,Z2965,Z2965⟩⟩,⟨⟨(R u40 Z369 40),Z4526,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1393,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1393,Z1393⟩,⟨(R u45 Z2304 45),Z6460,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 Z3284 64)⟩,⟨⟨Z696,Z4703,Z696,Z696⟩,⟨(R u93 Z1527 93),Z5700,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6766,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3545⟩,⟨⟨(R u116 (R u84 Z1028 84) 116),(R (R Z4851 u72 72) u103 103),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨Z1815,Z5864,Z1815,Z1815⟩,⟨Z2754,Z7054,Z2754,Z2754⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4014 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1108,Z1108⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨Z2784,Z7124,Z2784,Z2784⟩⟩,⟨⟨Z261,Z4362,Z261,Z261⟩,⟨Z1254,Z5283,Z1254,Z1254⟩,⟨(R u108 Z2165 108),Z6238,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3009,Z7603,Z3009,Z3009⟩⟩,⟨⟨(R Z507 u76 76),Z4566,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1440,Z5555,Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z6550,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3373⟩,⟨⟨(R u80 Z819 80),(R Z4758 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1590 93),Z5745,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z6835,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,(R (R Z5101 u63 63) u127 127),Z1145,Z1145⟩,⟨Z1975,Z6036,Z1975,Z1975⟩,⟨Z2840,Z7238,Z2840,Z2840⟩⟩,⟨⟨Z298,Z4430,Z298,Z298⟩,⟨Z1328,Z5419,Z1328,Z1328⟩,⟨(R u108 Z2217 108),Z6350,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3081 108),Z7701,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z556,(R (R Z4620 u63 63) u127 127),Z556,Z556⟩,⟨(R u29 Z1483 29),Z5603,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2384 45),Z6682,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3454⟩,⟨⟨Z908,(R (R Z4805 u72 72) u103 103),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5782 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),Z6903,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4186 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,(R (R Z5156 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u40 Z2040 40),Z6090,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2916,Z7323,Z2916,Z2916⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4494,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,Z5462,Z1360,Z1360⟩,⟨(R u108 Z2279 108),Z6410,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z618,(R (R Z4670 u63 63) u127 127),Z618,Z618⟩,⟨(R u93 Z1499 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2497 49),Z6737,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3500⟩,⟨⟨Z988,(R Z4827 u72 72),Z988,Z988⟩,⟨Z1762,(R Z5829 u103 103),Z1762,Z1762⟩,⟨Z2681,Z6979,Z2681,Z2681⟩,Z3816⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4251 u63 63) u127 127),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1222 u20 20),Z5218,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2978,Z7502,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),Z4532,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,Z5500,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6482,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3318⟩,⟨⟨Z715,Z4710,Z715,Z715⟩,⟨(R u93 Z1531 93),(R (R Z5706 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z6774,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3564⟩,⟨⟨(R u116 (R u84 Z1033 84) 116),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨(R u40 Z1825 40),(R (R Z5868 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2762,Z7082,Z2762,Z2762⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3980 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R Z4871 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1853 108),Z5935,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2771,Z7091,Z2771,Z2771⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4330,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1228 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2133,Z6182,Z2133,Z2133⟩,⟨Z2988,Z7510,Z2988,Z2988⟩⟩,⟨⟨Z455,Z4542,Z455,Z455⟩,⟨Z1413,(R (R Z5508 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6498,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3333⟩,⟨⟨(R Z747 u16 16),(R (R Z4720 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z5715,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2529 49),Z6801,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3589⟩⟩,⟨⟨⟨Z35,(R Z4030 u72 72),Z35,Z35⟩,⟨Z1119,(R Z4901 u72 72),Z1119,Z1119⟩,⟨Z1949,Z5996,Z1949,Z1949⟩,⟨Z2810,Z7143,Z2810,Z2810⟩⟩,⟨⟨Z269,(R Z4390 u103 103),Z269,Z269⟩,⟨(R u93 Z1292 93),Z5296,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2178 108),Z6248,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3046 u127 127),Z7640,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z512,(R Z4592 u103 103),Z512,Z512⟩,⟨(R u84 Z1448 84),Z5579,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2357 109),Z6582,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3385⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1627 u16 16),Z5750,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2587 49),Z6846,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4150,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1153,Z5118,Z1153,Z1153⟩,⟨(R u40 Z1987 40),Z6054,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u64 (R u40 Z2854 40) 64),Z7252,(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩⟩,⟨⟨Z310,Z4456,Z310,Z310⟩,⟨Z1337,Z5432,Z1337,Z1337⟩,⟨(R u108 Z2223 108),Z6362,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3094 108),Z7738,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4640 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6713,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3462⟩,⟨⟨Z934,(R (R (R Z4812 u63 63) u72 72) u127 127),Z934,Z934⟩,⟨Z1723,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2663 84) 116),Z6921,(R u116 (R u84 Z2663 84) 116),(R u116 (R u84 Z2663 84) 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4202,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1201,Z1201⟩,⟨(R u40 Z2045 40),Z6114,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2934 113),Z7351,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z356,Z4506,Z356,Z356⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6434,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4687,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5684 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z6750,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3527⟩,⟨⟨(R u84 Z1021 84),(R Z4836 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1787,(R (R Z5846 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u113 Z2719 113),Z7004,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u116 Z1860 116),Z5966,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2775,Z7107,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),(R Z4340 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1234 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨Z2993,Z7534,Z2993,Z2993⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4550 u63 63) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1419 12),Z5526,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2328 109),Z6520,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩,⟨⟨(R u80 Z757 80),(R (R Z4728 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6818,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4038 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z5060,Z1133,Z1133⟩,⟨Z1967,Z6016,Z1967,Z1967⟩,⟨Z2820,Z7186,Z2820,Z2820⟩⟩,⟨⟨Z291,Z4412,Z291,Z291⟩,⟨Z1307,Z5305,Z1307,Z1307⟩,⟨Z2189,Z6256,Z2189,Z2189⟩,⟨(R Z3050 u127 127),Z7655,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u12 Z518 12),Z4603,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u84 Z1457 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2361 109),Z6590,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4781 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1646 80),(R (R Z5760 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2591 49),Z6854,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩⟩,⟨⟨⟨Z87,Z4166,Z87,Z87⟩,⟨Z1167,Z5144,Z1167,Z1167⟩,⟨(R u40 Z2033 40),Z6059,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u116 Z2867 116),Z7285,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z321,(R (R Z4466 u63 63) u127 127),Z321,Z321⟩,⟨Z1353,Z5441,Z1353,Z1353⟩,⟨Z2241,Z6384,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7761,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1492 93),Z5644,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6720,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3467⟩,⟨⟨(R Z960 u20 20),(R Z4817 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,(R (R Z5813 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u116 (R u84 Z2669 84) 116),Z6947,(R u116 (R u84 Z2669 84) 116),(R u116 (R u84 Z2669 84) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4226,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1209,Z5184,Z1209,Z1209⟩,⟨(R u40 Z2050 40),Z6126,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2958,Z7393,Z2958,Z2958⟩⟩,⟨⟨(R u40 Z363 40),Z4516,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1380,(R Z5483 u103 103),Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z6452,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 Z3281 64)⟩,⟨⟨(R Z693 u16 16),Z4694,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),Z6755,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3536⟩,⟨⟨(R u116 (R u84 Z1025 84) 116),(R (R Z4841 u72 72) u103 103),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨(R Z1812 u103 103),(R (R Z5856 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2748,Z7039,Z2748,Z2748⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4008 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z4886 u72 72),Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z5980,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2781,Z7116,Z2781,Z2781⟩⟩,⟨⟨Z244,Z4356,Z244,Z244⟩,⟨Z1242,(R (R Z5276 u63 63) u127 127),Z1242,Z1242⟩,⟨Z2161,Z6218,Z2161,Z2161⟩,⟨Z2997,Z7567,Z2997,Z2997⟩⟩,⟨⟨Z502,(R Z4558 u103 103),Z502,Z502⟩,⟨Z1426,Z5542,Z1426,Z1426⟩,⟨(R u45 Z2332 45),Z6528,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3365⟩,⟨⟨(R u80 Z806 80),(R Z4751 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1580 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6829,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R (R Z5072 u63 63) u127 127),Z1142,Z1142⟩,⟨(R Z1972 u104 104),Z6030,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7212,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4420 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1322,Z5310,Z1322,Z1322⟩,⟨(R Z2212 u44 44),Z6280,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 Z3059 64),Z7688,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z528,Z4616,Z528,Z528⟩,⟨(R u29 Z1474 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2365 109),Z6676,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3437⟩,⟨⟨(R Z904 u20 20),(R Z4802 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5773 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6887,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4182,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1184,Z5148,Z1184,Z1184⟩,⟨(R u40 Z2037 40),Z6082,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2890 u104 104) u128 128),Z7309,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z343,Z4474,Z343,Z343⟩,⟨Z1357,(R (R Z5453 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u108 Z2273 108),Z6404,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3183,Z7844,Z3183,Z3183⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4662,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),Z6729,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3495⟩,⟨⟨(R u84 Z969 84),(R Z4824 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1759,(R Z5819 u103 103),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2673 84) 116),Z6960,(R u116 (R u84 Z2673 84) 116),(R u116 (R u84 Z2673 84) 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4246,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1216,(R (R Z5191 u63 63) u127 127),Z1216,Z1216⟩,⟨(R u40 Z2056 40),Z6134,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2968,Z7491,Z2968,Z2968⟩⟩,⟨⟨(R u40 Z372 40),Z4527,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1396,(R (R Z5493 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z6474,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (R Z3286 u63 63) 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z4706 u63 63) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z6767,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3546⟩,⟨⟨(R u116 (R u84 Z1030 84) 116),(R Z4854 u72 72),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1818,(R (R Z5865 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2757,Z7056,Z2757,Z2757⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4016 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,(R Z4895 u72 72),Z1111,Z1111⟩,⟨(R u40 Z1936 40),Z5988,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2785,Z7128,Z2785,Z2785⟩⟩,⟨⟨Z262,(R (R Z4366 u63 63) u127 127),Z262,Z262⟩,⟨(R u29 Z1255 29),(R Z5287 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,Z6242,Z2171,Z2171⟩,⟨(R Z3025 u63 63),Z7625,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z508 u76 76),Z4574,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u84 Z1441 84),(R Z5561 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2336 45),Z6552,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4759 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z6837,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5105,Z1146,Z1146⟩,⟨(R Z1976 u104 104),Z6038,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2844,Z7239,Z2844,Z2844⟩⟩,⟨⟨(R Z299 u72 72),Z4436,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1329,Z5422,Z1329,Z1329⟩,⟨(R u108 Z2218 108),Z6354,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u116 (R u108 Z3086 108) 116),Z7703,(R u116 (R u108 Z3086 108) 116),(R u116 (R u108 Z3086 108) 116)⟩⟩,⟨⟨Z557,(R Z4623 u103 103),Z557,Z557⟩,⟨(R u93 Z1484 93),Z5605,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6683,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3455⟩,⟨⟨(R u84 Z920 84),(R Z4806 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5785 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),Z6905,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4187 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,(R Z5157 u103 103),Z1196,Z1196⟩,⟨(R u40 Z2041 40),Z6094,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u113 Z2921 113),Z7332,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4496,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1362,(R (R Z5463 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u108 Z2280 108),Z6412,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4671 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R (R Z5671 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u49 Z2502 49),Z6738,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3501⟩,⟨⟨(R u84 Z1016 84),(R Z4829 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1763,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2682 49),Z6982,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4252 u63 63) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1223 u20 20),Z5220,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,Z7503,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),Z4534,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5501,Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6486,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3319⟩,⟨⟨Z722,Z4712,Z722,Z722⟩,⟨(R u93 Z1532 93),(R (R Z5707 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),Z6777,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3566⟩,⟨⟨(R u116 (R u84 Z1034 84) 116),(R Z4859 u72 72),(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨(R u40 Z1831 40),Z5869,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2763,Z7083,Z2763,Z2763⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R Z4872 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u116 Z1854 116),Z5954,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2772,Z7092,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z195 1),Z4334,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1229,Z5240,Z1229,Z1229⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨Z2989,Z7512,Z2989,Z2989⟩⟩,⟨⟨Z459,Z4546,Z459,Z459⟩,⟨Z1414,(R (R Z5520 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6500,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3337⟩,⟨⟨(R Z748 u16 16),Z4722,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R (R Z5716 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z6806,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4031 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1124,Z1124⟩,⟨Z1956,Z6010,Z1956,Z1956⟩,⟨(R Z2811 u63 63),Z7165,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z270,(R Z4392 u103 103),Z270,Z270⟩,⟨(R u93 Z1293 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z6250,Z2180,Z2180⟩,⟨(R Z3047 u127 127),Z7641,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u12 Z513 12),Z4594,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u84 Z1450 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2358 109),Z6584,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4769 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1638 80),(R (R Z5751 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,(R (R Z5126 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1996,Z6056,Z1996,Z1996⟩,⟨(R u64 Z2855 64),Z7254,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z314,Z4458,Z314,Z314⟩,⟨Z1345,Z5434,Z1345,Z1345⟩,⟨(R u108 Z2224 108),Z6366,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7739,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4642 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z5618,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6714,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3463⟩,⟨⟨Z936,(R Z4814 u72 72),Z936,Z936⟩,⟨Z1734,Z5797,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2664 84) 116),Z6927,(R u116 (R u84 Z2664 84) 116),(R u116 (R u84 Z2664 84) 116)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4206,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,Z5173,Z1203,Z1203⟩,⟨(R u40 Z2046 40),Z6118,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2942,Z7357,Z2942,Z2942⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4510 u63 63) u127 127),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1374,Z5478,Z1374,Z1374⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6440,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4688,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),Z6751,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3528⟩,⟨⟨(R u116 (R u84 Z1022 84) 116),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1788,(R (R Z5849 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2720 113),Z7006,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3994 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1091,(R (R Z4880 u72 72) u103 103),Z1091,Z1091⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5968,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2776,Z7108,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z227 65),Z4342,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,(R (R Z5257 u63 63) u127 127),Z1236,Z1236⟩,⟨(R Z2157 u44 44),Z6194,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2994,Z7535,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4551 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1420,(R (R Z5531 u63 63) u127 127),Z1420,Z1420⟩,⟨Z2329,Z6522,Z2329,Z2329⟩,Z3353⟩,⟨⟨(R u80 Z759 80),(R (R Z4730 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1564 29),Z5734,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6819,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4040 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,Z5064,Z1134,Z1134⟩,⟨Z1968,Z6018,Z1968,Z1968⟩,⟨(R (R Z2834 u103 103) u127 127),Z7202,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z292,Z4416,Z292,Z292⟩,⟨Z1309,(R (R Z5306 u63 63) u127 127),Z1309,Z1309⟩,⟨Z2204,Z6260,Z2204,Z2204⟩,⟨Z3052,Z7656,Z3052,Z3052⟩⟩,⟨⟨(R u12 Z519 12),Z4606,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1462 u76 76),Z5587,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2362 109),Z6594,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1649 80),(R Z5763 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6875,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3675⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,⟨Z1169,Z5145,Z1169,Z1169⟩,⟨(R u40 Z2034 40),Z6062,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2870,Z7290,Z2870,Z2870⟩⟩,⟨⟨Z323,(R (R Z4467 u63 63) u127 127),Z323,Z323⟩,⟨Z1354,(R (R Z5442 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u108 Z2269 108),Z6386,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7789,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z573 12),Z4650,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1493 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6721,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3488⟩,⟨⟨Z962,(R (R Z4818 u72 72) u103 103),Z962,Z962⟩,⟨Z1751,(R (R Z5815 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u116 (R u84 Z2670 84) 116),Z6948,(R u116 (R u84 Z2670 84) 116),(R u116 (R u84 Z2670 84) 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4240,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1210,Z5185,Z1210,Z1210⟩,⟨(R u40 Z2051 40),Z6127,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2959,Z7395,Z2959,Z2959⟩⟩,⟨⟨Z365,Z4520,Z365,Z365⟩,⟨Z1383,(R Z5484 u103 103),Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z6454,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 Z3282 64)⟩,⟨⟨(R Z694 u16 16),Z4698,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5698,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),Z6759,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩,⟨⟨(R u84 Z1026 84),(R Z4846 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1813 u103 103),(R (R Z5859 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2749,Z7041,Z2749,Z2749⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4010 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R Z4887 u72 72),Z1106,Z1106⟩,⟨(R u109 Z1906 109),Z5982,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2782,Z7119,Z2782,Z2782⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R u84 Z1245 84),Z5280,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2162 u44 44),Z6224,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2998,Z7576,Z2998,Z2998⟩⟩,⟨⟨Z504,(R Z4560 u103 103),Z504,Z504⟩,⟨(R u12 Z1429 12),(R (R Z5550 u63 63) u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2333 45),Z6534,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3366⟩,⟨⟨(R u80 Z807 80),(R Z4753 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1581 93),Z5743,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z6830,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,Z5093,Z1143,Z1143⟩,⟨(R Z1973 u104 104),Z6034,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7227,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z296 u72 72),Z4422,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1323,(R (R Z5311 u63 63) u127 127),Z1323,Z1323⟩,⟨(R Z2213 u44 44),Z6286,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u64 Z3065 64),Z7692,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z531,(R (R Z4618 u63 63) u127 127),Z531,Z531⟩,⟨(R u29 Z1476 29),Z5599,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,Z6678,Z2382,Z2382⟩,Z3451⟩,⟨⟨(R Z906 u20 20),(R Z4803 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5777,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),Z6889,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4183,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,(R Z5149 u103 103),Z1190,Z1190⟩,⟨(R u40 Z2038 40),Z6084,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2893,Z7311,Z2893,Z2893⟩⟩,⟨⟨(R Z347 u72 72),(R Z4482 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1358,(R Z5456 u103 103),Z1358,Z1358⟩,⟨(R u108 Z2274 108),Z6406,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3205 u128 128),Z7846,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4666,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R Z5655 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z6732,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3496⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1760,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2674 84) 116),Z6971,(R u116 (R u84 Z2674 84) 116),(R u116 (R u84 Z2674 84) 116)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4248,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1217,(R (R Z5192 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u45 Z2084 45),Z6136,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2972,Z7492,Z2972,Z2972⟩⟩,⟨⟨(R Z374 u16 16),Z4530,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1406,(R (R Z5498 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6476,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R Z3288 u63 63) 64)⟩,⟨⟨(R u80 Z709 80),(R (R Z4707 u63 63) u127 127),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1529 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),Z6769,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3547⟩,⟨⟨(R u116 (R u84 Z1031 84) 116),(R Z4855 u72 72),(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨(R u40 Z1819 40),Z5866,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2758,Z7057,Z2758,Z2758⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4020 u72 72) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1114,Z1114⟩,⟨(R u40 Z1937 40),Z5990,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2786,Z7132,Z2786,Z2786⟩⟩,⟨⟨Z263,(R (R Z4367 u63 63) u127 127),Z263,Z263⟩,⟨(R u93 Z1281 93),(R Z5288 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2174 108),Z6244,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3035,Z7633,Z3035,Z3035⟩⟩,⟨⟨(R Z509 u76 76),Z4584,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1443,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1443,Z1443⟩,⟨(R u45 Z2337 45),Z6554,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3380⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4760 u72 72) u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z5747,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),Z6839,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,Z5110,Z1147,Z1147⟩,⟨(R u40 Z1978 40),Z6046,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u64 (R u40 Z2848 40) 64),Z7243,(R u64 (R u40 Z2848 40) 64),(R u64 (R u40 Z2848 40) 64)⟩⟩,⟨⟨Z300,Z4442,Z300,Z300⟩,⟨Z1330,(R Z5423 u103 103),Z1330,Z1330⟩,⟨(R u108 Z2219 108),Z6356,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u116 Z3087 116),Z7725,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4627 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),Z5606,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),Z6684,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3456⟩,⟨⟨(R u84 Z921 84),(R Z4809 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5787 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),Z6906,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4194,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,Z5158,Z1197,Z1197⟩,⟨(R u40 Z2042 40),Z6102,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2927 113),Z7341,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4500,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1365,(R Z5465 u103 103),Z1365,Z1365⟩,⟨(R u108 Z2282 108),Z6414,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3209⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4679,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5675,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z6739,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3503⟩,⟨⟨(R u84 Z1017 84),(R (R Z4830 u72 72) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z6987,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4314,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1224 u20 20),(R (R Z5221 u63 63) u127 127),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 Z2121 109),Z6170,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2982,Z7507,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4535,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5502 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6488,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3320⟩,⟨⟨Z724,Z4714,Z724,Z724⟩,⟨(R u93 Z1533 93),(R Z5709 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6794,Z2522,Z2522⟩,Z3569⟩,⟨⟨(R u116 (R u84 Z1035 84) 116),(R (R Z4860 u72 72) u103 103),(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨(R u116 Z1847 116),(R (R Z5870 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2764,Z7084,Z2764,Z2764⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z4874 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5958,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2773,Z7093,Z2773,Z2773⟩⟩,⟨⟨Z218,Z4336,Z218,Z218⟩,⟨Z1231,Z5244,Z1231,Z1231⟩,⟨Z2145,Z6186,Z2145,Z2145⟩,⟨Z2990,Z7513,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z460 12),Z4547,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1416 12),Z5522,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z6514,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3341⟩,⟨⟨(R u80 Z755 80),(R (R Z4726 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1554 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z6808,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4034 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1125,Z1125⟩,⟨Z1957,Z6012,Z1957,Z1957⟩,⟨(R Z2812 u63 63),Z7183,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z273,Z4402,Z273,Z273⟩,⟨(R u93 Z1299 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z6252,Z2182,Z2182⟩,⟨(R Z3048 u127 127),Z7643,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u12 Z515 12),Z4599,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1452,(R (R Z5583 u63 63) u127 127),Z1452,Z1452⟩,⟨(R u109 Z2359 109),Z6586,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4775 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1640 80),(R (R Z5752 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2589 49),Z6852,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4162,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,Z5135,Z1155,Z1155⟩,⟨(R u40 Z2031 40),Z6057,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u40 Z2856 40),Z7260,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z315,Z4460,Z315,Z315⟩,⟨Z1348,Z5436,Z1348,Z1348⟩,⟨(R u108 Z2225 108),Z6368,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7759,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z564,(R Z4644 u103 103),Z564,Z564⟩,⟨(R u93 Z1490 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z6717,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3464⟩,⟨⟨(R Z957 u20 20),(R Z4815 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,Z5808,Z1735,Z1735⟩,⟨(R u116 Z2665 116),Z6930,(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1204,Z5174,Z1204,Z1204⟩,⟨(R u40 Z2048 40),Z6122,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2946,Z7368,Z2946,Z2946⟩⟩,⟨⟨Z359,(R (R Z4511 u63 63) u127 127),Z359,Z359⟩,⟨Z1375,(R (R Z5480 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6444,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,(R u64 Z3279 64)⟩,⟨⟨Z671,(R (R Z4691 u63 63) u127 127),Z671,Z671⟩,⟨(R u29 Z1506 29),Z5688,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),Z6753,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩,⟨⟨(R u84 Z1023 84),(R Z4838 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1789,(R (R Z5851 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2731,Z7007,Z2731,Z2731⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3998 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z4881 u72 72) u103 103),Z1095,Z1095⟩,⟨(R u45 Z1873 45),Z5974,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2777,Z7109,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z4350,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1238 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2158 u44 44),Z6198,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2995,Z7537,Z2995,Z2995⟩⟩,⟨⟨Z478,(R (R Z4552 u63 63) u127 127),Z478,Z478⟩,⟨(R u12 Z1423 12),Z5539,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2330 45),Z6524,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩,⟨⟨Z768,(R (R Z4731 u63 63) u127 127),Z768,Z768⟩,⟨(R u29 Z1565 29),Z5736,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6820,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,Z5069,Z1135,Z1135⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R Z2835 u127 127),Z7203,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z293,(R (R Z4418 u63 63) u127 127),Z293,Z293⟩,⟨Z1315,Z5308,Z1315,Z1315⟩,⟨Z2209,Z6274,Z2209,Z2209⟩,⟨(R u64 Z3053 64),Z7658,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4608,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5589,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6596,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4799 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u128 128),(R (R (R Z5767 u63 63) u103 103) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6876,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4171,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,Z5146,Z1172,Z1172⟩,⟨(R u40 Z2035 40),Z6064,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u116 Z2873 116),Z7307,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z325,Z4470,Z325,Z325⟩,⟨Z1355,Z5449,Z1355,Z1355⟩,⟨(R u108 Z2270 108),Z6392,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3158,Z7792,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z579 12),Z4651,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1494 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z6722,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨(R u84 Z967 84),(R Z4822 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1755,(R (R Z5816 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u116 Z2671 116),Z6950,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4242,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1211,(R (R Z5186 u63 63) u127 127),Z1211,Z1211⟩,⟨(R u40 Z2053 40),Z6128,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2962,Z7489,Z2962,Z2962⟩⟩,⟨⟨(R u40 Z366 40),(R Z4524 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1392,(R Z5485 u103 103),Z1392,Z1392⟩,⟨(R u45 Z2302 45),Z6458,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z695 u16 16),Z4700,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),Z5699,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),Z6762,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3542⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1814 u103 103),Z5863,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2750,Z7042,Z2750,Z2750⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4013 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1107,Z1107⟩,⟨(R Z1920 u103 103),Z5984,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2783,Z7123,Z2783,Z2783⟩⟩,⟨⟨Z256,Z4360,Z256,Z256⟩,⟨(R Z1251 u72 72),Z5281,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2164 108),Z6228,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2999,Z7592,Z2999,Z2999⟩⟩,⟨⟨(R Z506 u76 76),Z4562,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1432 12),Z5554,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2334 45),Z6536,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3372⟩,⟨⟨(R u80 Z813 80),(R Z4755 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1582 93),Z5744,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),Z6834,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,Z5100,Z1144,Z1144⟩,⟨(R Z1974 u104 104),Z6035,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7235,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u72 72),Z4426,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1327,(R (R Z5312 u63 63) u127 127),Z1327,Z1327⟩,⟨(R Z2214 u44 44),Z6288,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u116 Z3080 116),Z7700,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z551,(R (R Z4619 u63 63) u127 127),Z551,Z551⟩,⟨(R u29 Z1477 29),(R Z5600 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6681,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3452⟩,⟨⟨(R Z907 u20 20),(R Z4804 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5778 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),Z6890,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4184,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z5150,Z1193,Z1193⟩,⟨(R u40 Z2039 40),Z6086,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2908 49),Z7320,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4490,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,Z5460,Z1359,Z1359⟩,⟨(R u108 Z2276 108),Z6408,(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4667,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5660,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2495 49),Z6736,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3498⟩,⟨⟨(R u84 Z971 84),(R Z4826 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1761,Z1761⟩,⟨(R u116 Z2675 116),Z6973,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3813⟩⟩,⟨⟨⟨Z141,(R (R Z4250 u63 63) u127 127),Z141,Z141⟩,⟨Z1221,Z5213,Z1221,Z1221⟩,⟨(R u109 Z2110 109),Z6150,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2973,Z7501,Z2973,Z2973⟩⟩,⟨⟨Z406,Z4531,Z406,Z406⟩,⟨Z1407,Z5499,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6478,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩,⟨⟨(R u80 Z711 80),(R (R Z4708 u63 63) u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1530 93),Z5705,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),Z6770,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3550⟩,⟨⟨(R u84 Z1032 84),(R Z4856 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1822,(R (R Z5867 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2760,Z7066,Z2760,Z2760⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1116,(R Z4899 u72 72),Z1116,Z1116⟩,⟨(R u40 Z1940 40),Z5992,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2787,Z7133,Z2787,Z2787⟩⟩,⟨⟨Z267,Z4386,Z267,Z267⟩,⟨(R u93 Z1286 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2176 108),Z6246,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3041,Z7634,Z3041,Z3041⟩⟩,⟨⟨Z510,(R (R Z4587 u63 63) u127 127),Z510,Z510⟩,⟨(R u84 Z1444 84),Z5577,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2338 45),Z6562,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3382⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4761 u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1606,Z5748,Z1606,Z1606⟩,⟨Z2575,Z6843,Z2575,Z2575⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z5116,Z1148,Z1148⟩,⟨(R u40 Z1983 40),Z6048,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u64 Z2849 64),Z7245,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z308,Z4446,Z308,Z308⟩,⟨Z1333,Z5426,Z1333,Z1333⟩,⟨(R u108 Z2220 108),Z6358,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7736,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4636 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6696,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3458⟩,⟨⟨(R u84 Z923 84),(R Z4810 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5788 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2659 116),Z6913,(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4196,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1198,Z5160,Z1198,Z1198⟩,⟨(R u40 Z2043 40),Z6103,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2928 113),Z7344,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4502,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1368,(R (R Z5472 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u108 Z2285 108),Z6416,(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4683,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6743,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨(R u84 Z1018 84),(R Z4831 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1770,(R (R (R Z5836 u63 63) u103 103) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2713 113),Z6990,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3821⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4316,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1226 u20 20),(R Z5227 u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2122 109),Z6178,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2984,Z7508,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z446 65),Z4538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R (R Z5505 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6494,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩,⟨⟨(R Z745 u16 16),(R (R Z4718 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),Z5713,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),Z6796,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3574⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1848,(R (R Z5871 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2768,Z7085,Z2768,Z2768⟩,Z3887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25125 ok25125)
