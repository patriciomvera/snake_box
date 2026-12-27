import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s29816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 82473304375316) (lf 57349)) (node (lf 122606218043535) (lf 918839888039215168) (lf 122606218043535) (lf 122606218043535)) (node (lf 680003) (lf 774706002158518302) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1130533258238197772) (lf 1925351) (lf 1925351))) (node (node (lf 40133852209159) (lf 3162467) (lf 8781541974282720559126) (lf 40133852209159)) (node (lf 59926403915789) (lf 1080981565829988419) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 105564659515436) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 16510050422) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 864780748853870616) (lf 130857722298476) (lf 44531361898505)) (node (lf 64325255864341) (lf 9371900831738748370960) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 8265006135112823734324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679221) (lf 7305550239107557474312) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985504407) (lf 10603749406) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834534455200006170) (lf 123155503644696) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 9372026958916594040896) (lf 1810643) (lf 1810643)) (node (lf 925793) (lf 9076842994153359736840) (lf 925793) (lf 925793)))) (node (node (node (lf 1335435) (lf 3359035) (lf 135249863294996) (lf 1335435)) (node (lf 12148121765) (lf 1080969474624847936) (lf 12148121765) (lf 12148121765)) (node (lf 12027736542807803314182) (lf 7527091324072197799966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 828747553519894548) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3252619) (lf 134151425392676) (lf 11476770955)) (node (lf 61026049810471) (lf 8855121781696298680336) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 7896161321232462676012) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 1130511270958104632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675923) (lf 1080953530968047640) (lf 7969885253729721565240) (lf 1543675923)) (node (lf 31339772698647) (lf 711652308840333336) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 8855446060660679245876) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783987) (lf 7969669054559328321544) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301653) (lf 918841537910636588) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150015983770) (lf 9371657643955939688476) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794717) (lf 8855392030659290234956) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 134149814779916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 7969930269934786052116) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 139646433034307) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 963857187447832606) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 828747553654112278) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720901) (lf 734172510832263184) (lf 127555697705016) (lf 86321394720901)) (node (lf 1581231) (lf 6641602564839673528336) (lf 1581231) (lf 1581231)) (node (lf 7718232147) (lf 9371765740242601426990) (lf 7718232147) (lf 7718232147)) (node (lf 140203773452463) (lf 1130534361507938372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235091) (lf 878307490923020316) (lf 8707836088069808390212) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 8855220865286147522584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 8855355989767643299894) (lf 1777753) (lf 1777753)) (node (lf 16577798361) (lf 135249057988616) (lf 16577798361) (lf 16577798361))) (node (node (lf 119307280507017) (lf 1008901980485607470) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 7527082315773431414812) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 8265105231896812109908) (lf 6510338079) (lf 6510338079)) (node (lf 3375385) (lf 82472901722126) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 127553416003606) (lf 4764852231)) (node (lf 15637880969) (lf 15033720928) (lf 15637880969) (lf 15637880969)) (node (lf 15772246155) (lf 9371909846634584522782) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 16845832248) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 963849490866397200) (lf 129755660517446) (lf 25840603750411)) (node (lf 7717953587) (lf 105562780467216) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726246480931749908) (lf 139649654702126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 1130534363923857512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957683957892) (lf 1144000075715338268) (lf 9076843033735778336848) (lf 7822230220957683957892)) (node (lf 1515703) (lf 7896071238244798824472) (lf 1515703) (lf 1515703)) (node (lf 123709622509721) (lf 1144019866924679232) (lf 123709622509721) (lf 123709622509721)) (node (lf 958573) (lf 7674737322161552801800) (lf 958573) (lf 958573))) (node (node (lf 1286173) (lf 1080962877555081268) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 112160655638556) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 1130512367248523272) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227941) (lf 8707610878401625505806) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 9002686729286012026900) (lf 548871)) (node (lf 999903581552459918) (lf 12885450816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 9371720695450234617886) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 9529679886) (lf 1990891) (lf 1990891))) (node (node (lf 79791760533807327459983364) (lf 3260777) (lf 8560262110191096102934) (lf 79791760533807327459983364)) (node (lf 11068532865973856059404) (lf 1144037461594194016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 8855301941074556616748) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 828752501791981604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851336) (lf 83567716098072) (lf 135256305746036) (lf 1225023080250851336)) (node (lf 103916265447573) (lf 6346382606463792283672) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 954862082686779444) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662549) (lf 81372987424776) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782161559) (lf 963857187447791646) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548443) (lf 8855392002071987912728) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 15033172040) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 81373255860236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7674674278363839266836) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 112155286896707) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457193447558) (lf 9371765731446508404766) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906709733) (lf 1130517865612050452) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 108862791794726) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 7084252365015470014480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750363153) (lf 8855446056262632734764) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218402152620) (lf 1130522266074546232) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 1143997876692082712) (lf 9002947957855609290808) (lf 12013723795)) (node (lf 65424633159703) (lf 9371657641756916432920) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 105565330604086) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 9076473698983914684424) (lf 17114783959) (lf 17114783959))) (node (node (lf 48932092846103) (lf 1008900885470511148) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 7895981168451274506268) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 9371954907919625748556) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 8560172032700990390284) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 8560262109091584475156) (lf 10000375941)) (node (lf 1368201) (lf 954875282128011340) (lf 1368201) (lf 1368201)) (node (lf 57730333745221) (lf 8855355976573503766558) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 1130517865746268182) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 774698305241579536) (lf 135252279214136) (lf 95118293049477)) (node (lf 1581229) (lf 6641611572038928285712) (lf 1581229) (lf 1581229)) (node (lf 14295916691) (lf 8855301942174068244526) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788341934) (lf 1130531063107223622) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339658901) (lf 10940022812) (lf 8707800060372300988486) (lf 99516339658901)) (node (lf 31339772813337) (lf 7896017195049270280216) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 139650191573046) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443580601) (lf 7969741112153366380552) (lf 16443580601) (lf 16443580601))) (node (node (lf 972861642219094152) (lf 819754099167117364) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 7084369465202851627036) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 8855446079352376918102) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 91268994875406) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 135249997512726) (lf 9597689991)) (node (lf 3154468875) (lf 16107044931) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162629) (lf 95669054717996) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551800420) (lf 13288128539) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 96217938927759) (lf 1144003925214478352) (lf 127557308317776) (lf 96217938927759)) (node (lf 16308936883) (lf 9664266256) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 9371909855430677545006) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177961) (lf 1130537662727225452) (lf 16175177961) (lf 16175177961))) (node (node (lf 30238247673875) (lf 810737553727979550) (lf 9003074085033454960744) (lf 30238247673875)) (node (lf 12953526453) (lf 10201137176) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 123158187999296) (lf 14564368537) (lf 14564368537)) (node (lf 8523800687) (lf 9076689871766028861448) (lf 8523800687) (lf 8523800687))) (node (node (lf 85837127663780156267462668) (lf 100060390514742) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 9371864809538799108124) (lf 17114325175) (lf 17114325175)) (node (lf 123709958062288) (lf 1130533257969762312) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162407) (lf 8560172033800502018062) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 107762072190996) (lf 1204357)) (node (lf 1351843) (lf 954868679756505152) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 8264925058224903012382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 1130531059349127182) (lf 1597603) (lf 1597603))) (node (node (lf 9740205143287027277828) (lf 3162479) (lf 8781695096670051434518) (lf 9740205143287027277828)) (node (lf 11611234445) (lf 5756068777307456864272) (lf 11611234445) (lf 11611234445)) (node (lf 8707800064226900869260) (lf 7822338316140471222316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 1130512369261789222) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956873) (lf 918841536568459288) (lf 8707836071577133973542) (lf 9731956873)) (node (lf 9002857885867424759972) (lf 702645109585575960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 117659824472116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443416757) (lf 8559955857719852957704) (lf 16443416757) (lf 16443416757))) (node (node (lf 6715326495144419672198) (lf 1144003926154002462) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564827) (lf 9371954879332323426328) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1080980466318344264) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 101164465455116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 7305793440084505690132) (lf 2483101701)) (node (lf 56628540203047) (lf 116559171977288) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 7822284265248361283614) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1130534358286712852) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740152582149) (lf 3416479) (lf 129753513033766) (lf 24740152582149)) (node (lf 11745419407) (lf 9371648630159615164432) (lf 11745419407) (lf 11745419407)) (node (lf 123709085556881) (lf 8264952088618760306734) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080994217999302828) (lf 1098979474550980664) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29139004465171) (lf 774704902311346204) (lf 8560181070686570725444) (lf 29139004465171)) (node (lf 101717107859607) (lf 7527046284777389129752) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 8855301946572114755638) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 107761266884616) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846089) (lf 1144008874291871788) (lf 48932092846089) (lf 48932092846089)) (node (lf 499765) (lf 7527055294175667142684) (lf 499765) (lf 499765)) (node (lf 15101305045) (lf 131955623329876) (lf 15101305045) (lf 15101305045)) (node (lf 3440913) (lf 8560226075896518934540) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 9076897043945958047764) (lf 13221666949)) (node (lf 15637733513) (lf 1008918473160097859) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852041) (lf 123155906297886) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 1130534358420930582) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 864770297789153296) (lf 127556503011396) (lf 6346382602072256233604)) (node (lf 16174653585) (lf 9371729694952907980816) (lf 16174653585) (lf 16174653585)) (node (lf 1744981) (lf 1008901980485648430) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 1130538759688732742) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136316053) (lf 954848888547205148) (lf 8707836089169320017990) (lf 117110136316053)) (node (lf 1405158271937331224) (lf 819738699897421848) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 53332287332377) (lf 9371909859828724056118) (lf 53332287332377) (lf 53332287332377)) (node (lf 135256306679992) (lf 7674674271766769500168) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 972878684850651272) (lf 98966985834548) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309039) (lf 105563585773596) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1130481580922486792) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 114358739402766) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 7674674279463350894614) (lf 11208351879)) (node (lf 15772000427) (lf 17047249022) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 7084360466799689891884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621357445551784008) (lf 15570526312) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 711647915559436422) (lf 734173610880778264) (lf 127557845188696) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 1143993478645612560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 7084369478396991160372) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913395) (lf 76974940848136) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 864780749256523806) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 1080947480969412632) (lf 12953526425) (lf 12953526425)) (node (lf 761939) (lf 8265096213702441074752) (lf 761939) (lf 761939)) (node (lf 1148555360443547838) (lf 8781587002582412951560) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 990895282651873428) (lf 963870381587324982) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 139648446742556) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1130481581190922252) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 8560226076996030562318) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 127553281785876) (lf 1204359)) (node (lf 1351717) (lf 963877535526600768) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 8264952079822667284510) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 10403086356) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 3539315) (lf 114360215797796) (lf 684626317392527492)) (node (lf 15906218125) (lf 684626313029550096) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 117659287601196) (lf 1712209) (lf 1712209)) (node (lf 59930162339885) (lf 1130533259983028262) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14026940557) (lf 954852741401444376) (lf 7969876246530466807864) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 8855139800492854706200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 7896161325630509187124) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 65428660084791) (lf 6789077433839769534472) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026205551489900678) (lf 864785690951942188) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056371) (lf 7084261378811794538524) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 117661435084876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 118756651761676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 9076680871163843870740) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 117660831105096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 9371810767442782191646) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 16845553686) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3539325) (lf 107764488110136) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 711647910793822224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898653840) (lf 100067235512366) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203907735787) (lf 1130512371275055172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801187861) (lf 819744752848519196) (lf 8560226106682844512324) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 6715398552731947221016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1080963973643829302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 127552476479496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10330573028832560971784) (lf 11678277678) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 8855220867485170778140) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 139652339056726) (lf 14832803997) (lf 14832803997)) (node (lf 3522835) (lf 8707908114877520871436) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 107762206408726) (lf 1543577607)) (node (lf 15637717129) (lf 14227767363) (lf 15637717129) (lf 15637717129)) (node (lf 99135754527523827993837576) (lf 8855392005370522796062) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577847527) (lf 11141341222) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 13087408144) (lf 135253084520516) (lf 7527046286980775231620)) (node (lf 16174817425) (lf 7822230214356251344912) (lf 16174817425) (lf 16174817425)) (node (lf 64327135043605) (lf 116559910174766) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211025) (lf 1130534362850115672) (lf 7584211025) (lf 7584211025))) (node (node (lf 6641530511650192507012) (lf 1008913529384468508) (lf 8560262142076933308496) (lf 6641530511650192507012)) (node (lf 12953526455) (lf 8855256894083166552088) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 12885491776) (lf 123709622509781) (lf 123709622509781)) (node (lf 134155989614776) (lf 7969876220142187741192) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1286299) (lf 12080144436) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 9371810766343270563868) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 16845438984) (lf 6510288977) (lf 6510288977)) (node (lf 3490079) (lf 130851414065166) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8707745990788493377558) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 1080980471888609364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 8264952087519248678956) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145189) (lf 16375513115) (lf 16175145189) (lf 16175145189))) (node (node (lf 783713206178758790) (lf 810737553325326360) (lf 129757942218856) (lf 783713206178758790)) (node (lf 64324987412517) (lf 117657408552976) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 9371765743541136310324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 7969624018563054534664) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546408279848181766) (lf 107212987498526) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 516147) (lf 8265060162915189489688) (lf 516147) (lf 516147)) (node (lf 679963) (lf 8855401031261475225664) (lf 679963) (lf 679963)) (node (lf 1040481) (lf 8707836055084459556872) (lf 1040481) (lf 1040481))) (node (node (lf 10551816850382935736334) (lf 1144014369366499382) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115624304824) (lf 8855401011470265925660) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 1130494775330652172) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 8560262105793049591822) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 6789077440436839301140) (lf 155653)) (node (lf 855771350710796430) (lf 918839882200670272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 7527046288075924013086) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1130537656284774412) (lf 1990887) (lf 1990887))) (node (node (lf 40133852209157) (lf 3309923) (lf 7969930271034297679894) (lf 40133852209157)) (node (lf 11068316684945203691532) (lf 1144031961552699459) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306155323589) (lf 7822284272944942678060) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 16846340214) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 864774695835664408) (lf 134156257230956) (lf 44531361882121)) (node (lf 64325524299813) (lf 8855446040869469945872) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834291348) (lf 8855301945472603127860) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 64329148440629) (lf 7674485120582419595272) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118208171548823) (lf 954852741804097566) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 131951596797976) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 13690830920) (lf 1810635) (lf 1810635)) (node (lf 925761) (lf 8781713103371979554824) (lf 925761) (lf 925761)))) (node (node (node (lf 1597579) (lf 3391803) (lf 8707601874500905631764) (lf 1597579)) (node (lf 15369347237) (lf 1080969471201927232) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 100066161770526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1130504671472320532) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3277175) (lf 135250937036836) (lf 13624254603)) (node (lf 34637770711055) (lf 5829873768000938803216) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 8265096202707324796972) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 1130512370469748792) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 82814444134824463330082835) (lf 1080947480969371672) (lf 8560181064089500958776) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 7526983234382605828120) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 9371954894725486215220) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880279) (lf 8559964864919107715080) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346069) (lf 11544059948) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 7084324429206577840156) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 8855401037858544992332) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 135249326424076) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 8560226080294565445652) (lf 10000343173)) (node (lf 1368229) (lf 139651063988296) (lf 1368229) (lf 1368229)) (node (lf 48933703852101) (lf 1080950779504295966) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 1130504671606538262) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787525) (lf 734173610343907344) (lf 129754720993336) (lf 112709673787525)) (node (lf 1433745) (lf 7084324422609508073488) (lf 1433745) (lf 1433745)) (node (lf 5839151123) (lf 105564793733166) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788374758) (lf 1130538759554515012) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339626131) (lf 85766739353628) (lf 9076843027138708570180) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 6715425574329711493144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 117659958689846) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577798329) (lf 7969732104954111623176) (lf 16577798329) (lf 16577798329))) (node (node (lf 119307280490633) (lf 1008913530592428078) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684992669) (lf 7896017197248293535772) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 9371909876321398472788) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 6789077437138304417806) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 129752439291926) (lf 2617434119)) (node (lf 1044936279761125512) (lf 15033172035) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1053954476615417994) (lf 8855446048566051340318) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 13153894427) (lf 15503777959) (lf 15503777959))) (node (node (lf 81604190059559036492267526) (lf 1008895936393117712) (lf 130855172161606) (lf 81604190059559036492267526)) (node (lf 3691405331) (lf 8265006115321614434320) (lf 3691405331) (lf 3691405331)) (node (lf 119311307530437) (lf 9371900848231422787630) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194349) (lf 1130537662458789992) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230220957885309060) (lf 774708756708950046) (lf 8707908156658962727000) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 8265006119719660945432) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 112163071557696) (lf 14564384921) (lf 14564384921)) (node (lf 958557) (lf 7969885227341442498568) (lf 958557) (lf 958557))) (node (node (lf 10478020865789331144716) (lf 1080962874132160564) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114341567) (lf 7822338307344378200092) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 1130517864806744072) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260709) (lf 8707691943194918322190) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 90169885884436) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 13087801408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 783713201413275678) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1130494775464869902) (lf 1925315) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 3309929) (lf 8707836062781040951318) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 1144037459110920259) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 954857684640268332) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 828753601303609382) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250834952) (lf 107212584845336) (lf 9076545771971115532324) (lf 1225023080250834952)) (node (lf 134702859460757) (lf 6420169582758764707864) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 1144013269854912564) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 7231790284410349322248) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488019) (lf 1008893184392585246) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 8855401009271242670104) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 16107044936) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 82472767504396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8707691946493453205524) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1335368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 864777994706092062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1130522263658627092) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3219847) (lf 114360350015526) (lf 1155085)) (node (lf 11142328850567594852366) (lf 85771570872336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843385361) (lf 9371954890327439704108) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 1130531062167699512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 734173611149213724) (lf 8560262128882793775160) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 6420241640352802766872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 7822284278442500816950) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 90169080578056) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759285257) (lf 1008900880973979692) (lf 31337759285257) (lf 31337759285257)) (node (lf 532541) (lf 8855211860285916020764) (lf 532541) (lf 532541)) (node (lf 761933) (lf 9372026965513663807564) (lf 761933) (lf 761933)) (node (lf 3244303) (lf 7969885229540465754124) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 8707836061681529323540) (lf 11074117765)) (node (lf 1908903) (lf 954875276826345539) (lf 1908903) (lf 1908903)) (node (lf 48933166948361) (lf 9371864810638310735902) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 1130522263792844822) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 810737552788455440) (lf 108864805060676) (lf 112710479093893)) (node (lf 1417361) (lf 7084333429808762830864) (lf 1417361) (lf 1417361)) (node (lf 16309215443) (lf 9371810776238875213870) (lf 16309215443) (lf 16309215443)) (node (lf 1144045712696983726) (lf 1130533262130511942) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525703317) (lf 10469531676) (lf 9002947965552190685254) (lf 117108525703317)) (node (lf 35737953558553) (lf 8264952076524132401176) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 8265096208204882935862) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443449529) (lf 8707610875103090622472) (lf 16443449529) (lf 16443449529))) (node (node (lf 972878684850667668) (lf 819754092724666420) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592303) (lf 8264961085922410414108) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 9372026971011221946454) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 101164599672846) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 6125057705276382412822) (lf 10134560903)) (node (lf 7181033515) (lf 16107724912) (lf 7181033515) (lf 7181033515)) (node (lf 44535388872717) (lf 7895990184446622285868) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040712) (lf 13288824902) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 1143993478645571600) (lf 129756331606096) (lf 96217938911371)) (node (lf 12282388627) (lf 954842291477479440) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 8855446057362144362542) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175177937) (lf 1130537662861443182) (lf 16175177937) (lf 16175177937))) (node (node (lf 30238650343447) (lf 810734798842003486) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515701) (lf 954846689523990552) (lf 1515701) (lf 1515701)) (node (lf 15101272217) (lf 131954281152576) (lf 15101272217) (lf 15101272217)) (node (lf 14093884494345342271550) (lf 7969930263337716285448) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 103914386137229) (lf 12214362166) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819226783) (lf 117658213859356) (lf 12819226783) (lf 12819226783)) (node (lf 123709823844560) (lf 1130534357481406472) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211559) (lf 7674737325460087685134) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 108861583835156) (lf 1335429)) (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 8855220868584682405918) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1130538755930636302) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 3285391) (lf 91270471270436) (lf 10268778631)) (node (lf 11611185293) (lf 6346364587667236257808) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898132620) (lf 7896125292435443646508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 1130517866820010022) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940559) (lf 10939990040) (lf 8707908129171172032550) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 7526974227183351070744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 123157382692916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 8707529810309797806088) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 1144001175226966046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 9372026936926361485336) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1080981565829988424) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 107761535320076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 7674728321559367811092) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 116553870278723) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 7896071241543333707806) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130537656821645332) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 3441021) (lf 130853024677926) (lf 24740957921293)) (node (lf 16040452263) (lf 6346391609265000529936) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 9371756733043346669614) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 1130537659237564472) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 8707755023276515573828) (lf 29139004497941)) (node (lf 135802102669463) (lf 94568200896536) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9371810780636921724982) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 108860778528776) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10330573011789929414664) (lf 810743601377476654) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094009373) (lf 95667980976156) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 139652204838996) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 9076734909961325903884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 90170020102166) (lf 13221798021)) (node (lf 1515685) (lf 1080976073842098252) (lf 1515685) (lf 1515685)) (node (lf 57729796874249) (lf 131951999451166) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1130537656955863062) (lf 16040927463) (lf 16040927463))) (node (node (lf 7526974222789667537028) (lf 89619861930000) (lf 129755526299716) (lf 7526974222789667537028)) (node (lf 1581201) (lf 810727102596153360) (lf 1581201) (lf 1581201)) (node (lf 64327403610181) (lf 1144009971320029230) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946257) (lf 1130533262801600592) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626117) (lf 963859940924637212) (lf 8707908146763358076998) (lf 99516339626117)) (node (lf 1405158271937314840) (lf 7527091320773662916632) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 48933972287513) (lf 8855446061760190873654) (lf 48933972287513) (lf 48933972287513)) (node (lf 135256306548920) (lf 8560117987306438590472) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 237595) (lf 98960878886964) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 7822284264148849655836) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1130484879457419272) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 118756785979406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 7305793441184017317910) (lf 13355835527)) (node (lf 11745452171) (lf 963886874261880899) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 810742495758942252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145191) (lf 16846225512) (lf 16175145191) (lf 16175145191))) (node (node (lf 783705509597364358) (lf 711652308504789016) (lf 129756868477016) (lf 783705509597364358)) (node (lf 1482805) (lf 112159850332176) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 7896026217641687826484) (lf 134705007206597) (lf 134705007206597)) (node (lf 13651122103080490516530) (lf 7231754255613330292744) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 84022336846697872777953286) (lf 864777994370547742) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515673) (lf 1143997876692123672) (lf 1515673) (lf 1515673)) (node (lf 761883) (lf 8855392024062220468288) (lf 761883) (lf 761883)) (node (lf 1148555359906676926) (lf 9002947931467330224136) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 990895282651873420) (lf 1008906378532118582) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575929) (lf 7896161312436369653788) (lf 4362575929) (lf 4362575929)) (node (lf 843843) (lf 1130484879725854732) (lf 843843) (lf 843843)) (node (lf 3326247) (lf 8707800029585975410702) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 129752305074196) (lf 1335431)) (node (lf 10773132750418740527108) (lf 1008911876090232867) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 8855247890182446678046) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 16845537300) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3277173) (lf 118758262374436) (lf 1138699)) (node (lf 8707709974640019669132) (lf 7526956208386795044880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 123156845821996) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315497005) (lf 1130534359494672422) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940553) (lf 954846689523949592) (lf 8560172056890246201400) (lf 14026940553)) (node (lf 1499191) (lf 6420178589958019465240) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 8265096207105371308084) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 7231799291609604079624) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551422750854) (lf 878307491996762156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 7526983236581629083676) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 123158993305676) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 127552744914956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 7674737328758622568468) (lf 2483200005)) (node (lf 12282355879) (lf 131952334995528) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 918821190503039006) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 738675561106538518) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720907) (lf 3383707) (lf 108863999754296) (lf 86321394720907)) (node (lf 1433773) (lf 7526983229984559317008) (lf 1433773) (lf 1433773)) (node (lf 131956429430928) (lf 7896026214343152943150) (lf 131956429430928) (lf 131956429430928)) (node (lf 140203907735783) (lf 1130522266879852612) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840614172431630340) (lf 819740898585133084) (lf 8707800059272789360708) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 95667712540696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1144014369366540342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896681) (lf 129751499767816) (lf 16577896681) (lf 16577896681))) (node (node (lf 84122774184073) (lf 963865988708352046) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 9371729701549977747484) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 131956428636256) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 8781713105571002810380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 108861718052886) (lf 2617319431)) (node (lf 1515657) (lf 14228676692) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 9371900839435329765406) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 16845684774) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980976582788) (lf 954852740864573456) (lf 114362497499206) (lf 7527046286980976582788)) (node (lf 1080969475363537040) (lf 8855247882485865283600) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 102762974726248130400632900) (lf 117659421818926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 1130537661385048152) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822122132367603810436) (lf 1080953531236483100) (lf 8707836094666878156880) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 9371765728147973521432) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384981) (lf 954868679756546112) (lf 14564384981) (lf 14564384981)) (node (lf 2089211) (lf 8560172030501967134728) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 954862087988478004) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 10469572636) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 1130494775062216712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 134149948997646) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3408225) (lf 7674737329858134196246) (lf 1122313)) (node (lf 1417261) (lf 1144030864524427348) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 8855247897879028072492) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908965) (lf 16375832692) (lf 1908965) (lf 1908965))) (node (node (lf 1187857) (lf 810731500307120152) (lf 130857453863016) (lf 1187857)) (node (lf 33538930286629) (lf 123154966773776) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117540287063797563540) (lf 105565196386356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 8559919828922833928200) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 918823944785068062) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 8855355973274968883224) (lf 516139) (lf 516139)) (node (lf 614427) (lf 9371909865326282195008) (lf 614427) (lf 614427)) (node (lf 1040449) (lf 8781623031379431981064) (lf 1040449) (lf 1040449))) (node (node (lf 10551960965571011592206) (lf 105564055601216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 8855446047466539712540) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1130504670935449612) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 8707836058382994440206) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 7305586274501646270484) (lf 155655)) (node (lf 999886538786652302) (lf 918841539252813888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 8264916051025648255006) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1130538755796418572) (lf 1892547) (lf 1892547))) (node (node (lf 40133852274697) (lf 3178857) (lf 8560226081394077073430) (lf 40133852274697)) (node (lf 11068532865973856059428) (lf 1080987066810892384) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912724033677) (lf 7896071249239915102252) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 747687708499165220) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224988445433233416) (lf 878307490654584856) (lf 135255768875116) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 9371954874934276915216) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 9371810779537410097204) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 7969633025762309292040) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834823) (lf 954849988058832926) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 139648178307096) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 954875276826345544) (lf 2056413) (lf 2056413)) (node (lf 794689) (lf 9003074032256896827400) (lf 794689) (lf 794689)))) (node (node (node (lf 1335443) (lf 3473723) (lf 6789149498030877360148) (lf 1335443)) (node (lf 12148056197) (lf 1144019869408149568) (lf 12148056197) (lf 12148056197)) (node (lf 126458200121538) (lf 8264961087021922041886) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564517) (lf 1130511268542185492) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3342711) (lf 101166210285606) (lf 11476787339)) (node (lf 61026049777679) (lf 6420169578360718196752) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 8855392013067104190508) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 1130517868027969592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 1080971123154092056) (lf 8560226100085774745656) (lf 10134659219)) (node (lf 65424767508503) (lf 86871619387416) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 864791188845625398) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 8707538817509052563464) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 954857689941966892) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575925) (lf 7527046286976412385308) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 9371909871923351961676) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 8707800032884510294036) (lf 11074084997)) (node (lf 11208532105) (lf 13690830915) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 1144001175227007006) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1130511268676403222) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 711647910458277904) (lf 130854232637496) (lf 95118293082253)) (node (lf 1974447) (lf 94567664025616) (lf 1974447) (lf 1974447)) (node (lf 14430150867) (lf 7896071250339426730030) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 1130517868967493702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670547) (lf 107212853280796) (lf 7969930297422576746566) (lf 117108525670547)) (node (lf 1515577) (lf 7084360455804573614104) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 123157516910646) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577667257) (lf 8707601867903835865096) (lf 16577667257) (lf 16577667257))) (node (node (lf 119309428007061) (lf 1080959579020197934) (lf 119309428007061) (lf 119309428007061)) (node (lf 864795044384964764) (lf 8264952078723155656732) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6376054815) (lf 8855446078252865290324) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 8781325797102559870990) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 130851950936086) (lf 4764917767)) (node (lf 1400875) (lf 15033983072) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9371954882630858309662) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 13154607172) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 1008885487811190800) (lf 135253218738246) (lf 87420906365067)) (node (lf 12282405043) (lf 8855301925681393827856) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 8265105211006091182126) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194345) (lf 1130538761970434152) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 774706001822973982) (lf 8781713147352444665944) (lf 1237015)) (node (lf 12953526453) (lf 8855301930079440338968) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 116561118134336) (lf 15101272277) (lf 15101272277)) (node (lf 1711431637323710524) (lf 8560181037701221892104) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10478164998020038606868) (lf 1144013272338382900) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 7896125283639350624284) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 1130522262853320712) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309861) (lf 7305793436785970806798) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 91269397528596) (lf 1106053)) (node (lf 303139) (lf 954868679756480547) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 95668115193886) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1130512367651176462) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143286557491204) (lf 3342697) (lf 8781623039076013375510) (lf 9740205143286557491204)) (node (lf 11068532865973856010252) (lf 1144046257687216240) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898132676) (lf 1008900880974020652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930564993069) (lf 1130504672680280102) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 79724190736521) (lf 918823944382414872) (lf 8707908128071660404772) (lf 79724190736521)) (node (lf 134702322458773) (lf 6715317487938654404632) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 7822338320538517733428) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547861) (lf 7305577260705321746440) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615985488007) (lf 1080953531370700830) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 9371909843336049639448) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 17046683720) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 90169349013516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3375425) (lf 9002839851673342902292) (lf 872488965)) (node (lf 1368103) (lf 589891) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 7527136360068471586846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1130531059751780372) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740152582155) (lf 3375485) (lf 118758396592166) (lf 24740152582155)) (node (lf 11745452199) (lf 7822122127965194256400) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 9372026947921477763116) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218401956012) (lf 1130533261190987832) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 711654507528044572) (lf 7674737355146901635140) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7084324427007554584600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 7896071254737473241142) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 91268592222216) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 1008913530458210348) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 9371720694350722990108) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 117661971955796) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 8560181039900245147660) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 8707908119275567382548) (lf 13221601413)) (node (lf 12416508041) (lf 954875284275494988) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 116558836432926) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1130531059885998102) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 819744752043212816) (lf 114362363281476) (lf 112711552835717)) (node (lf 1974445) (lf 95667175669776) (lf 1974445) (lf 1974445)) (node (lf 16309182611) (lf 11677532206) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 1130534361642156102) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190661) (lf 13087506460) (lf 9076734941847163109446) (lf 99516071190661)) (node (lf 35737953542169) (lf 8855247886883911794712) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 8855392018564662329398) (lf 48934106505241) (lf 48934106505241)) (node (lf 15638143161) (lf 7231952413996934955016) (lf 15638143161) (lf 15638143161))) (node (node (lf 7969822186296669536392) (lf 864790095440904244) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592287) (lf 9371765730346996776988) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 9372026976508780085344) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 107761669537806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 7305658333195195957270) (lf 13355786375)) (node (lf 11745468587) (lf 17046986878) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 8264925065921484406828) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 16845946950) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911367) (lf 734172511369134104) (lf 134154378182736) (lf 96217938911367)) (node (lf 16308953267) (lf 1008885487811231760) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 9371954891426951331886) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175145169) (lf 1130538762373087342) (lf 16175145169) (lf 16175145169))) (node (node (lf 47830836387863) (lf 819744752982736926) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 963853888912949272) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905638552) (lf 139650862661696) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1148555360443678942) (lf 8560226073697495678984) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 846763051944411276) (lf 954863187500105782) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 123155772080156) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1130537656016338952) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 7969885230639977381902) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 114359142055956) (lf 1597573)) (node (lf 1400995) (lf 963875884313002048) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 7084360459103108497438) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 698140415546802196) (lf 1876069) (lf 1876069))) (node (node (lf 10268778629) (lf 3482023) (lf 101166076067876) (lf 10268778629)) (node (lf 15906218149) (lf 6641512492847125954576) (lf 15906218149) (lf 15906218149)) (node (lf 8707854107422429315212) (lf 8265060173910305767468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1130522264866586662) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731940489) (lf 10201096216) (lf 7305793459875714990136) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 85772107743256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 131953475846196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 82472499068936) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900690) (lf 783720904101576748) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 6346391615862070296604) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1144031961552699464) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 108861046964236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 7969876226739257507860) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 116561319460936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 8265006123018195828766) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1130538756333289492) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 3473789) (lf 134151559610406) (lf 42333143965709)) (node (lf 16040452239) (lf 6715326490739862650896) (lf 16040452239) (lf 16040452239)) (node (lf 123159329734800) (lf 7084369475098456277038) (lf 123159329734800) (lf 123159329734800)) (node (lf 69826572574767) (lf 1107986673805738040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190542357) (lf 810737553593761820) (lf 9076689904751377694788) (lf 46731190542357)) (node (lf 135801968418967) (lf 8264916047727113371672) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 12214403126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323383) (lf 114358336749576) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573028832560988180) (lf 819750800632234030) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 7822203199355556839452) (lf 499757) (lf 499757)) (node (lf 15101304989) (lf 123159664394326) (lf 15101304989) (lf 15101304989)) (node (lf 3490065) (lf 8560262104693537964044) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3375445) (lf 91269531746326) (lf 1105927)) (node (lf 1351817) (lf 1144026463994478659) (lf 1351817) (lf 1351817)) (node (lf 57730333745161) (lf 139648580960286) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1130538756467507222) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 10939924496) (lf 130855037943876) (lf 7527046280383705464964)) (node (lf 1974465) (lf 7527082309176361648144) (lf 1974465) (lf 1974465)) (node (lf 48933972254741) (lf 112161863598126) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211049) (lf 1130531064315183192) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108525670533) (lf 963856087936163868) (lf 9076843028238220197958) (lf 117108525670533)) (node (lf 106115288719541) (lf 100065759117336) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 9371954895824997842998) (lf 53332287234073) (lf 53332287234073)) (node (lf 1108019664322756792) (lf 7305793433487435923464) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 253979) (lf 918833290969448500) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 8265006121918684200988) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1130485978969063432) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 127552879132686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 7674728322658879438870) (lf 11208417415)) (node (lf 15772016811) (lf 1008922871206674499) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 7527082324569524437036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908967) (lf 15838961772) (lf 1908967) (lf 1908967))) (node (node (lf 783713206245908618) (lf 774708756306296856) (lf 130856380121176) (lf 783713206245908618)) (node (lf 31339638579237) (lf 9371864802941729341456) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 8264961099116549947444) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 7305541231908302716936) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546408279848181778) (lf 878307491057238046) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 499763) (lf 112160387203096) (lf 499763) (lf 499763)) (node (lf 778315) (lf 9371900858127027437632) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 9076734907762302648328) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 1080963977066709046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 8265096193911231774748) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 10403020812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 9002947934765865107470) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 130851816718356) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1008911880586788928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 7084369466302363254814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 747682760227078164) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3342709) (lf 129753378816036) (lf 1006739467)) (node (lf 1433647) (lf 83572547584016) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 131952938975276) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 1130537658029604902) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 936828446616682632) (lf 963859940656201752) (lf 9076680890955053170744) (lf 936828446616682632)) (node (lf 31339772796967) (lf 6641539518842936737816) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 8855392017465150701620) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798732086116386390070) (lf 7305586267904576503816) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1253401) (lf 94562832375852) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 86871887822876) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 131955086458956) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 129751768203276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 7969885233938512265236) (lf 4630683653)) (node (lf 12282290311) (lf 131954482479176) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745223) (lf 10603790366) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130493676490096662) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3506559) (lf 114361557975096) (lf 95118293049483)) (node (lf 12953444525) (lf 86871082516496) (lf 12953444525) (lf 12953444525)) (node (lf 5839167571) (lf 8264961095818015064110) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 1130531062973005892) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657363) (lf 864780749122306076) (lf 9076734940747651481668) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 7895990173451506008088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 7896125297933001785398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896665) (lf 130851011411976) (lf 16577896665) (lf 16577896665))) (node (node (lf 101715094462613) (lf 963865983540813870) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 7084360458003596869660) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 139653010145376) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 81373390077966) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 114359276273686) (lf 4764803079)) (node (lf 1908921) (lf 14362632278) (lf 1908921) (lf 1908921)) (node (lf 15772262603) (lf 8265105202209998159902) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 12348489755) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 954842291477438480) (lf 118760544075846) (lf 1171471)) (node (lf 1466419) (lf 100065222246416) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 123156980039726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 1130538760896692312) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309074) (lf 1080949679992627228) (lf 8781623070961850581072) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 105563317338136) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764505) (lf 1008911876090298432) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056435) (lf 8707745983091911983112) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 963869282075697204) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 954848888547246108) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179345) (lf 1130504670667014152) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 135249460641806) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 8560181045397803286550) (lf 13745036271623)) (node (lf 59926403964965) (lf 1144030862041055299) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 8264961094718503436332) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974505) (lf 16846323828) (lf 1974505) (lf 1974505))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 134155988795496) (lf 9346855575561)) (node (lf 31339638464533) (lf 131951059927056) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 7822284277342989189172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 78074452492296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834835) (lf 918821190502998046) (lf 100615582834835) (lf 100615582834835)) (node (lf 516123) (lf 9371864807339775852568) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 8855446067257749012544) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8523751521) (lf 9076770936559321677832) (lf 8523751521) (lf 8523751521))) (node (node (lf 10551960982613777399830) (lf 105557948653632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 9371954881531346681884) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1130512367516958732) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 8781623034677966864398) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 7674521155976508391444) (lf 286727)) (node (lf 999903581552459926) (lf 12886237248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 8855211861385427648542) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1130484879860072462) (lf 1892515) (lf 1892515))) (node (node (lf 9739988966106397196292) (lf 3211625) (lf 8707800033984021921814) (lf 9739988966106397196292)) (node (lf 11068532857727317475340) (lf 1080987068958376032) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629957) (lf 8265006130714777223212) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 1130494776941264932) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023080250851340) (lf 89620398800920) (lf 135255903092846) (lf 1225023080250851340)) (node (lf 93091568025198314593337364) (lf 9372026932528314974224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 12080185396) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 5534689829625983565832) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879239) (lf 963859941058854942) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 8265096191712208519192) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 14362001480) (lf 1810587) (lf 1810587)) (node (lf 7584096321) (lf 78074720927756) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1597587) (lf 3506491) (lf 9002758786880050085908) (lf 1597587)) (node (lf 15369412773) (lf 1144019866924638272) (lf 15369412773) (lf 15369412773)) (node (lf 117661100425350) (lf 8855256897381701435422) (lf 117661100425350) (lf 117661100425350)) (node (lf 6778560549) (lf 1130512368053829652) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3449251) (lf 107763280150566) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 6641530507245635469328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192777) (lf 9371909854331165917228) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 972878684984377400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 1144003925751349272) (lf 8707800052675719594040) (lf 14161191059)) (node (lf 30239992635415) (lf 8855148807692109463576) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 7527136373262611120182) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 9002686722688942260232) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945346057) (lf 963864889196724268) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 94568469331996) (lf 4362575917) (lf 4362575917)) (node (lf 761941) (lf 8855446073854818779212) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 7969876222341210996748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3408201) (lf 9002947938064399990804) (lf 13221568645)) (node (lf 1515687) (lf 13691805772) (lf 1515687) (lf 1515687)) (node (lf 44535120437257) (lf 7896125284738862252062) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1130512368188047382) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479126669) (lf 774708755769425936) (lf 134152767569976) (lf 112710479126669)) (node (lf 16174817455) (lf 9371720687753653223440) (lf 16174817455) (lf 16174817455)) (node (lf 16309199059) (lf 8265006131814288850990) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374702) (lf 1130522267014070342) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86321931657349) (lf 918820090991370268) (lf 8560226107782356140102) (lf 86321931657349)) (node (lf 35737953558581) (lf 810731500642664472) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 131953610063926) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443580633) (lf 7305658325498614562824) (lf 16443580633) (lf 16443580633))) (node (node (lf 828746454143238280) (lf 1144009973803499566) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 8855247889082935050268) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 9371954912317672259668) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 90169483231246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 134150485868566) (lf 4765048839)) (node (lf 3154485291) (lf 16107462768) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 9372026940224896368670) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 16845930564) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 1080953530431176720) (lf 118761215164496) (lf 87420906365063)) (node (lf 12148170899) (lf 9371810759746200797200) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 8855401021365870575662) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194321) (lf 1130534364192292972) (lf 16175194321) (lf 16175194321))) (node (node (lf 17044108140563) (lf 783713201077731358) (lf 9003074076237361938520) (lf 17044108140563)) (node (lf 106115288703129) (lf 9371810764144247308312) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 117660629778496) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089087) (lf 8707754990291166740488) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606860) (lf 864791194952532022) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 8855355975473992138780) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 1130531058946473992) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326245) (lf 7969876223440722624526) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 101165002326036) (lf 1138821)) (node (lf 319523) (lf 954868685058244672) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 7895990176750040891422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1130522263255973902) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143287027277830) (lf 3244397) (lf 8707908120375079010326) (lf 9740205143287027277830)) (node (lf 11611234469) (lf 1144046255204073539) (lf 11611234469) (lf 11611234469)) (node (lf 8117504253868195217548) (lf 112161729380396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 1130511269750145062) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 918817891968114712) (lf 8707800042780114944038) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 7084252369413516525592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 8855355988668131672116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 7674512142180183867400) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 1080950779504255006) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 8855446045267516456984) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 963886874261880904) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 91268860657676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 9076626827968315326484) (lf 1409359877)) (node (lf 30239724199943) (lf 1597512) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 105563719991326) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1130533258775068692) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559941) (lf 3391869) (lf 127554489745446) (lf 15944059559941)) (node (lf 16040452267) (lf 8855139796094808195088) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 98967723868206) (lf 132506252353741) (lf 132506252353741)) (node (lf 1067481769849749676) (lf 1130534360702631992) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 774708756574732316) (lf 7969885260326791331908) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 774702703623634968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 8265006136212335362102) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 101164197019656) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 1080971124496269356) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074909) (lf 6641611578635998052380) (lf 4094074909) (lf 4094074909)) (node (lf 761885) (lf 123159530176596) (lf 761885) (lf 761885)) (node (lf 3408145) (lf 7969930265536739541004) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 9003074038853966594068) (lf 11074183301)) (node (lf 15637880999) (lf 963882481382768716) (lf 15637880999) (lf 15637880999)) (node (lf 57730333810761) (lf 117658348077086) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 1130533258909286422) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 864780748316999696) (lf 118760409858116) (lf 112711552966797)) (node (lf 16174817453) (lf 7822203192758487072784) (lf 16174817453) (lf 16174817453)) (node (lf 8929188018558074372242) (lf 954858784151896110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 1130537660177088582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235077) (lf 954852741669879836) (lf 8560262136579375169606) (lf 117108257235077)) (node (lf 1405154423445291032) (lf 7084369463003828371480) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287332425) (lf 8855401025763917086774) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306680024) (lf 7305739390291907379208) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 972878684850667656) (lf 864790088998453300) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523358271) (lf 7527136358968959959068) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 1130480481410842632) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 108861181181966) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 7305739397988488773654) (lf 10134610055)) (node (lf 11611234443) (lf 17046683715) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 8855220876281263800364) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551800392) (lf 16846094424) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 6420178585566483398790) (lf 702645109250031640) (lf 135253889826896) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 1080943082922901520) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 9372026949020989390894) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919587536) (lf 1130538762775740532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832447000599) (lf 819741998096760862) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581241) (lf 1008889885857742872) (lf 1581241) (lf 1581241)) (node (lf 778333) (lf 7896161332227578953792) (lf 778333) (lf 778333)) (node (lf 1148555360443678910) (lf 8707800026287440527368) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 990878240020267148) (lf 954863182198366262) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 131951865233436) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 1130538755527983112) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 7969930266636251168782) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 118757188632596) (lf 1138823)) (node (lf 1466531) (lf 963875879145463872) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 810734799177547806) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315726437) (lf 1130485979774369812) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268844169) (lf 3506547) (lf 108862657576996) (lf 10268844169)) (node (lf 12684992653) (lf 7084234350616960499728) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 9371864818334892130348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 1130531060959739942) (lf 7315693613) (lf 7315693613))) (node (node (lf 114908697043081) (lf 13087473688) (lf 7674728341350577111096) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 8264843990133075312664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 139650057355316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975260727) (lf 6124994647185017716744) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7896026202252887867526) (lf 810742501865848876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 6715326497336932417564) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1144046255204073544) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 114358605185036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8560172037099036901396) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 117653516124227) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852103) (lf 8855301933377975222302) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 10403102742) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3506557) (lf 135251071254566) (lf 42334217707533)) (node (lf 131403384971407) (lf 7084261372214724771856) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422757008) (lf 819750794525327406) (lf 131955422757008) (lf 131955422757008)) (node (lf 110621361578709332567834670) (lf 1130538758749208632) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801155093) (lf 810733699330375708) (lf 7969930296323065118788) (lf 46732801155093)) (node (lf 135801968320663) (lf 8855211858086892765208) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 963870381587365942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310192311) (lf 118756383326216) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028832560988168) (lf 918829992434565166) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499741) (lf 8264925057125391384604) (lf 499741) (lf 499741)) (node (lf 14832804045) (lf 131955757547606) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 8707836057283482812428) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 101165136543766) (lf 1006706695)) (node (lf 1908901) (lf 1144026468625399884) (lf 1908901) (lf 1908901)) (node (lf 99135164195684672269221896) (lf 8265096195010743402526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 11007123492) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980976582794) (lf 9664225296) (lf 134153572876356) (lf 7527046286980976582794)) (node (lf 1974417) (lf 98965710602256) (lf 1974417) (lf 1974417)) (node (lf 64327403610133) (lf 7896125293534955274286) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913489) (lf 1130533263338471512) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 1008895937198424092) (lf 8781713137456840015942) (lf 117110136348821)) (node (lf 12416639157) (lf 7822239225953552613400) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438467608) (lf 9372026953419035902006) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 135255501242552) (lf 7674728314962298044424) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 221203) (lf 12080930868) (lf 221203) (lf 221203)) (node (lf 4228243487) (lf 8855301932278463594524) (lf 4228243487) (lf 4228243487)) (node (lf 6510338137) (lf 10402988040) (lf 6510338137) (lf 6510338137)) (node (lf 3473695) (lf 129751902421006) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 8560172038198548529174) (lf 13355901063)) (node (lf 15771984011) (lf 1080980469741125716) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939107644646129676) (lf 7896017206044386557996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145189) (lf 16846258284) (lf 16175145189) (lf 16175145189))) (node (node (lf 783713206245908614) (lf 783715955561054232) (lf 135254426697816) (lf 783713206245908614)) (node (lf 31339638579221) (lf 116557896908816) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 8855256909476329340980) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 7674476113383164837896) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 86866250981406) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 7896125281440327368728) (lf 499755) (lf 499755)) (node (lf 778267) (lf 8265105220901695832128) (lf 778267) (lf 778267)) (node (lf 1040497) (lf 8560262102494514708488) (lf 1040497) (lf 1040497))) (node (node (lf 1302559) (lf 1144014371850010678) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 8855392004271011168284) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 16845471756) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 9076734911060837531662) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 134150351650836) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1008911876090257472) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 819741998432305182) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1130494775867523092) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3162487) (lf 130852890460196) (lf 9597722763)) (node (lf 25841409253391) (lf 7822104113566684741648) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388905489) (lf 139649520484396) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 1130538757541249062) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 963853888912908312) (lf 7674737348549831868472) (lf 1204243)) (node (lf 65424767508531) (lf 7084261376612771282968) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748119) (lf 8265105214304626065460) (lf 119311441748119) (lf 119311441748119)) (node (lf 13798700558169410289718) (lf 7674521149379438624776) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13745439023113) (lf 918828892922937388) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056347) (lf 8855148809891132719132) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 139651667968076) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 130851279847436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 8560181044298291658772) (lf 4630814725)) (node (lf 127005875364007) (lf 139648916504648) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 954849988058873886) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 1130494776001740822) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 734170311808974864) (lf 118759604551736) (lf 112710479093899)) (node (lf 16174669997) (lf 8264852992934283558928) (lf 16174669997) (lf 16174669997)) (node (lf 7718215763) (lf 8855256906177794457646) (lf 7718215763) (lf 7718215763)) (node (lf 140203773485231) (lf 1130533261996294212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190675) (lf 864776894858919964) (lf 8560262135479863541828) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 8264925054926368129048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 8265060179407863906358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896633) (lf 134149546344456) (lf 16577896633) (lf 16577896633))) (node (node (lf 119307280507029) (lf 1008901984982138926) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 810733699665920028) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 139654083887216) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 9002677718788222386190) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 118757322850326) (lf 2617368583)) (node (lf 1908873) (lf 14362001475) (lf 1908873) (lf 1908873)) (node (lf 13758980235) (lf 8855401012569777553438) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 12349300792) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 963859940119330832) (lf 127556637229126) (lf 25840603766799)) (node (lf 3691421747) (lf 8855256889685120040976) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 131953073193006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1130533264412213352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230218758660702340) (lf 1144003926019784732) (lf 8707908152260916215888) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 7822284261949826400280) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 1080969471201968192) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 9076680864566774104072) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 1008905279020490804) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 1008892084880998428) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 1130511267736879112) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 6789149494732342476814) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133315338247) (lf 3514795) (lf 8707754997987748134934) (lf 40133315338247)) (node (lf 59927477723173) (lf 1080981569252753494) (lf 59927477723173) (lf 59927477723173)) (node (lf 112713566560397) (lf 7527136367765052981292) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 16509747227) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 819738699561877528) (lf 135255500439656) (lf 44531361898509)) (node (lf 64325255864357) (lf 139647641436176) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 7896071253637961613364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 7231763262812585050120) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 10940039198) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 117657945423896) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 9371954901322555981888) (lf 1827037) (lf 1827037)) (node (lf 8523751489) (lf 8707908112678497615880) (lf 8523751489) (lf 8523751489))) (node (node (lf 10551960982613777399822) (lf 107215269199936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 7084324430306089467934) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1130531059214909452) (lf 1876131) (lf 1876131)) (node (lf 3408175) (lf 8707908115977032499214) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p29816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b24442521d87fa1084045921b907a22a43cf52198032007c078521788a610e46f05215916621664538858a427100c023841aa423184c3ae86f90b31103e1fd840ea41f22a441e520d841a0872905c06b0131481e3ae9206a4130fec30d8445081d481e37b8598a40b0bf430e803b043d480e30d84490cd9206e1a787e91152206a900c12502b5036e2e983ef0ee5035e06b800f01b547fe2518106a3270f9c8c951f78eb6173c39b8770a3cb07541e9816b03f942ce1f1875b0e421dc2103c1db040d42be2e58b518eb60f8c3b941fb8b8a07540b681fb0a27144c448c7970fa9207e632877718c51f9e5c7877717211f0e3ca8d7f0eee35f23cac7830ef637320b1cb8f0f062d8a0aec15d0022058a3c8c051082d1e3e3d0878d80161e3c3c6478b8d0a118a216c0a308fa035203ec07700f903de3ad87210ee2162437e407f914e1f0a03ec4050a66197c216405587da1dd2004c62d0829001e02c805b00ba015c07d807f00fa040c00480f721b63f3c82d90a90562015431e80068663187410e40078496437c00380010486091c84b90bb0c3a0cc202ac0550496437c10980070002091c12090bb04860cdc84b90e50c3a1904198c66d110e22243c787910fbe207c10e835104f60a041f890e10dd60b6a07bc0fb00b2016c02b8055080a0cc471b8fc120aa0ac433180f7085a47442e883e7040d1ade20287e686630cc402d805523ee42cc2abc65b23d10cc6081807f00b6015c02a80070002155c7e890ab0562092c8e890e906620cdc121863f217a426430e87950cda4334443878f0fbe087c17982fd05fe4054876812500a213dc0af81bf0ead155e07d805b00ae01542ab88910f16092c35b8fd49123473c857478b8562092c7ea4557880a002403e807f01f6016c02b80550aae47dc7e480f7084e063c0c18b508d6f4744331840501ee063c21645578c7e01f403f80fb00b6015c02a829d23ee155c8f291e923e2197c85890b70d021b3c30b8671110a1e2c44887690d6d47f61b18756a3f70fa43b744f38dce1b1a273c4e709e616628fcc63f0daa19ba8f9c4050caa10aa8efc2e50675470e028815e903b47b440e50a79152221272cc125032d1dd63ad87748caf224c40f400980b2016c02b80550636195c0048fc120aa0ac48e846578636040c03f805b00ba015c02a80070002436c7e790a90562084c12085f70c0218f432e86570486438c86f90970c3a1e5433691df110e1e3c3ef821d04f60a048f990e08013040c03e807f01f6016c02b8055080a47dc8558e591f92396c00480f701e6080400780a70aae429c8f484270bee14b420c84810b31155e02a886b215a473c857840501f6470c859865b085a14cc2ab8641216d00268fb805b00aa040c85580571f9221ac85691cf215e01f403f80fb053a0ad485991c323ca47a48f8865f2162002485b486b880a21aa8e1c055239e42bc31f840501f6155c21685f70c02197c85b91c308ca11bc3ca90b121261bac14a86aa8aaf01548e790af0c36141429990b723861194237866d0aae42c28fbc66300aa47a28fac4c50b3147ce24186eb0d55121e3198487082947c624191ef8dd612da440c66d0e2f47b444346478c76014c20c40098c8e002400386170d9e1a0433688850f16220444885f50e2e1ada41dc877107547b645587de90d7149c213455791121bac3c884b910d617542ab51cf8caa47a23f3c52708551e5631f861b000e00048e7866d016e223410e87950fcd02a60ef80a8a3d7101421351e9880a10a28f0c40523c11f462e08c9a82ab05543e851e78d061b0a8e1c641238547967e682b1214d478e3ad82410cba19843ba51e18cc610a28efd0cb23a2429a8eec2130481476e0928190a2f316d48bc51d9878607c20aac8bb10f105160aa81450051475e0a0814f005107c62dc81f0a3ab101421651d3880a198c21651cb83b2472a8e8c2130cc609028e7c63f238547260ec91c88f77224c3dd488f9142223a406c5b3091d1e763ce880ca39b22ac41c486191762182433c7b510f51fde45887f690cb21fc43347978f2e219240bc86710fe205a8e5c5bb23930ef40f940cf8b76033a8e3c809114e1f228e2c183039d1dbe3ad876ea3870024000861b081e19b48e0c8391156221a8dfc6830d5146f630186090d8546ee2fb85f90d8522de8bb88b6a373032c0f951b7842a085c1d051b588be16628d9c06f01e146c61e491988f331e643d981068f8f20bc3dac8b10f8d1e6e3cd87b4a35f03b410451ad8256081a403c307105e22c440351ab880e10242cc51a9897a144a066c0cd04520a6a8d3c4050cb601dc21451a58d260a228d1c26d077e0e828d0c1d30b5e07928cfc3c1029245ba8cec1f303de0f040af4cb787960f2465b519b85560dfc196519985be0cb28cbc35f039d46560a881d0a327076c0c08206a32318dc20d518f8fba1b2645487e88d8f1b1c30086c881eb03d400b80f6906b1e7441a518d8f1622042fa518b86be46260498185039d200644a88008ffb22ec3fe5187824a00a28c2c1db0411460e26284fc915f22c44575181905a45fe45d87d08fb321fc3ec517d870a0cea8bdc5f5110a22a444040cf83b2033c8bcc3c303e545de3cd87cca2eb074c05981e722e7041c8b8c7c711621eba0f8c1d9029607c28b7c1d903e145b60ea85c1079a07f28b5c45d0919) (ReplayFast.packedGroup 6 0x203a438c8931145002e454800a8de72264379486f912e1bca2fac8830be915f643a857c90db21c42be482790e615f2412c86d0af9208e437857c8703209c1c047b9904a0e023c4c8230701048e3dc812280171e2400547938f26002a979c6090d514ac60ec92b0a543196c212529d80c24a8292fc55924bd4a36033928c868310141a05261887e4a72926c40524c109061098240a447084492644c78eba131a10ec621043910262049222a45f019c917478b880e1e2a3c8c4030f214bc603b886a890f100c24340098806002235bc0770d6d45e60ec9178825b077409646fd8eba1bf213cc21504f11db63ad876c8ee31d6c3b847738eb61dca231c40708c507b60ec81ec83df07640f741f583b207d2115c2110455105e20184168d131d7c34442f1842e0bc2267c409099d08160ed82048417076c105420383b6080a20cc403083110562018414a3ef0fa48fb40db8eb6036a8e8c07923a1191e2018646a5df121420c52ed872a0e3c19d52eb82f600a2962c0e5005149de2249276a4cf186c11bc645041e4b6411b526380c6083c962926324cd109e2028505084d4ba600f80d0a14f01b42ab47e98c861fa48539250a54718cc95147cd8f9a0e0443f8826a5cf0bcc0af483d8b0214d23f4c20f07fa1fa441e823708460c6c2828196a5cb117c24952e3a43e19aa970c197003e03ca02ac5cf00a90d4e1f88352a5bf029c07952dd8cb21a0c3095277807a480c8e09276a5b748cc96cd21f0cd94b5e30d8643247d1ac62dd86b0a4b7197c92d48579162215a93bc3fb0c3649da96ac21304c54b1e02d866d258e4b2a969c7c707e94b261fe92c8a5a3481c2cc812b099d13d603c91d289d313d4274441187f61042967c20f046d4ab6107864525594a2e10792a1054a4a2a291c6430a454b3607e808a8cc301d410983370cc14b2e01781ad01194b262848422a48b186492847a78f4e491433552c7a48a1e9a962c121034605da295c5310a554a9e03b92a689cb13942cc526580c64992961c5b709f94b0632a8429880a01b421452b580b6193c95a52bf83560c0444e52bd8ed2345a44ec323103648ca415c62d251d1fce3f9870710562272959c5cb0bcd4a3e278928e904322ec4108380855f0abc1d046df8a124aca355c6290d061b7c35552bb8c121b12959c3fd0ca24acc95cc32125194ade0e1804301314ad691986f1114b1c7c45287f28a071cc419f44ff89fe1604281464d80ce193220dc40308354ace4208422a56316e40f752af8bf21b123dec8a90f794ab61908236a547100c951464d8c9a210491952ab80ba210e421808ca467083c91952a9824205da953c6550d6d4a9614e80f2a5070ff41949271251a21069418840a547013424584188913122423f85988a5714ac2cc52a18c9248b294fc7210c254a7602e864c914b20ac452489f9152227a94dc09f021e03ca94cc20f00b648ce327923281231a0c355408f811e0004048529787f600cc20848438f4e20ac421922ea52b1a0c3624e59837a3962949c6df0ca61b12947c403251d22ae3da87d2907322ac41c453d806614f2948c20f0c9e0ca411b528f80a2106a946c20f0ca208da945c841250608d2326c3fd0c9a141c211528987de174c1035287911619b2446c88d0fe52286190830110362282942c00d003a18dc277841a852f13c40ad4291852e0a441d0528390ee1fc2940c58b091949fe14c848b01a949f630b866c8a471e9c41588432459147e291851f0b3149ee9078884a4970a5c0f5924a8a7b0fec31184d3082114ee29d85890a79478603c91e0a4f3131429c527789aa104293ac63709de484a8c8c4032321000e02c817700060232939c32911412236415888d0cd149c6326850d084549be928805d11161e96046842b90ee1e921a0c65f00da10aa19fc33f071a0d02936c041021a48da902c20d2409228610792668fdb083c1918237243e19ba3d5c0e30fda22843d5526b801a064a934c20f046a489404652678c8a018c11b4425880a1092932c20f02420684190823702ee498e3f787bf91261efa930c07308510c66394872b03290c5618c83850629497e2d885c90bc549760a585b909f9496e2928424a4b316142bf83e90ee106660cc900f035a42fa0ccc1ab0362405a0cac199003206528fdc72b23f5495e7848f3f060a3caa0d4c1a9202e42fc0d0905e8353495c80781a92001495e0d781a320ad495609281588d63007c05f919c8d5b1ac42fc86aca4a722d43fcc8950ff14946321866ca49f099c155524d8c7608aa274c4e90b31492e04f80d084130e241c185cd041109061f383eb04811076201863b0456050c0ab8029017e1072924c3e50671491e092819288430ff4210515da2ba4564367915aa48b20ac44652438c6646fa210c4210ce149063228067247f19b491ec885115220f4916421d841a00dc140821ca477027c0795239813e03ba91bc09f01a946b60ed91ad0b3148d610986618cc209022f5c4030b6216cc20e45e98bd615fc2f44829870220dc4144813914e204a210c885241e10820f9c1d903e5131e26386fc84df08541378028a43b017490e5233864608da918c01b0c2548be328922d87fa1082915c3fd00ce108a914c7e31137224c44d522780a2056a32ec2130cba184a912c6c90f3d488e095851f099d488604587df8fbe22ae45587a0a43f)) (q (ReplayFast.packedGroup 6 0x50769fb85e90b6612daa0dc3df28330dc442e541787720d9c1fc541584ce1a5405c8288a3a701f48e9833aa7db4fb4459541383120cf2a08c4b10bd1503e0a481eca81b049ca05c6f9099d50261dc83f8a80f0da41fc54058e561dc2a01c7d9100550061de93cca7ff0ee49d153fd895e46e29d9c5b1276521761de83f890171fec8bb81e8900b031c8e54579860e2014405882110ba15e426f53fb84ce0a229fcc69b0b561d929fbc5cb0bc94fd635e91fa86f30de418353f38ad617a29f8c5c90bcd4fbe2b293daa7db216426f53eb89624eb29f4c58b09254f9e319841aa7cb054427e53e38c6e10629f0c5b522dd4eae1e193aaa7bf132409653dd8f9e217a9edc4b30bd14eae2da93aaa7b30dc41fc53d782920c4a9eac4c50a6d4f4e2e485610bc94f462b584b70bd120564008814a64b196499253cf8b9a464a9e6c3dd06ba0fe29dbc3eb276d4f2e32f8424a79304cc0f253c78aea11d29e2c5cb2771055e0ab916ea787216426d53c18b92157c2f253bf8b6a4c129d9c5c927654ef64138470a7634ec423953bb827207a29dcc56527694ede074924aa76b16c42f253b38ab217929d8c8510f95219643288bca75f197c21453ad88c616629d5c0c503e54ea62da91c8a74f16d40f953a580ee47aa9d1c3dd06b60fe28ffc0b701be07fc8ff906d8f661f5a7a3d06d1e8e019c0328f169e8f41b47a380631e3941b602c805b00ba41b290dc05b087e1944046921b08454e860dd9246a73f4d7c17f87baa30f01bc8c3539d8ca208d295fc61d00621e843cf91ed0d92083410f92bf075a099c9cc539b811a001c04753998c8a016c95f92cf05be0f443dcc2ab10021ee29cbc5cb0ee14e5603985569a6f136469b5393806646729c8c63b11314e3e322866ca577191490145f38a0a1092119c8210fea0a220b9c603257503863cf87bd0d921e841079351064204842f9823301c205ca9c6c2fd04354dd631d9374a7171f7c10f52e78c4e4b9a9c4c8630a1d4e1e0268416a70b18649c1c02f035646729a2c02d26894e06051878aa68b022c2159344a6ff1a1c13c537d806602329bdc6cd0cdd4de62cc8127099d4b36016805725994dde29391d2a6eb014c20d5373805a18fc08186d70f4f1e9c04553718a42146c2cc413b8276087a943c42b250d4dbe15292be883b1074068536d833e02329b5c4f10f21108631f86d708414da63168898a5f3014497c4899809a2262413c851104d4d9e03c91cea6bf0bfc9af536580ee473a9b1c627081d4d8632a924ca6bf189410f52b98c4e4ae29aec45d0d112076172833c8f7720741a7413b8f7604ea9adc64b04694d66325805b02020a94045922504694d5e08980f2a6ab07049055353807a0bf410f535180c60c84967523f80ce191430d8433247d4d3e42c886ca68f00fc2199347043d4d3699f8886a69715fc29c53498bee47a29a3d1ed110e49429a2c88b0cdd178e2c485e2a68719149a0d2050c3a220299fd1ed043d4cf623284b68f771eec3f1533b8642499a99cc149266f0f0499ac5bb22dd49b601f861d0cd6221c8e691ed081e4834232827b24d94cce15a80f2a5cf00fc208821f09a24b9a408c78910220cb224bc05b259512462488583092d4c4636492a5251a007c98852a58ca2019c36492a504694b1609292c5248d47068e0928aa6630f9c19e44ed8c8648f2272c4ed09c905ce09081a102e54b2603292c8a65f208c43d532d824a470a13ac2750c254cae285871e81431a1c0508278a41311a49045329989e4c9e0b58d42a64b46f439c5323870e07ca956c06325594c861ef83f8a63f0d840ca531d8cde4c6e442920f245d4c661f793178ba6461298ac61b0cd94c4e2d9848ca6230c6c0cb530f8c3219b2945c039251534de3118410983f307c620816b1a6d307e0b7816d183d4c360b78422a617221436492cea61318b420c53078b16179a982c3bd22dd4c0e1f08202a0a7414c84b530199b605c465c52ff8b7607ba97ec591091d19c63ed857c8cdf19c42f6866ea5f717341025053a136142482952f989ee464297bc06d23d54bd603691f2a5df174c10552db88be02a295cc46b081d47068e092b8a5a34ae430d803d110e473420852bf8c8a08d295cc61b0cd54ad632d91d4908348bc420928ca51711ac90446f58eb21bd43ab52838c661062938c67b0e821d1c37e8612a4df02ec014526987ce492e2e69184a48b16d41e081f2a3c716d40f751b98b9616cc2f351b18b1213f2070c0e10f1946be8d592d08fdb19143f651a580b649a28cec44124dd1076108841ca2eb07648ce48bb876645d2458c64525b522a6324928a913b016c44e46df80ce1b7a453c21323c5228e1da91a49133100c9774897887a491244ac3232569224e02d92be9107043c925487f80ce4a0a43bc3fd24e10cc603392b8841b083419841e583a607920fcc1d503f107fe0ea81fe90eb16ec8dc421b841a086a10fc20d043d079e0e981e683d3074c0f441e383a6078a439c347236107f60ea81fc8473083c11c4233841e08ca211c3fd084508d61078234906f0fac8d74123906e048a40cc83710311f6e41b87da8f9f20dc3e747b7906e1eda42ec87f10b9214e43f88528f2721dc3c94851912a2142424c89510911ece44a87b29013229c40448239162208a3c4c8b10f112136458884c904b22ec412480f9176) (ReplayFast.packedGroup 6 0x36d2a96c1ff0b7a1db2a95cc6d29a22eda4acc95918f954a60bd93deaa4f326ca688becaa4b2f7ca688c8caa471574262925ca3470b74410432f87ae07fa153c1dd05ce468a076c2a706fe0cba075c0ed01d508a6114814d06290a360a9828ca9bf037c1eb94deaa4302cca68951fa87654763fc87caaa3703d4a7b8fcaaa33545ca074959a9a22f2a4abc0db0d7225644ab949eaa2f461404f94f4a327174c8c9551590ea1f4aa89c3a1230a544605294f4aa1f050c0a98028aa1b0f2c1e68c10aa17037c631445f88be53d2453c8a700e24c5a957c5f7255d4b861a58d3ea35b52b439592e0950b1e0c5424275872a0e1c1cd827481d703ac0144a87840e46b40cb49ad8b4e1d92174c2e90df926a64d489ad0c252a165428a870c2554263498c9481ef0ba438580f680ab1ca402a550785ce00a2a82c70f0ea10c9e153832703f121d63da94d08e6b0f042dd91b72356184c17486f9074254142cc47338e6a1cca0abc5bb0782055c43a916f106e1ac40a18028aa0b117422f8278aa0345bca8081f284eb46dc13a83a0aa070f341e48c24a9ff0f2ca7f550180920352a7fc3c9197953f606f81fea9f705c40fc54f9911e1f82a7bccdd01be3142a7ac207230a01bc0795181a3020fd2970c5d307de52b410391850e5201bc97054f3803e065aa78c6f90c2553be03492eea9db151c82f54eb82ca0cb2a74c0a504f1539ea568ad501b51dd62e983ef0ee953963608612a9c71e0c6dd47338e66184a0a2c5b90289533e34d94cea9c309c49ae54df8b8a07faa6ec3cd03fd536e06f94d982d607e2a6bc3c102ad53560b894d38b8a07f227fc15109fd53462d79442847f184c397823f06751cbe392872f0c25533e05b8288a95f214c3fd533185ca4cc2a54c3c122dd038603180e0a3ff0f5c8ff441d80a61072a47c439291d51ee322947aa85f101ca17546580b65192a33c43f28cd516e01b945a884310e421053478c4e4d1a933c44924cd4b5e21992d68d63003c35854458c6e5112a48c5bf295d51b630c946ca8bf1894a48522d80ba48b2a09c3e9282550fe1d8943ea85b1314a1653d7805e517a9e4c3c127ad4e6e1d793c8a71b00b49cd449788aa125a9b7c03b27194cce0899332a573016c9b7527f806e4ae20ebc04d24fd048e0eb81229143068445054578766515a9f2c56927c951be1db94a8a6c700fc9b1539d80ce4e7269bc07728dd14f6225853c807b00f469b53a180d64e829fcc3b527f1055e2dc8156a6ef01dc9bb525b880a496a441c049110521de0328876a99b0f84925487583b221d241bc1db106d4b761de81f0a447014c9114b5187c62d4496e8770a8af16b4a2b54cb8b5a4b4ca2b4145a2de07cc04f8144a993169c09a83b703c9531e11d9248a98b1c9439786a2a987172c1f48770a98316cc25785e0874f0e9c1fa46998d2a1a62a22c4150b765112a5fc5a92885528e2d694a2a97b1c4427e54bb818a503aa5cc0c7256152de395833ca96b1af406d45138a2607f2a59c1ff20da0422a58c5c502da07f2a57c543235152b62e983ef0ee14f962bf85890e224f92a55c18107ce0ce2a54c5af03cd529e3948752a46b01c491a54a58b7607caa51c0b503cd52861f686bd0edd4a7e393929ea93f0fbc2e980db0ee21aec94f52ef87de4bbaa4ec37f079252641fa549b8792099c1fa838129330c741535497806218748ce52e7a39a47b49735495807e189c20854938cb61b0aa48c305043d51ce3199472a91f019c210548d801a47a2a45c25306254b8e9718234a9130c8411b48a980ce22a29a9c03f0c4e4832918c01d24611e969a981ab0f4a1f929a9c62726a52a56a448a95026a2a9aa44c139026e2a423dec7dd0f7a05da03cc0790aad521e30d840ea90b120c323548386ae0db40ca40f981f2047214bc051052d4c061529301181952060ad831695ab1964362413b8c4a0c1409d47df8fbe4812560cac101722b528c7d18f241948b621a922ca443488490651c18c961b5c22291c0a8ff1584212547d8b8e07faa3dc6170cd54dce229861d26e50a5e0ee81d9052d51e60d38509243551a6319804728d150fe09b943ea52704d470c46838d064a4aa3bc1dd03be100c0238028a8eb399421a8e6a8c93192490e544f809e513aa38c63328e151ce24184ef08294dee445937aa8e3120c048546f83ba076c2938192a8db1904336546b8c6651a62418418a8cf0174a32c1b10119518e30086aea8c31b3c334545ba8b60872a2fc059033e021aa2ec46f089a103aa2dc7e508564e6aa2cc69118f54aa602c819f2551515e05c81e68d471a7c3518612a8ab204c41854538ebe1a142cc54518b464f22a27c30d287145ee201840709191a6634c868d22f551361f385d1031e081aa25c5a3288551261f381810405060e2e88183040d511e1f3818d0405511631b92f908360a3606581f4850f0a341bb8286a85b1574a165443876602cc0f346e1a2723db421a914681231b840485441885e111c7a7543f8b4e1c143b29215287945ee8bd866a8a3b14742cc543d897a151c26f543b874e4feaa1cc639045550de33e8756a86b0fb4a19c7290b9e1dc2958c14b2561503e1e0940ea8631af4a14542f8052183423154138e6e504aa16c14b09f550ae2e5942987da1dcaa13c5b5233d509606381eea84715ac9ed542187c6505aa0fc705060d))) (q (q (ReplayFast.packedGroup 6 0x1a5e3b086971fb65114a278fcd1f8e00fc9a3821f1f9e47b48f088871f9219143344b79a4721f9c66e950d180a03ec0508c8d01ea53dca8d84b50dc63f448fd8c9525c22de264ac49f1b11323607d80f529ee3f5c34d8d9a980b0284aa38c05166a325406f8c8d010a127c3e894b2a7930f9c19d47e78fce35a2929c077032d48e66de87e70ef635a28edc3b50512494c3b243818702504a8e5c77b18c9468ead18da8a0db17142a395688fcf078c1e0954b0fcd214e2d586910ec91f9e16a81e3078255e440f87e72a8e078c1e082d52b2a555c1fc95792b1e0f7442980df04ce07540ce80fb076a55540b594991f96415c037923923b607b23f3c2d50fce03ecaa381e3078255e40a493a32672503ca0b838d061e089412a80d5002e007cac543818fb20e02668c0ab2395270e9e4838d282d220e2b7876490a7504ca6d8d548ff7099cad14105a0da04122bdc28904661fec2bd885308e91cce06b8f9c8433547414441e397da334466e83cb0752074c399959b0166099ca68952103c620843e5877b0ec20b743fc8fa123460a0c10c831511063f6c4e18dbca9fb0d2c1fa4cd199a235a26aec06f0321078e1d987c50fea078c6ae8282a3470ecc1888313043204bca7e4cd199a20ee4399954705aa468c17283110626086409783b72a7e46843e587f92a92565405982670505468e66882d507721cccacd826701660ecc0e994d10f8a1f2c3fc8283114608646a9831107a2468aa9fd54b2b2d53f6ac981e29abb04bca7e4cd187720b54aa5955697bf0f44410495781be553a399d5a10e662f544ab89bf8f062fea4abc73301f656845ea80a1162e26fc5ef89c30e1e1c444ab8bf50aa63344a1980f50ada3f4a668c95707d254fca8d49bf97aa1dec5fe4733ab42551c07d82db2b425614ad889bf2b36099c05989c303a65344aac87c50ffa33441e587330556351435991fa99a335745b149c381ba4c64a7b49bfab0a551c4df89c3167e31b40598cd1010a1c3ca4f94f72ab156c6ad095afa5d635a2a4dd49b198d56b6643877b195556ae2349362ab530f848c255a78956042aad2c8a31b75568e1da93f924a6533aad0d5a107c25022ad0c3b92a963374aa382d52b2d567e1e883d91aa9553e1eb917f0ffa07fc15585bd2a9d0c7618e8820ab3b099c05994d10f8a1f2c8bf87f929be228c6e4559baa8e326a3c7c78f0119565eaca958f103e565cacccbfd0eee2feaacbc267016653443e287cb22fe1fe4a0988a31b99565665587771951564ea8e8282a9331f4c3eb878910025262ac8c5630ead54ae5db8c6d19d654ac2d783b70d26557e3e7955eaa7754eca68558f87ae0f64632558d83a61f32a9cc6b92a710a1e3e587f9050d562e0e881c70ac6066aac4c4bd0a2717142895171a2e2042aac0c5a92b01561e1e994b2ab0b02846b455838b520ea4ac0c13503c955fe09a943caafb181430586c2aaf70054013815aaaf30f841fc55778b1602f405454a3876e528aabac0f51f8155ce0b68f14aa8f551c1648d68aae30edc8d0556f8ce61d5aab6c4cb0e461c2c174556b8e3605bc7945569897a144aab3d17f03f155962198f60aac70b9419c54ef80d653baab0c4a508e9557e45c8764aabb081c03791848083010404c555b801e03baaacd46f22e20412aabcceb0eee33b2aaacd530eee3552aa9c80f0f895546172872b0675553e35987729abb02146ae554d80d6065aaa5c3e307f1544e2e99512aa931caca565547859a538a0dcc553037146a62a391a8aa8b1cc40c7833caa8705ac19655418b8e4792914d2290e0d229e2e983ef114d54fe58b834b17950b9e1738310a337174c06d94ad040e4614359871502ca03748cd531781b64c5c35980dd055554f6a519443192954ee455941286ef0ddc1fa55398d3e4d720a8c71102a20c52a9bc70f044e0c52a4fc0db0d72527aa9ad52f19b9397672e8788aa671f4ca6f5531a5a6528aa92c2672a4954b61c7829aaa4b037c193551b81f6546aa8cc3a9294502861b680a0aa1701a403781c88143538c16280a0a9fb086418a54b7842e541a9f4c57f27d1526e3bd8cec81430284975432783aa45fc3fe83271041504e2e394fca5d71dec6de517782fe4baa672cc6311463012399c3ab0f8a1ed48bb87fd105e526a142c69304ce0a12372d50b19d50aa63c18cea8143538c66e80fb19ca0b3415494b701ea53dc35d82e5282610941f486b90eb61b940ec83c102924f241d091b7061e028413c863903ea008c39992588dcb3f3c37386e518a23f447ea952f087254643e954b787d20b940c094b68553337467282cd05523514a9695250ac61b943ab5525a9ee5492a96d4f70e525496a969534aa331ed4a9242a9a9fe0b3467286b301f6174c1f795191a8a0aa466e55278e2a52b2154c3ab2a4e326c5f687c50f6a099c0e987fd104220bc154831d07e933968fd8ce4aa5b54c44164ce581b653dc1668d4501b653fc672952d0eda16f4a998cdc8f331e643eb5533875654dc3eb87d9100231440ea9532aa6f07fc628479b820e1e6c3fd552d99ca036ca7f882d22fe54dca968c10aa6f20b48bf876d18a2173ca974ce581b6339466e87292a6b0eac62881d52a5e1f5c3ec88012a67526c64d5531a2fe54c2672c0db29fe20b48bf87292a663044a7d8ce4aa671ca4416917f01b654c6628952fa9be) (ReplayFast.packedGroup 6 0x2bc076837302621f4c3da955f234235c409785690d1e1d5a098c37301be07e4a6f81651aee158c3ab825f039d03b661a8d2f07a653bc0b181f911564e6a057c0df1a5e0f4c16f8a1f143616bc1db81d30e2a1ca46bb94df02e21f4c3eb87d522fe1f643da88af0f122004409882d28de4684134826b01da0e9c0578131060208c41178793056d17d614382cd182202841bf8cf5182205e414382cd25da0aa61db80a101f61e0c15491f706c2318c3728dc929be1f4c07a951b0f6a17d4aaf91a11b8a04bc17e85691f8e09540e852ed982235a20bcc287059a30440bc89bf937e2f520bcc287059a3044050817906fd099622e859882f30a1c67a8c1125da0b341d781d307de0284154934707a20b7c0bc82650f121ffc98b4179a95a1c841f7875b03b6174c1d0817905e14bb6aa48cf4a4f30d2419651c7a38e4e6a8ccc3d105be1f32893c347079a16bc1d78e5da5a64e6a6a9c3af2abe471ca0f4d2185da0cea266c4cd0df913f627d84fd0e1a1062602c6070c1a1b0a0bcc129040d05d62e18c04800b05e4002817497eb04dc5fa4cf5982256ba675c5f90d9533962b18c798e621d5a2fac5f51a41319609c953e984b03cc1054c1185920a1a5e5c55b24f12e3e1e483cf1aa926a60b681b492af0d8419d486f887e19448d2471982723e22347c25f03a117d66be834d171d130632a861287e70e1419e43a787ea46646974287850e2fb215bc7650d1e17d438c84c110dd0a1e64d8287014253443e287b522fe20bc15b94e307e6255ca8183a713522f2c35e93211a892f2ea6887c5076e02845e58cb12a4a33d25e5d4d10f6a20bc1d387cb0ff202cc1db8d52935330641a38c2492af0a1c15b83f329c60b141f494d10f6a20bc3e587f90f8a45fc05983b72a1a0e9c8fb89572a6a0a0c608826718f10fcea7183b729a21ed4417877b07e21f2c3fc80b30142348c63283cd074e0a0c63c82c504ce526a15bc28707e60adc6b483e329a21f148bf943318a235141e99126856f0adc4acc2d51ad10fcea6887c522fe0a1c1f9895905aa30d41f4872b28665284a978cc692b335a41f4943312b20b0466e4959a9a21f2c3fc80b304ce567467243f39ad20a1c16a82b7ab2e555c16087c2855f0fcc3e44287850e0abc5f680a11a260edc4ac82b7179602cca6887cb0ff226a4a5a8ceb29fe354e141834718f2099c65e49a992b226a415b4bcb98fa0d1c64349a99ad21dec264c3471aa90ade4ac83b70b5e074c05083c503b62f2c3ad83ef296a036ca5686bb0d721c8415b8d5318fa321c4d482df07920fd4416882f10421ed4132955f2a7a0e8465185b705e215a43868413099213e26a9d4d10f6a20bc67594ff074d33ae697954f198d2f2e4ac95ad29a21ed44178bcb058a526a5e5c3b72b3e099c1fa8c7905be34ba5dbc2eb298d2566aa495ae855f0a1c15748a3856a0b6a1bfcd010f063482157c37f114602841e280fb055e1f0a154c2a9198d0abe15782da914702841e287c3056f076c3ad83ef0ba64c6406d9433040e55740cb81290742029615b80a486ff55243e14287850e5524160837f05aa56621bfc2d511450a0e1bf82f50505228e1438c9b29a21f2c3fc80b32a92555c13395a4850f326caa283b505820dbc1f0895905be0b541438bb717f6566413383d10d26036c98c86b301ba0aac3ff87f7115e1e2472e82850ae60bfc3b2428785be02cca6895470f8a1f2c675952b2aae203c3fc85d3295a228c14382070e2a0deca754959997a2f2c4ac826701661f2c3fc88a305aa354a63cc3b503a61f34a68428785fe0a1a263c2ed0e12131a156c2ad25d9255e0508cb118f254ec60c895729a15156a2a8872a83f04e4a0f55858e1a1c2435f5455a8aa0fd2ab4c70d0eb1255e13389570f89557e1d785a9027207923e3c7c729a153561e994d4855f0fac15780db295a0ad437d92ef2ab305ec1784287816653443b08286aa9f0b7caa3c267076a53441e8958caa8b0284689553b81422f146588c1918f2348cac7953aaa7f471c18355219a461ddc690551d8e1a184aa89c5af076e557ca3754f78042004c06954ef986a2d8c0b58d2ea9cb04d4784548ba9160c5a35fc6bf29c9536e006815aa9333fbc7d780fd1ed551f600b800d01a951162e383db03f94dfe1ed947ca5c34dfc98c40a186d64b840509405a9c635a29bfc2b501b51f1e3e383a6a68f34bc3c18d52a6430f4ca1485cf224d028616280a0a5c3028496dc3b9264148e603a82b8855f076c3ad82af01b5369e34d8da684e709cc05f92daa3eb0f241fa51db84b20c52893d4d51b69366e34991da992b116c24a46318c621aa2646c6350d51301638d876a847f0b94387870b047d2de630086a8831b06340c580288fcf012402583148e6b16dc8fa4697801a03ca050c36b01410296052937e8cf31f541f9c07f03690a361f3954481431f9c05094e283c70fa4a0240a18fce028491c875b2a8e078c1e081d901f60fcc2e983ef01b652b435c86bb2b362de445386970b761cd433c822704c653bc146809896f307641e0875b07de0b94a8946978dc603ec25a8d451702366c1a5869b192a449a1f9c7e72472078c1e08b790b7652a40f980ab2a36566c1f980fb05e63374133954729ee03d470494d72a1a1b341e0867d1faa1a5ca1d8fd704661fd43fb86e30ffa20bc8fd949d1a89)) (q (ReplayFast.packedGroup 6 0x570e12a81a508820d3cad982f324453b8612a866f1bce06941a7808d1a770bcc015822a998337547268e51088247e21a8c75b1982570c6f58ee1034a11041a8877b1a75570e3ad95c31aae1b543c18de7034a0d42ae1c38b07261ad43bd83f91a6133063ad8cbf0eee3302ae0cdef1da210d476155bf9bb63a4421a8e8eab7b3a347218ea310fe3ada679ccf31bca3b1c21a8eba99e733cc6ef843f1d7133ce218844b1bc11fce71a88a11ddd1c06ada87011c7e3a4470f8e9d064a14341808cf28e030c8c3808e531c2e391c30c83010de21fcc9464701a55a1fbc43887010a1a3b3c4508e268e030c8c9328cf30e3e1c0471955bb8c764a3aadcc65f0a661ce2adbc75f0eba0844201863b0c2556d632186451d2156ce7648ebd086a379aad8c5df26e156be31b9182ab5b3964a7a541782b6505c0b055a58c3610cc92852fd877a07b2369c6d30d020a0434e45018b6e4bf428052e38c8a4b8a14fc3cd074a0b7c1fa829f1059568609a82af2b01567e1f79416ab3b0f8c3b8559b8b9a0f841034707872e0e4419c45318a624f2a2f8c5f10e0d206e40d928cab3300c49cf559780d20262acac031011548ae328922aab271e0cac7c7771ad944a684c91292b1b0c14814558b87de081aabcc5b32781556e3bd8dbeaaaf16cc9fb4da18b22160c27c4ca5994a1a6c6d053d58b924f52a6dc01929b555561dc950f07f155462d884f90b1217928c1c5b10ab2460aaa7d571115607f2aa3d39b115652c2aa2c3ed0edd550e32a842493870d5caa8436786ce270aa33c03128cd1ac60ec86b0a9f70f4ca7d4ad586be2b52a94c3bd2af1517e0a09528a8a300eca2f44cd875e5142177c2ef099954fe01890988fd3019c3f4531180de4c42962c06f258949c633a9270a9970ecca6551d380ee474a65ac3d5196954f61e783cb07923302a9dcf59088a3ddaa9bc31125f20c3aa9ac383067954be32f873882a30db40a8552b89de0c4aa92c3cd29610cbe06f832eaa4301dc8ea551d802e0034068551b809a106213bc2770d1153cea788f5929e63ddaa87c38d07060c42a84c46f1f2d541e093815aaa07113489b54ffaa1e45baa78d4f1227e10d48a754f388663d8aa78c441089a44baa77c05d25ad1f9e3f39236a9d7191c20a87910c6e0c52317c62b0c5e0c42a31d463082d52de316841aa937526c5af854b1add526e2a8854316c1518e1e08153009a07b2a2ac3c1296e0c4c18882112a1d4b5610892d4972b02d45ca542d8832004c309541f85ca0fa419c54138bee518aa04c00f001a03baa02c77507de01f410353d9a28a45642208f6aa777425414090c2a68f18cc20a5317871a0e0c18b40ffa62e03fc7cb80fd1e6903fe07f81011de14c860aa81fca62f3f447c381031df92e6e05b80b317354bb60319488a463180c26752118c6a0c525d1c0b51745468e1e081d9236e541c1d051a1818e5292325c64b24c9449e2df850e9cb3005ca794dcdaabe22aca6a4821803200340b0429f87ae075414f47098e125472195c3830ee1082e0ed833504150a7e8bf880f104207e414f832a9b931a4ca1f4dc5829607d22fac3d30be9369e2dc942c8f4b00cc3d24bfb82f22fec3094d7d8c2600541154d7780d2556c04c4d5d80de064a057c0af2809318e018886e866b0cd41d0423398c63572057c0af046633d61de83e3050d33ae1b59536803f007c6544cd18192051c0f64ca987de5524a1981968df7058c1784335866a1bea199c6db1edd08c61e48230852352b41de957907de174c10383332aba4c6406d81d90eb61bec1d080a5052207b4a198e588d2f003c34b4c65801e00340784c63803e00640774c11a35653c42cc4bfba462008c0774bf5804203c237dc12905e31bec1784bb7875e2eda5e5c373039d2ede2d493ba903f16ec0a3881e95ab05f45db436586ca502250dc3e127b105d61ea8174937f037ca59495987b2504a441c13317e921063988192845f0b7c1174307874a0c1a40fc0cb03dd1e561c381f484671e541194803a8fa01023ffc65f2421117e2c5845e8f73127c0854763826e50f2372c085108108ce4ac82328d1f17dc67545f58faa204c1d3457b84ce0eb43c443a785be0d24aa1437f87621d9215bc361298d0a161a4830684d71b1c3324233815e0adc6b482c9015e0b04aca881f0142555ca9083b504ce563c06f823304d60dfc3bb82852802468c6d486d92aaa1d8c05b82df0af508ce05782c12aae563caca8267076a0284a90881f03aa0dfc34994012aaa0b7c6688232850b1a4c13383b503aa1ee415587ff10061fdc45787d9050a07fc17c888286ff207c05783bd0582555cac7959504ce0ed4050952103aa3734a0987d30f120b7c9e69554856f35a4154c3bd07c20a1e1b783f884d709ac348950884d7369c65440ed868e4602057c2870576304414380af17aa1e0c1668bfa815f0284689828719ea304405792ed059a03b416682a8815f0a1c60880a1059a0dfc057828707460e0c6088cf51ad2174c10381650ee21c54166954929fe08c49a3426988ba2b52118c34728a908be1d78c652abd05e6010801b01dd058e00f801901e502be14382cd182202bc4df41318e522f2a057cc11050e0b34050837f0bea30440bc8287059a33d405780ed8f064d1c6318347224e058c1b9951a815f331c61a80df1a5e0f4c6be85af076e) (ReplayFast.packedGroup 6 0x88e01681030115000e12a875d07261d6c1cc833904ae000c6ee8e8d1d56390c02d864504463adc13583311d424c54445834f08563a8c679865f034e1ce42928ea8869f191402d888511161b24907842b251a108c0b78cf2866309546ee82571d5609ac02d875f0b2e0e7c2c685850422100c31d87ff1d4613b4adb86591d5e163410884030b0a1d7c2cb839f0c761ffc751805304aa377412b8eab04d619141a78eb306620a5493e8eac869f191430c948f0cd63a94367946b1d590cc62c68211080616143af8597073e18ec3ff8ea3289e388c01794790e7a3aa2135c44d08823a84751865f2b6d088e12a80031bba3a3402d8e4304ae3aac1c5839924e61fc4364842b110a088c1358455089a3aa475095bb244654ac9ba426ba8da3acca278e23005e4db2111c25700063aac7468e4324e61b24442864504aa377416682951d5a088c2208ea30e0247e475742238c2e3a3472192730d92221438a86452b7a19ac38086cf1d5d00ae016861728b90016237840e8007095c12a875f0eba08440018715066200ac74b8e4d00b60c8c3279299034a1fbc3f887bf085609ac75e8033011a56cc202889d05e60d3c2138223000a184a213d43904563b8c2fb85f311290d3e006804f1c5a109c932426b84ae3a5c94c87f108561fbc3df81a506461c54adb800524460bcc44e400584ae3a5c02d875b059a0a4c15d82cb1bfe00b404380fd1c2209ac07a807303ee47ac28280048057000c198839907260ce4015834f06a217bc71f8e99064a069430b86cf10fe2d6422a844d1d2a3a3c2b493748bdf0d3c320833125321b2444291f906a239da1a7c64106621b34166834f0cde19a4229844d0bde185c29f832325321fbc43887690e3914fe7498e8f290a3a621a7c8851112222c364865708564a6471f8059064a06941a78cf305e6488c747402b80061904198871504ae0e641c9833910ee00ac166853f1c7e3a6c02c81a50dce1b8c7498e9908a6185c33587511116513c2158e1f005e023229fc02b10ee190402d92990fda1b242298455089a110444287f30cd2185429f82f3113a069472886e71c9114fe3af875d042214fc9118d7d0cb63b02015c87706a2323430b8e4f00563a62646c6410cd22214364887f2532330474d487f90fe016c458487f9c7e0c9469c48778c821b341a8887f1d3238fc74d8617198219b4442920f10ee3232660c441191b1c04748487f8d9a0d44320805b24661b24442802b1ca2393c93e84410e02391a1a8c75f06a100ae02d92330d9222143f8842b0c82069444e82f310fe22c4046938d24fa1854015822b052a0a4c700487f834a2274179805b24661fc42158cf308aa11043f9853f0e023b049ba95bb09de38c44508eea8e031d7c3ad94928a7f1c542c685930a7e3ae49ba84d109e213bc38047f39d8e3aec76c865b2b6d0cc612b82551bce376c6ea864506621fcc31a8deb0cb6378443f850d1a7610f46f247f3a4e61b2444287ef10e20c8c32282550cd217bc30d86190e3e377c6f6850b26ea13bc6f246358ebe1b343678de906a30a546464331a4e61b24442864504aa1d7c3ae875b042256dc6ef861b2b4a19a46f086cd080a184c31a8de90d9e1b0c6f5400384ae0e641c9833904aa1d743ad80030662379c6ed8dd51bde1914956865f0d9256dc39c88851bbe14949018de4866310143af85970eba0e7c2c685850eb608441988e971c7e3a7c02c81a50cbe1ffcadb87390c723a3c2928e9d19e63a541a887a08663016c198863d0cbe3b9472a92ad034a1fc4364842b110a33cc7618cc108aa4dd476e84f109de1fca679c44d26f90cc602d84050ebe1d743ad82112b6e184c30a8639066233cc72587390a4a3912725d4891ca93916322805b291219b47228e531c960d444434cf386621d743ad8e4d1dca3af477181a50e7200cc04685250f423b541a8d1cd0a790cc63ae875b06623b9475e87390896149476a43318eba1d6c22a844d1d863aec29287388007095c1cc8393067209543ae875b06a256dc00195c12b7e56cc67987392b6a14141988ec98882113475c433184aa34ec6f040039e8e0cc40018de71bb64cec6ef40038662000c77043318eba1d6c7268e551c8e3914ada87390a0a108c93d95a480070c840d2800306624ab476440038eba1d6c3f787f10f7e10ac001808d0a0a00cc39c8ec29dc33a5c71f8e911d1e069430d939286a309547a382570c7a0d4474b8ddb1c7e3a4474f84410cb23a6c770879f0856483c44592c9261e3a5439e8e9c9dc30694220938d011a37e4019802f05263a3c70f944f1d3a186421093911d250d4631e82551e8e095c1a886591dca37bc72a8ed108824ab40d287f10d9210ac4428cc1a71a02349878e05005e3bbc149944f1c690d4612a8f4704ae0e641c983390cca0d441908dd51c9a391c22084ed198134ee12a8de71baa10cc9328ddf2b76374a1a8c63d259e1b2444287ef0cae17dc12b82550ebe3b846608351053a0aec16286a91a76570c6f38deb1bd247e630b94609a7718f412a8d3b1bce49f46f44d3b8bee18f40d291a51a760d3a770c2551d923b348fc8de1242e113422a8ec51d723b1c029946b0e7a3b2c6f1c7611d9d0d4631e92cf0d9222143f8842b0fde195c2fb825704aa33041a886cd059a3b84ae18de72b4a10e43348ddf1bc6185c029946b1bd1)))) (q (q (q (ReplayFast.packedGroup 6 0x43422f9c42f088a437a2f7c44d2ac9176629f94a28b2f0fac103453f816a4ec229ec12f2ae114263e4885909b913b623690d289af37dc8d544d58eb6172c8d544d381fa021a260c0570202114c045442180b21082213c6c9241e4c34967442380ba00c4910442180620694046441d8b9a1792208c3bd0289001630f800486630cc487890e708724372207d05f0bb241721cfc39f20b6142c872439f8a12141c834435186a24044269901e86a3135c26a90d686630cc4874843d21b50cc6227843721bd0c363b48dbe8073016c971400580720012030c06125ad0a4e442920f0c8648b2135c05d005e06ac04642279b1a1ad46c542259cda376421a8e6684433b246f084331bbd014e34086cf0d3900f602c81a519e500061218253000100ae092944f0eaa149c0df92528003095c0008e7280071d7c3ae840509810006730800304aa014c0158ddb1bbe191430d923f1bc200f4000805f1ba201f46f78323044219a431a93951bd5088612a8def0c3619143ae8887110a473444f93a50a0a149c38f8de50de2112493b8ded0822374c31c84208097012c149804f821e48da01ec255247e3784322875d0eb600f444286c924664b3c6f7831b2b7100f612a923f1bc201dc30d86452576379429386690c6a4ad46f5402b80a600ac02e92d71ccd00ae0298e61000600ac7478eb900b600f494c86c9110a013c22a92f11d75013e32287ed24fa1b341a88ebe807b3ae403e8ec280573984001861b089a00ac110803d239a221c336938f044a56d201ec0031cc200ac110844d0c3600f4215888b271e0c3201ec0031cc200ac110844d009e0cc41138e9d007a387a113c44d0c361d743ad805b046e33cc18d81ab09da389c294952e809f186c019844d252e13440018e6100560884108804f024a0c3402d826b046e33cc18d819d02be089c736875f0b2e0e7c2c68585080a494c3ff85271db90c36748822580fa3a7a110c44d0c360e4c1cc87150c820cec3368887110a473436492991d223a7403b853d007a3a5470f8527011f04940df81968057113430d80330ebe1d7431c841d0c8219b4443888511164734364842b252e103c94c84d108ca1c4c1128221061a1abc70f8e99035600ac046808f1bf2015c07d92371c15107631c844d0c361d7c2cb875d073e16342c28211083a101430987ff0c7a19b4443888b239a10ac94b8331084313441868712883b113430d80331d223b449c7888b085609ac39e8ec686633a7c71a805b035633ca029ce610662107421185ef0006014c09284410842109c01685f30c2e186476d8ee90a7e51922f9c02d08824e3c8ce888b033a06c421587e9259a01bc70745ef80a613dc9ba4427884e56dc30b86191c063ba4149848b2825109e7308331083a108c029842108824902210c44100ba56dc74a81b1084e00b46fc82932446513c74e8619112e2214445920f085649840478e9f01f6196474d929d0842382c74984850fcd109e74a81b1084e467414a8619289e3a72029c44100ba014c74a8e1f005e4b2c213853f88564dec1a8405389da110402e95b700a6210c220802f0a7e38ac71492a30c9a38bc71a86170cb2523c718405389da1104adb80530bde00bc29f8e2b02320a4c242864d246e38d47038659115238c2276c1b1035638aa1a9c35305b5109e74a8e990362185c8ce442386621074220805d0846109c1a78e9c884f56dc31e923d261d108e20e83312b6e398400184230cb214a439e95b70c7a0e2c1cc95bb2916488c166829505260b2c276853f0bde067421345ef88824aaa29fc02d005e37ca276ceeb270a38c2213c4411152109c987888511164c442158e071be206ac9c644279c663ba40d586cf16e1108e198841d0882107cadb863d0cce39843328423069e3bbc98d930e8847110402e875b11621fb430b86190d9a0d443638ee90576488ca2782f31c5e06ac44e441d866209547308ddb083a0d3c12a838b073237b49ba84f12916488c14a87611bd1107612a95b71bca10f43268def0cb237ac31a931c8663095433383311bc2163431d8211080616143af8597073e1ffc3a88757069f13bc9ba4331ab6e39841a7841d06623a44765805b052a0d44a0986eb09163b146fe845302064d12198c41d1cc2199c31d84030ebe165c1cf858d0b0a08443ff87570b1a18ec10884030b0a1d7c2cb839f0ffe0e2c1cc95bb26ea13bca459223052a3a641989104883b39841a78003084e01dc43595b70cb6163431d8211080616143af8597073e1ffc03b86170c7a10742118e5a883b185cadb863d1d3e3bb476e805b08aa06c493e92e311160a942158e13092e4e340478e35083a3812213c6171cc20d3cadb863d00063a442118ed10cb23b34213888511161b2421592b91c1a01bc2768ec708aa06c424b938d011e389c6fe841d81f60a4c04f841c89db1cf46f14427ab6e18f430b84231da219648fc8ecc8847223494c434fab6e102c3668351069e3a44765805b0c2e1b3c76686591da222c422a93750fe613c42778e2711263b3a1a7d5b70c76100c3af8597073e16342c282110ffe196c1a78eed0d9e44121a7d5b70cb6102c1a78ee71d36185c02d88b108aa4dd43f995bb09de38c44498eea869f18ec20586cf0dae14fc769929911321fc47009375085600b41358ed72b7613bc198ce2f11263ba2135c45528c9) (ReplayFast.packedGroup 6 0x3f740808f40947b1cac8fe4a3b897a16fc2884a398b6612c42f34a35a77215948d847038b824c842ed46238c460fec9a9821f0e061a6200ac015230d104600a8410945f0054a164a19802a53fa509c01528a9282e00a91a28e130054384418d802a0632502c01522ed08fe00a823e8d7f005435f49ff802a56120abc01502ad03ae00a80ea84eb005413a499b802a527a0a2c015028925e600a929e92eb0054a62472f802a1cba4a6c01516a1250600a91d68d4700543514925802a4b1248bc01524e109be00a826e8cbb005432e4613802a184a014c0150051242e22395aa8533191402d861d00620a64967890b011a0d249a6938e9217187494342998c8a187496c404f8532013a482d1e90c02118a46cd1cf001a4c22449c05b257e144a446c5cf0e521db22f8c6190be24c3a421c101243920e609281bf0a4e494c03b924707ce4ddc32c87ed86ae477a38bc7171e6610c47984717889610fc865465989e206fc996464d89e2470a30fc047082d184609281bb00864b9a305c63f0e2e47e2302c60528b231d2302c69b0d26343a2fec693147517ce0d08b43163a05c45a44223a4fe20e4111451380b6565227cc099008607d226ac2a500be4b8a246cdb919b61ad46db4227844e333208bc117008111ae021806b080f06ec04c4405898a156427c4395872a0e1c1874403802a03049374027a0ae3cbc0cf900e80470044935401d8a1a437200ac0150cb228f200acdef0806007400a80230eb616142c68099080a1234492402388d6101c2d885b30b6a009c00a815b0806008c06988d9129a296c48b8df3148d11ae24685cb145e282a203c403235607645298893080a135451a861f2526242a201cdef08d6100c06d8a2f1a71100e289864d0aca157c2468027003a064c20389051432284c4ba816d080613546f589408807123420389050a2619342af8a1912ea05b4013801d0326159430585fd002a100c2da93ab22ea266c0638a050fda1abc34d9078880f144c517864d08d6184430586050bfa101c3ad85cb0ee61db41c88c110e82177c2f94513891a11ac013801d0cb22994421855f0aca15044ff890b147228d425e888d12f2064c1e6816d0a26419438a87691486374e2e5876c911b12344ff846b01b6223269cc48d1415309679a90bd0356405253cc5850b1a179a40ec3dd10390d561aa91de94e342dc88382a51fb920761aa881c94d70da496d4a5787b652c2529c01d002a0262526cf9f213e0a04880487f9f2a425c14090e0870307541ed83808edf0f8c3b7448d891a37ba26bc43908a63d52202c405080608946e991aa89ab210c01380150ad615940ad448d85aa29ac23590af0eee29c2235c60b0c0a12342358a6509ae135443f8a0b08d6299426b84d5145f1dec5384925911a27fa31ac3e7040d135e24684d708d6299425786e30c69224e2b2884289af123416a8a0b09ae11ac532848d096619f42f98a2e89af11ac53280150046034c49284d711b2224c52349258ef6236424c8023002a034c246801d149a249452b86bd184a03bc04c80fe949b11ac51eca650ad6210a492c49f145d135e4218f970bbe17746fa84d68fdb1fb44ff489da302549243fc2c70d9511ae69c848c88d311ac2348f9c891b37bc43f84992afa1354246894d108655f443f89250ad613542028403145e12742b2889d2af640442179012924b294c51e85650ad6249426a840314f255ec09a8a4c9be702d409a8f88891b16cc246487f9bf237ccabe8843002a101c20180231bde135443f80d101b212c49894df99be6182c2fe86a890ff182c2fe86a90eb6172c6fc85b30bbe21fc8754df98c1617f43548407080646ac24a887f1ce937ce535860b0c0a1b1415e8783141537c6866950921d5374e20284031ba5088611095b283ff1e640ff4def8cb229926f6c0e9263113362d184cc8be717cc2028403219a436c21990e89bd704d48004de7875256826f2c5710a25196669c86589bc70f4c0b895889bc30f8ca0c4ddf88823d5a6eec7412959376e99785da9bab32a4ac54d398f0a34e26e9d4751bad37461f794329afb45fca6a4d3b857e53d269cc2d514153096013801d0046174ca5a83ef19523092266c5db10ce13320aac1550bb533061eb9546937f0f5c4df44ff8e2215a427f4c8daabe4f7426f4a4d881a40424e1c705203d26be0b5900086a30d4480b431387720c4a0c1c3ef030526862dd9424928b10d479c491187de53d2189c2e506aa0c4a458c2e506aa22a61ee8338913f0f84a03489d949a04d4488448f8dce036a246c60b0bfa101c201848d091e0a64354489787d2270a44ac58f0bc913560ec85b509a9224e05a894c911b1dec52148898e261d6243fc87f14a61a6c4d7487f8d221a4c4d04877873e417a435c5c90a6d210e3268a2e8fff0b4c04c471f8b9a1c062da85e48c9b1c7c380864c8fe710c485c470184be1fcc20287010892437a3f9c403086210f486847ed940a103450947e98afe45ba38fc71f0c9a097c878471f88061c7c21990ce8e3f101486e471d80624d7a380c4050806432a34ed4f1087e115422591308d0310c421e8f5a8cb31e04535464d8806193432c8431087e3cc2332c4491ec919662028f330c9a100c202844b2195193620284030c7b433c86e84351e6d18d62d9917a8c3f07644a245f3880a100c2f990cb0872)) (q (ReplayFast.packedGroup 6 0x181c10b82110376062418791d506621eec7c88f891f2a3e3417e881a8f77004c01080d1266a0352198c0fb02f2084c10890a521263f24198900c86b3084c009873d26aa0cfa1a0c2130026006c010809903e206ec0688f8b1f1e3e647c9806324ce097c7cd433185fa18c20f5c05f06c202c407d82130026085410b802106360cec19c81eb01a237dc6fa83a11f2208447c680130e7a1cec7cc92d51f360c047c4830b03764952180c2fd240a06bc3dd41eb84260d8410b8339067602c407d85ff0026085400d860f00421cc4395873d0e764b540f58a0b0e2616e418081ef01aa0d6403d8213042e0ce40b2833b01f6004c00d8099068252ac39b83310932121408584fb0f5a16248bf85e510de25c4a228a2490df1dec4c8916d15111cde51f877b13f50c06009801b080d07ae009801b0b0a0e2c203916e80bf00840098361003603ec0588fa101a2284c73e83590426431c10b831b03d60b6c02f867d29560c020f5c211214239f473d860d0bfe085410b83e5058a0e8435481eb2206407c17e89970d26278202fc213216a0844850817905b63f6c366867d00be43f430e8645261619a2318c96901be26ca29dd1e90a7517f64cb88f5026624ba1acc1d91c9902c643789b910fe02c443785fd016602dc07d8211136e4c6439b83590c62037c4bf4631815603ec420825b0c620b6a39bd31907d202ac109801b004a085c19d83391f961cdc07e80df03263cbc4958e5312f526de00d802101e521fe43785fd016602dc05880ab01f621fc0fb817914da0e0c4db80df06c23f2a4dbc9b7294a24ca536c86f01f621fc0fb81790bfa02c41b08fcb01be02cc49981d917ea29b42c28e4a9c9f17042e38dbc90ff21bc2fe80b3016e02ac07d802110fe25fca7a857f12922fd605591c914db281c4cac77b14d921fe1c183e7125652944bd486f8bfa02c4162860d0bfe08443548361277521067e382811fad17f61b080b101f621044ca85fd07ce258c0bc80df1f9517f610980b1214a084484a821706360cec19c886f0fba1b242fe486f806e4834106862521821cec8634841842202c484a8213214a18342ff821706360f94a63833b0bfa1fac8f6821d21860b1435445fda51a01f485d43ad867203be420833a8163268c1a28213042e0c6c07783ad06760ce443780b101f6004c00d809910fe0a0479d81030bfa43aa43fc2111e56040c84c85fd8dda4b52058c211016202ac07d80130036026403e887f17ea0a047958e4f010a17f2727c69312412fd61a28213042242748588f3b251a1fac3f891ed08564d7ca33910321e61d1c96a486f81de0d144378bf50dd24b525fac60d0bfe1aa2437c0fb0026006c04c46318dd603fa1d6c0fb07060eb407e80130036084431880991e5518c614082130026006c10880990c62098a1d6c3e707ca05e4009801b04223f1c140886f0603026496a40ef81660d141098e4f01de0c04ab1941f07ba257c3bd893c8603084c10b94ab01f608441d6830f062206ec1318301050218c407e886f0e760cea437c3dd07ca05e416d86e91fad18c66ec8dd71e7646dc37483dd07ca0b6a1d6c0b304260ee449e877b112e257a077ce4f01660d141098217295624ac07d8211126a03bc3188165037606244a985c5075a0cec38a8bf510de1cac4af486f92560754109821507b607f43e987d9117a1dac359857b126621bc15c4bf585ee0bd480543ad8c6205941d6892b03aa03ec1e383e503fa05e449987d301be099c3c482f71f7918c61d6892b068a03ec109821704220ce492483e902f224cc4af80df04ce3f1c17a838081df02c472780b3126a03bc1088213068a098c10b94ab0c1a0c041408bf51e7e3cec374863097eb03ec07e810317ea1ba437690ea97eb18342ff886f0d523f5a437c01b17e90c0607d801b0422008472d40ef8422084c1a28263042e52ac0ce80fb0036008417f830121263cac80580fd1f8e03bc9b0829d298e425c0df886f2135393e1a28e4f01564ac4a0783450426085ca55819d016202dc07d801b0422008418d939f13aa394c72dcf2b01fa03c47e349d593aa1c145244e538426085c2dd92ff03e606ec728c3830671393e055940f0bfe183c95887130c1a084c10b821121420a0488186af0d5216ec97f86eb03e643b41c18103067206ec79f4e4d87ba392e1de91b69c9323b405988f49c8f0b7c93c422f868e08ba722c0eb2631390e57484a78952129c57e4bad816e02d45d64e35970612b454e4e339c663c7c83881ab200d38ce7198f0f034a40a2719c1a1033e3d42718c6811ea938be00b800d01a538ae15795709c0f005c0068e069c534ee43894e138b4e208a708c5cd1471383e1f5924a9bdb0f3c1e58d571bda32fa706c3eb01d2080a488c5d312211b0639386c12a89382e2b58dee9c0f173450280e70409380e1de85b5274e380c8b74145a30a55740a24e05aa9a00449aa4e03ab360054a664d39a87a34e4a584e018b9656726ffc7b52ae137f62e688369bf3173c3b64679879a19e40fe4df3812e07426f7c5b527ed32362d48139191937ae0b6906c9a7321643ea4c118062016c8c792ce96a3172c36348e3815e238a2f9c2fd0be5005604f804900292d268c28b1d870607ca086c069021a4ada532c72b2985296e01d866b25a2221c09b933e94a701cc8f54a4780ae00b42694a43a1de) (ReplayFast.packedGroup 6 0x4c012881a90df0dcc6f9481b8b6216d40b047f38ad6206c43783730fe521be4658347119a1dec53288e8903715aca11876b8f0614ec3b58a6513c2172c4fa93b905be0d1c6a98a768fff1dec47447f3a17e17fc00987830bd2239c25783312176234c20c87f28ed71e0c29d8def12b51c762da93c081df084c00d8025042e0f74077871c816302c447e473791be23042d7954707b60f4c4748a6511991c761098217115119e63bd8a7a8663181c00d91e8864b1c6c723418f89a206744e6893d064a16a438287c910b250f450a818f13ce0cc41a1c2df1aa5063e109821707ce063c398834282f31c140bc86790ef6264233cc213204e067400d802514ca06444b6900902de0ca44c3872920a105e61a68705205a169c3068607079a34e40bc87830a7629fca1987291bf218c61f686c48a771dec3c18a8c82f31dec29d819d003600942e58a65286206440bc90091f7e05ac46680df136914ee0ce801b004a0d840c889f702d64022281c5b10aca1782117c407004a004c0ac8607003608bc49a893d12560f342d387051a721dec4a9895f0abe299439481910a7508be4eb87052abe1ed441785ff0c1e1344389801b004a140c0c890090c6205ac11789708c630ebc4f3896d069a0f341fa45038b52557c3e48859287a140c50a855f0e620d843a94503869a0d84816440791f223b44808705045e1dec47e8a65124d0eb609a813712690e0630680210bba4faa1acc5c502da19e219cc33906b240ec223903086b310d421d903286733c34785842f1e1d06e604281b8864b24f4aaf8a0e816302c40f5833906b2273419291b70eb60cea192c325067207ac1ac89cd07de0cee3bd89e4864b07ac19c88f9064a009400d833a86b307ac19c88f9064a009405882150036085c73083a107c20cee0c8835912d10ce619282a106720cec49e83f9003600941f0819112560d660b5905686770ce415083250162085410b833b07421dec4af83ef07da24ac499816b053d0cee3ad877b12bd0ce61508133004a004c0f58159064a403a150c0b10542240419c91b70eb61dec4934339854224044768325004a004c0f5815900360ce449383ef07da064447888f706762464098891d02e20a7a098c5cf02610cee10981391b9a4094801891d06521ca4817433985421dec48042a191da0ebc16f8325004a006c19c83c707c20f7c1f18191124e0b4c47885c711ee084c45f817907020cbc06f87d91fbe3f0c45e82a106521daa19cc1eb016246dc3ad8927004a004c0ac8e2311da00843bb8921059e0b6406885fd117e02cc6fd4325804a07ac058801b064a06440cb833107c246dc3ad833906760d241ac433b91f224d40d7813513b6156c7374339804a004c0ac8e1a86630cc41a4834712010cc647c834b13990c96012801303d605640588213042a085c192833907420cc447c834b139a0f844d7896886630094009815920020d241a3890107c20f7c19082d3066222fa19cce1f0642385a192c1eb0162085410b8211064a0cec19083ad06920d1c17e89011c7a0ce21d6c0b103d60c9419d83230642181c30788f9126a0d2c0d78135139a276c1f0905f236e156c3ad87391ca90cee1098215042e0cec47c834b0342273471f83388677084c10a821704220d241a382fd12023a1c19cc3e107410c960f5821304220ce41908325034223c447c8171068e0bf448e890122161ca41ac433983d6084c108833b20d60bf447c834b0356273419c8f16867702c410a821704220cec1a4834705fa240471e83a107c60d6616a8341924e1ddc490433b864607ac109821111f20d2c0d581af139a417c19c82630e823ca219cc01300361ffa058c013003600940ed81d903d60564058819106720cec47c896902d638da19dc0250036076c05881910426004c108833b1d163a247208e2106520c1475a8eb10e761cf496a8ea7034623c40b8891d0e52249c04c877b05a6240219dc21304220cec17e8e3b06423a1219dce1d0642385219cc0250162004c0ec81eb02b223f449c89c902663862058c39103b602c20f5c013004a085c1088311061e1c440ad40b18426006c01282170759017e07d82130026006c10b821106c2017c37f81eb01620ce419d840706290cee19d89d681630cec0f5807b00be1bfc1b080b104220fa41f383e52a1e27944b48631136604144ac433b83d603ec009833b26aa07ac12f836100be1bfc3ac433b86c2084c10b81eb01f6004c00d80992956017c108924902f20cec4bf80df13710cee7e582ff1f8d07ae02f8361016203ec108821304c6085c18d867d03d60b6c14e83e5298e0cec03e87410e560d0439b850306b23cb4856843f2151140e85f90bb087e3cba1acc21106b23ccc84b90dd036256621acc5ff04224a343f591ed06b2426c38e8f3686b31c5c21f843711323cd21a0c21304223e347c78f911f323bc47ca81b118c507ae1098013042e0844010831b07ba0cec19c874100fa4f341de80d11f1a3e3c7c88f991de23e5417f81b11035017e1b080fb042608440f583dd07ca017c131867d05b5017e18d80b106c2017c0f580fb0706181c2ff82130026006c307802101320d64437833f0396140c39d92f923aa0d0443f80d102921c4a43fcf8f1f223e647ca8f8b1f363e4c22486de90df03ec009801b0132067418d80b106c207ac1f383e50706))) (q (q (ReplayFast.packedGroup 6 0x136418b87710e2a0c2c9dc81590bfa1e0c4c68a7f1bd629da2fec78312410c2e4ca85cb12920d0426c831707e205e42f580250036078c0cd875b0bfa0fc40bc836d039e072c185825f0eb117f68db858711290c5e1f881790b96078c1c1831706da084410b830f025e55c43e2878322fe27d44c694d514fd0c5e1c183f102f2172c0098025042e08440f585fd0e7e0c5c9dc815a8bfb172c31845eb8b9615ac2fe832b0bd513661f881790e2e0e0c26c856b0bd5136626c8995045e53dc4a483410e2e006c30391d50c0e08bc307860d0bfe28bc009801b0d5e0264474863d11a51abe303822f0c1e18342ff8a2f07060644012801b0b96078c0cd83f102f216bc1d48213042e08441b6950f0cf20c3c37f876d025e1cecab882cd0f9e21fc45c86af0eca414c14089a28e2f26542e583f102f21dc43b985fd0cf11abe4d388df13761fec52746798dce17a22fec013004a08442b585fc89b326541f884d902f117f62b2815b06a117ae0f58013004a085c10885650e96520226cd4230b96004c012821704224ee49ed815b06a21dc41c18407862e1d2c18743518e8a1cf418a4341932a036c00d802111524c642b593330bd10cee25e8c8c8673004c00d867d25aa0b5c04c42a187921f1a117c5cb2981089625992b28323172ca18418f82ca14420acc3cd079225b2078c745295903be2e0832e81a340ac82782ff204502c60bc82d3067605e43f985ff0026006c012860f01620ef40ac80ef0aca1c4c04c88f10836136406880850ffd0346009802101a200940ac88f9117e23b47248719123103be01287f3002605e405883bd02b20cec30685ff0c1e03bc2e68e29277217942d985eb0d5e03c447c88ed123204e419c40f186a2276c4a78133067103be0bc87f301e20d7407740f18676004c010817901620ef406880250fe6056400d821103220fdc0d488f9117e39247c68f8905fa3e42058c1790fe6004c10a801b004a085c9e68225031e056407885850b0e0e841f0819106de06a405840f18676004c010818f01a200943f98159044a18342ff822f0d5205e49e686070426085400d860f042e08449e093f70bca065c39c858d0b1e17341d080f123aa30141ef8341203a29342fe418f82f208942f4822f279a0cec3f986070426004c10a801b004a183c10b802103b216d49d4818f1bde4f04a8084850b1a173439c8197074203c48ea8c0501320f7c1a0863d20ca307c4834225845e1fcc00980250aca08940af93e0845f05e49e6833b0fe617fc009801b004a183c04c87170aca157c389815f083623c40cb84d90f76566c9d4822f010a0a8447c4341891a0e7c856905f26023f4a19dc2c902f10a869e688fd06de0a82112c0250fe6004c0ac8179279a181c2ff82150036183c10b85650abe1c4c478819723aa106c04c82252b361364a3a83a107c608bc0428340845f1fcc46588bf0e6e230a0bcca070fe618342ff8013004a183c108822f0b6a275c3b5871302be45bc1e1817913421abc19c833b080e1a6c47a81371349101e486813714910cee84e830522050ce680d901f0e0a275434d89a482f3004c01287f30ed6057c2ff860f0e26275c11780d3117e236c19c813703ee05e2117c7f30bfe004c012860f02b21dac38984070cf224d44ed8135045e22a419d46798cf204dc099894e8cf3006c012901f0e0a19e453288a9032227b44d789828fff232c46088db0266270a3b5c0d30b6215949fb87ff0aca4f6c3b548c78426006c012821703264f240cb43398b6a004c01287f3123a15940af916f0786157c3c188c70672232c47b8968867316d48b783c30036181c8ea85ff0026106c01291750042249c47388db0132234c06a8137095e0ce2493c5b522de0e2c3078025099e076430680211342249c2e693ac924f260c4bd89870d3650fa463c8c712c623de2e688f6923b1e0c48e93db14cd247638f88c291ef16d49e081d90fe6004c012860f277217942f3815f099e0e041c5916e81a7034c2ff80130fe623a42b2841b004a057c307871301f6006c04c88f109b2021448084070ef6063c2e5892689b308447988f0924ae3cfc26c89da91e3004c012815f0bfe183c389890713a228c409b89c291d303ec467c0130036026438bc60d0c0e17fc30785e9095e0cc45178a2b0c7b1c5c31e48cd8b9a006c01092fb040e0fac07943ad87860352069c0d301f6063c2e5881a831f16d49e081d90fe6004c012860f2772179c0af9175099e45bc1c583c3085a1662069c0d30b9a4ee43f988a9080e23341d6853b031d034e069881a919b19e450740d38fe603ec009801b0042172c46685e70b66026406980f101fd0d461d68350880f1fcc2038918919b1fcc2e580fb0026006c46685b327ee026431887450e824b52318c60d0c0e18c2466c0fb096d22a600d80250b9a3752318c7710c621db240dc53b14421ddc51247f38fe6206c2b5876a8fe70dcc3f9856b0c0e17fc307867d0eb21d5c16687130b624ecc9fb88a89037281c1b987f30ad6181c2ff860f0592206c12f87590eae1c4c71493b30b9622a602f873890370dcc16487f30ad6006c01281cf03a2206c20e93c100be066a3f9c56b0fe622a41b981d110364fdc46688e9119e0b543bb88e6919b1fcc1698a069153025c3f9856b0bfe183c467837105aa097c47387591c52172c3bb88e89037) (ReplayFast.packedGroup 6 0x14c7a0804724ea4424334812120d22284116c249216d04869aa86b70236196c87786d7220d014e0818089219200bc87f91e1216e014c14c41038112432401a802f21fe408432186450c7e439485b910704864ddc27a82490566428c83485051e8247449028059033e048418d87bc811300bc87f808900e2408412990a30206096c7a0805b045a003c006804d1f46091c88494510fba1f94364842b046a144c966829d01f603cc7ee42478e9600d2116c253214600bc87f81030c3a4084116910911025142116c0350c6e13bc20d410384a6428c02980e184b63d02029c02f21fe08b402d844108a643948778053001e003402685571f4603843ee86c9046a0a749ab8a7081c300d48109451043a4424a39910480a700d47408e8328d64414029827b05023e8c44c8485023217dc9c3947d085a13ac9b891d480a751ac882802f21fe408401d822d006a3a04741820d0fba1f84364888f046a0a74070910714e2014c92684650bee1062070c6e70cb61b1421285f90a42225202ec06d21de10e4872403580ba4324043802f21fe0174864808921ee00d47a084552042187407092c7216d038602e8247219102263228071848e42da02ec05d21ca00bc87f90f7006a3d0422a902100e2428c14c9341060242dc31f831b220e0acc8e84071805e43fc87b80351e8211548108243216e191424b842b111649f433791050d9a0a54a4290ef0dae490c883405da04243dc01a8f41005e43fc22a805d00e24324291826a80e300bc87f902121ee00d47a08071010f094c8514071835a525a01ad0f704aa428c01a802f21fe4084124825b216e4d0c8644057a3c242da01ac02f21fe408421e844f21ca43bca3490a7220a441c12d90c90c164812017c27f204201c4044803521de3f74080802f00ae097412b824b2192428c85b810305fa021c3d080e123da41a410f92a70bda43941a9c43b108500d69b4874d1f46432401a825f1e82040c12b824b21460bf410d4089811209fe12f8f40811343dc0388fdd204201ec02b802f035a097412b824b2192074485182fd043643bc521845101121e848f6821f15321884473811c843742dc7ee805726d23e8c26987a10f3e47b4364821b043e087413d85ed220a08d4a388a7080e309fc03890b702760ad213fc27f056b095c851427fa04209fc12590b684ff237c12f8f41007618b47408e83021a43bc376811326d23e8c13f82b5087e43dc1a99105043a1f74364939d053a12ec07985dd001e22521a9c11323e10ad602d808d28b61e7c88292a5001e51aa13fc1ab035a236c864410d84be3d04086843b01f6043c28986491f461e8488391ed056a1a0c10e91048277097c7a080310c5a0034037807320d24394a3c90f710564a1420d9021221213440cf81210275043601c90ff04be3d0412e90c9021a10ec22890e521ee47cc9ca882b0a4e141488390210c9641a2086c03921fe097c7a0825d2192040c018805b011a1e848f6935f2212043497c902083af48bc872410d807243fc12e90c904be3d04018805b020602343d186570f4247b417e936f043e09ec2f68621234a441414e86e906a5040e0d881ab21ee20ac810403982063e8c026809f021e075c88286dd00723d0413f844f21ee096c93a9355021a1b7c864427f80d2043c02686450c3a19ac443888523da1b2404c825b219248149a888ec8073040c7d1810f013e075c88286dd0c3a037473f803108a651ec01c8887110a0a748f686c9041a087c13f827d2732523c87280732475040e06e8e7f0aba3d0402d845302064dcc449455d80d204442ae90e50872011c04c825b21921b4c87b927526aa4adc36fd10920d2228481046d38c8a1b7c9a088ec8abb011c08880690c8a18749ca910701321b4c12d910521924f9c2ae90f7089e4d0497688eda04206ec834455d8aba294a473d2a32209237e9b090e491b71d3487b48d3a6be1d1c88448cba5f24422308d0210c22221a00ac2230f4a3e8c00a9020918706b40d39021002a41a2176c72505da0cf2460c67b2ad122fe00691ea8147028c23e878a917307642e784c50912369a454c4af0bd1227e10282030afe2c7244ac4190836120423c84e30b3121fe2cc93710bba15b23ffc011001a065a369c46d0c420874a7c86d28fe71aec8fd47cf8ad247ec1b1872b0d721aec3848752847f0d5c11f45eb8bd602c23e3c54314751a061dc889e8c2f10fc34040538c2e014a2f7c4450bdd1eee31f91f88f3317048ff435587ba0d52202c5b1080909d61c782748ee71a84a70476b87a2466a193c3d1064d1cfeaae8a8682af4ce40ab437586ea527211fc3e5047d1cde1e08a1884630e94118428386ea0a0a38cc3b5299d1c5e2e994048d5f535ca3143a787a60e9a2fec36319c909d61ce82748a770bb437e44d987c650ca19cc9c50eee271a076c3cd01da5352183c34705be0c1a18bc4cf27590c2e2718408842b03bc06f879883d705645034179826638aa0acc3f102f20c2c10a81eb070605643bd878328660ce4546430b87e20dac0bc421582b20fc40bc82110ac206742e485051292085418593db0bd21794a6083310b3653dc18b83bf06831bac14d4317a9ee12641d482130422235418b83411f1a3e647c78f950062486a1a0c31722e2079a18bc0b3016a267a185c5c90a761ca43184159932a172c4a481e30682)) (q (ReplayFast.packedGroup 6 0x10cc8728057089a3d04036844921ee478408d90b7256e408490287dd0d924d440904035802a43fc01790d9000a113407040338fd2081a002c06500e2439401e802f21b200d47a08033002a43fc443888b239a10aca438465000a3e8c01c90ef241213048828fdd272a441c31f86d7005e436400a90ff0c36014c025804f19e6428c0248a5b204100e60028fa3002a43fc01790d9006a3d040198887239a521c2328119096e00d47a0807121ca005487f802f21b200cc44391cd290e11940028fa30232222c215803d00a633cc02d88850d921b9c8f0803880b73a047418073249a027c30391eb096a241446195b121ed001600a90ff005e436401a8f410066221c8e6948708ca222c215807121ca001494592cd220a43bc7ee924d0cc642dc02d808b01f647ba038c02f21b200d47a0801529de43fa01ed0c9005e436401a8f41002a43fc032888b05264394215803d20d24bc43ab4065805e436400a90ff0c36494433690e500af005487f864500ad014e02d8070806b005487f805321ca190c01a90b7005e4364122824d2146432403295a526821842032d06900ca005487f802f25ae4362029c057006b00d401fc255214500d600a90ff007e221c01a403f805e436401f801521fe47348f69487041a119413d805300f21ab4882407980a6005487f802f21b2186c01f91ed043e08348e69495290e1914107807b07f6482434c846f0d2a188c87784bf05c21bcc08d87b702162bba029c01521fe00bc86c803f23da08348e6948700a61a6c88240538d9a005487f8645005e436430d86e30dd6441c87791c109aa3e8c9368fdc806b00bc86c861b271d00c60e08e04802b09fc02982b5049642dc02d802f21b200cc31380310f4a408400a87a10f3e47348f6920f26a6087c9af827b05ea0bec01a90ef00f24d840eb4079a21218ac13d802f21b24d8c2329495241e1b2412590b70c4e083c1fd8e7f1fba00e40489105000a09f43468fa3023251f48e790e50ca24e74915918d054612f441486f2807342dc8838a7126b500d601790d926c6119412590b700b600cc111890b1f46441402486ab009e441c9ac8fdc802b092c85b805b005e436401887a520420d14019807b28ca1084046808b21ee41a40ce80fb024a4a9c872803521de290c00a8013118e4b9c282883f245500d601790d90dda234c3f2883b267a4d8a018c24b216e00bc86c8033086a112c87290f7254e41a43a381a506424e7c884402f806a43fc13f802f214600d412b90fe805f00bc01a90ff105643dc01c90e526ce42dc9b29069034e00c409d91ce806300bc01a90ff007243949b392f9221200c403c90ef0436097417f90c880f300bc01a90ff007243949b390b700b64be48848031105643dc228808d0f4247b49af805384ba432201cc053216e00bc01a90ff105643dc12790c90072232a029c02f006a43fc41590f7087e01e4018862d00a23a0474194790ca241a402990ef26d251ac23c8fa3083644142748621043a0a04a2d87dd1822108c0ce86c9063603ec07e939d1fba0a74100823280a700c4017803521fe20ac02990f680f300bc01a90ff00df18b402ec0510831014ea3c865120d20d4c7ee806f021900e6312803128ce0bfc9c54035805e014497c91090c3200d401c80531e820174851803126be47b4443808727ce44143dd91070112494403c4089888201e603c90e4810f01748518035005e4be488480531e8200c49af91ed110e1f8c44d82ff09a213c42f8845521ed017601792f9006a0d14333937509e21d52029c249007300bc97c9109006a186485b808709e24dd4851805325da0a648348f41037600e2029c02f010e13c49ba90a3216e00d497c910900a63d04220803121ca4d7c41c87dd20d21b249564053a16e00bc04384f1006a070c01c9069255a1fac8f680528073014420d85ff024a01ac01c802880a700bc04381c309e24dd4851805127ce44143c8803525f2442410e80531f460264242805c810f00d41a28667005e4be43aa405384aa04548518fa3006e4d7a01ad0c9010e432401a8070807301443c886b1240100d68648053005e4be488486191cfe191412d8f410062016c01a90f7271e08dc4438885111647b4364842b041a087c11a808d05f20c0c1e88267034e204201ac25b1e82016c3228053005e01447408e83038a13c43c893e7220a00e401a848508f2120409381251f4621fc834821d28b6439421387dc80a700bc7408e8304b63d0422a844108a643dc87290ef038a13c401a8791024e11e4240887e80733d0402d8645006200bc97c91090c3243bc01c86dd14861e9a01ac05109e219343c8815b0612121424081f2805f014c872810320d2090c04490c9005e43fc810803522124e0c450822d1e8100d602990e50112432401a802f21fe408493a84ef1e824dd4220826b0fbe428a081c103048700d401790ff0c3a1864851834f2211040e02990e50112432401a802f21fe408412190a3240a1f942158103221249d47a0844104d5040e04490c9005e43fc8108243214648148f6888700a64394081803527064c3c7a08439008e4d5408d90ee8487014c8728089219200bc87f9021270609547a040538112432401a802f21fe408402990a304864dd485b84ef22122284090d2f120d1014e01a81030112432401790ff2042187490291ed110e) (ReplayFast.packedGroup 6 0xb86170835325ba29621a9c24512950b861ed81fd048a093c20083fd122a29644a58a2d02da0ef42a6851129ae4f3443489d913d6206419241fd83fa297a127c1fd0b86171c4aa818d131109160fe82450b7a170c9dc8a72848b091400a93f309321ddc1698a6911ae12bc1278a44848b00540e981fd06a629cc519891b05c2170c12289852b3605942d78294848b170c1ed824529610d4e9dc85cd0b5e074c4c081fd08020ffc2e388230fa60f6c48a94b114bd0c862e1829483fb157c0fe424f8b5a093a11bc3fb08020ffc2d5832083fb07f400ac015141107f62e48701045a07f416988d683fb08dc0fe424f87f610041ff81d3016a093a11bc465046e252c1fd83ff0bb10d3e36d90e083fb17240fe85e486730ca493143218d224ef218ec1d312950a5620083fd05290be698c93950e2d07f62d98a44802b07f4522831d0b660054190855f064215ac52f854113020be448a4331809a4642190c31d115207f4522431d8f0629a2181c84906050c4621291eb0bee003420c41fd8f0607f453442a388321012135c07723d107f60fe82a327b609aa151c2a303fa37ba170c2e10aa6153453942e19236151448f426b945a235c135894a856b105c20a800d26910a8e3bd8a6e83fb15043bd855f03fa2a0c151899305f20b82151c1fd0ef6159453e82a312c216d43c18a8f148215042e6856b1252179c15a84b311d50ad62d283fb08020ffc24f8303108e213442b84710ec2136a151c5650ef60ad40fec56b0aca07f42a082a312290c2610b93888547252c1518a5884d7127c13541fd83fa16d42e5875b0abe15043c184651502078c2b5892305f2263c06d83ef060b4a2439f8e590f1507f62b582110b9650c42d5855f0a82078c00d8305079a0c2448f88ff0b8a05c40fe4309879a0be451b89bd13e2238424f830301be05acab38844860b08442e5943111e625dc4628967093e0c1200dc21107de4a2472c801a860b0f2c10885cb28620eac18283f506960d344b789cb07de545c92243058b560fec1ff882f10662134424847108e61a6c055830322f22672181c3fb07fa021422b4301a69e137217dc04700da026217cc5c504662244a9242e18ad624a215cc8bf082d0ad653e85410ad60a8c49442ad87520d3472e423182de08c2151c3fb08020a662d481350a12560a14ac21710c61442149c50929910a063da94a284ff16cc00a427d8b9a16d42f3426b87f60ffca8c85ad0a7d093e4138472849b37bc4a542438b8a075420083ff0a8e384c121424788020ff438d851883fb075420083ff0afa1f6c0fe42458faa1e5c119424390c608ca11fca0909b2297a11bc5af0b56251a11ad3c310d908ce20083fd02da1442116c4990bd1088e11d836107ca0ab415c422199be037c629421ba736554c723421787fe1004411421397ae1ddc5ec404f82b64c8c054403f807e013a090c5cd0242081a108c5b50449083605b82670f361c62100c56b083907be0f78201162204e45b54201826604dc5ee41ef977e2d1c09a8d0883af0c140eb41eb8de24caa0ebd229043d004e00987ce838b004c70341c3802639120a2c013028906360098e0282b7004c201415980261042001c0130005055e00987368277004c384412180260632086c0131409042e009823e8207004c35f40ed802627fa075c01302ad038600980ea81a7004c4cd40b1802625e2048c01312e90236009872e8117004c4a64089802651da043c013128101e600986a280e3004c49240658026245a031c0130c2500a6009802880bf018c948405b83da07bc1c180218afe081a009c01305ae008202bc8411f0d014e1e091a08043008400982d3103500961d280ec8043004c16980250c1e00842e586310e524ee4267805300ae37bc0f540578eb6004c2ef85eb03b20e02029c5cb0bd2179c2da85ea809f11a47c940218c1a181c2ff860f00422a1450e404b8172547ca2b403f9be211a4276402f8b92157ca6040218f0a1e045104013805e0b54503878514c200bc46a804f002623a200dc5cd032253d2009c55f009e004c2e6802f11aa006c0128021119a065c02f83e71a75004e2a0803f02b216d402788d50026006c01280d30abe52a404c8193025e244c4bf801b0c0e47541098a5d06b205b41a5905520b61b9478a403f809e235402b803f12e22404009801b004a157c04c89fb142a064c0429572807f015c02985b5009e17342f385cd0b6a0764017860d0c0e17fc009801b004a183c25786ed066200fc466804b145e02644fd82210b32147c27284ce80af013c467802e80a7013c01788d5127a2404009801b004a23a404c89fb0aca02140ad94e5141d013e058942702b224f401788d50bfe004c108856b02a217a4507841b13f612bc3768331140253dc20680b51f4e3ea421e8fa4809716d4009802122de0eb48f1403f8026006c0128021095e50ba017c02f14cd00f639e8310807310242cc402f805e1e0c50340358f0202ba017c02f07721e0405888e2805f235430686070bfe183c10b82110eee1e04057802f07f20f1c1ee83e307c20f7c4fb899106722fec0ea80df01620c4437f871114f6169c164860d0bfe084c35489b1076a1a4c13387651fc63f8418e88ac805f0da405840158b9a12bc2f34005802a43fc01790d9000a11347a0803f006a4324002802f21b2005487f844521de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c09e8147025e0fec20083ff065a137442a885b10be2184428879d060e02ac062832512fa091c4b24325818a02ec055801501ce04349818375052a0c945284307829204f40a3812f002a0eb44c589df06b20df438289f3037a0c1ca948a1e875b04f40a383fd0f8e05941be87850ef225cc1c0cde113250df6073889e865b005453a898501ce4c64126405b802a016c53a8985065a4bf41a9c78514210cb606080bb065a0dd202dc01500b629444c58353018202ec192832d143d0d4e00a83fb0802503c0f689df07861c144d584db242a4fe2192c01507f60ffc05580c10176031408689ab1c1a1a6c4e08477295e50ea02dc3530b7e10041fe8375281e0df4431851102ca016c192437d87f6100442b84db0e0a1e144e74375818202ec192810d25121de43c28a2686a70fec20083fd07fe4c1497e857f0156030405d80c5065a25944be869b08ee212c43091270ef21c54ace8992865b0434010423582b205fc2e281d5002a0fec20083ff046a467ca0794bb0b3602ac412884b05a60a543c289ab048e294214ac3fb07fe26641238a02846b17140ea83210b420c4c14a83bd02e20cb411a93cd13950cb61de93a313dd0c8600a8a75046a277a0bfc1590b760c84a5c8805018e467c4d0881f027a013c0e3832d0649013e0f9838301ce080c5a4817f009e0432073c0e706a50d66a2481fd06a70394014432d8b7e0c4e0ea878506250c860ac81c70b7e0c8496e832d06a61e14468435383aa0ffc20085a1104621ec96e87850bb612a44fe432d86424b740e38309064b1e144b94309829607c440f8308864329640e385bf2672207c18ec3fb13b208d43828e63232239e2189ca11046a273a184d2b1070a02fca2f810d00520e0c2b4950b04050c061f580e1040508d61fd840107fe169c382823484870fec20083ff0b3a0c020acc159122907f6073944682b3252c0e3824303fa0564181c78514110be6010898482b305940b683fb07fa26041f082032512081c2bf9305049a056403990cb09e24372126c77914f909163bc88ea8487071c12682450486260411b87790f020b54547424d838e090c12642e186ea0cb2126c7850b7e0ff44b985a10ef20a5451382f91cd1091e34d8476828b174c0a24245848609143c2893e848b24b42d0824512c2174c1fe84010b7e144443488192a92567449d871505c20df47238681126d091618e8320848716fc0ea85a10529013e2c5804e828b0ef41f0814483fb071c3bc81fc80430f840109304846f1a0414841fd8486252c00a81fd15161e043c28a8f05aa289a0fec9810b4e0fec20083fd295a1c540e387810f0a449c431885709ba04bc09b81fd296a28241f785d305b2545c97e41fd94461a044f141c7802a298a0c7c165251100560c78a6f002a38041f181fd038e1d1442e41c7838e252a0fec24d038f07f40c781c70b8a08dc1238303048a05b44944245802a063c0e38237048e1714181817113f20f740b282450b52074c1ad93a3070a0d6419e4303848a16a40e98294848f171412285a903a600541ac8e00846f005412285450a8e2904484942114ca274c6e689e8838f063c00a8237148225dc2e590af299a071c2a085e90bca16cc08986e7096d08de12285451302071e0c78a6f002a09141fe959b02ca16a41fd84011c021c5428a886310ae137409a8139122a50844ec418f802a09141fd840103fa170c0c781d30b520c9442a81c7046e151419082e109ba136c0b2871b025e04e437f959b12de0c4c4b542378b86085c4318015048a25dcacd81650642091c2a389e9279e24220e3c1fd0b8609140c785a903a6085c3e983250f8a00541ed94b1038e2424a6a955f13d24ffc4e941c7831e0f6c0fe85c3048a16a40e982170fa652c41928855108a0784184801507f610041fe854508ae0c8417084dd00f605940b88715025e0e041b881c6831f252c0c785b306a607f42e18309002a09141fd8401031a4c14402812f046e25dc4628545075a1374479830310b508de00a818f0b664c14097835303fa09141fd840103aa0c9442a84dd0a8a28b20c7c35303fa170c00a8245031e28a44a385450b6a06341d6897d0486243a0c7c35303fa170c00a824507f6100411b81d507aa212c427886110b2063c2da818d260a25dc097854509b9063e00a824508020ff44a1892d0a8a063cacd43d5861200541fd83ff08e211cc34883d4846f0d4c0fe85c3061200541fd83ff064a08dc425847108e60f5634d80ab27522574167893086a7169c1224309848a169c516849906a64acc537849906a60c240fe43ad802a09141fd840107fa4c141de812f27460f52184c5e70b9a16f42f48541002a09141fd840107fa4fcc1d68309260a0ef409793cd07ab137442a8861064a143c0ea871b12dd0c2649688ef03aa0c221d6c015048a074c1d682e1052a0f741ae93cd0e2a05941f943ad87f610041ff81d310da0b8442c871b09ba04d447f4381802a091447788ff0272207447d43598e2a0b821a9c5b3148a005424e849f14d20b6446b432588020ffc2e18824848b091452c93c514dd0c260b6829485c310041fe8308849f17742da9305275207643ad90af01461392122c015048a093c2e6818d27722542127c1fd048a093c20083fd05c225dc4c2892d29ae0ef496e896b279a23cc4b7854d02de0f5419288170a21) (ReplayFast.packedGroup 6 0x36546e1812f00fe35441a581b8865745e4055832b1b0d0d9e176810686431e0c3bd8dca86070f341e58c0e85db1e0c6db410796fe0bb46b38321058e041a0bfd2e90325041e1228beb020e0c8413f8af90b5e0b3c627830706ce0c0c3e987b527365344a64957118ee3284097871102fe15942c492c286cf172c0f18c992a2a0dd2190c32117d50c7618e8db6864336dc6c38af905920c8464c4303a6fe36e2083c107048a2fac1608d9915f2528c05a87c50f9645fc3fc830306ee313c1678367065a33a4183937e86ef2be42e581e3189e0dd61838cdb1a860f5ca6c436798d6256465343038b9a1a0416793b901ae05741ac8f88820f0b0457c8beb048a0ddc1be8375016a0c0c083877706ce339a1becaf90b96078c1be8cd7188e34f41eb80df02d607e43e987b5059209321bec5cb03c62be42d794a3016a1f143e5917f10a2313c1be85751b6e1a44ab0437d865e479465d437795f22fac12285cd07c2566c34093b906ee02d41ba81e32b590dde0ae82c90d5a035c7ce8f89026618121bacda30eee369201fc03f1be10d9e4ac87770fa60a046d14359826604d468c43538b4e1c141bf432d84ce1c62195c0850f710c9609a954e8643534405987cb0f660214ad34313a2e651ba176caf905da359c1de8313058e03d46278307279a06549938fc0863b1ddc6dc4313848a0b041198af9060603d4363848d1fb20c1e06f8cda820f372c6d284a51b9633a46d285ab0d22041a181cc610eee317a17cd3870f22478a083c0df020e1eb43d7917f109a4f1c19742ed848a06346b342ab8b5e4e6a139c0e104e50a561bb82aa803f0fbc2e9955d251250c400f94f48523359c127c77b1b710936a6894a3192509166da8245048f1e146b342459b6a0b5411f424387c6501a11fc7811b6d08d62b593f684674efc9d485b503b21d6c2e590af1c024acc6f780a3049e50342cc42178b6a4e9c8b78049013f0f9c090809f249507c634d804a83cf17d48f241c78b6a08020bfc5652981056633b86ee8293197c0f840c18996018a05fc6370829005600a817f14dd005600a8781038d00560ac81c7002a16fc2e080c112e613644c4401582b2079c05f8149002a074c0e385a307fe10042be87db14be53544c040bf818200540e981c70b46085c43194ad0e2a10041fe80be83e3475403e807325dd079e0ac8015038e168c0e989eb03c655248fb85bd042e218c0f88a6903c616f42c585890e5649648fd91f707d21aec35c81e683e3071c1b1835d1206285c4b9854b0465079e00a81c70b460edc1ff840103a620943e281e7042e218c456887910aa063c0de86ff0eca08d4031870b03e229ccaaf89dc846b1a2c37f80ab002a071c2d183fb080219dc31b8757092a15042ed84db08da292a0f8c40107fa0bb40b285110cfa15043ab41bd8ea219dc29d8062831f04ec3a88677098e018a0a2c56906da1c44065c67d0eb102fe0c785188043061405d4015802a298c010894a817702fc0658028804300843bc80bb028a06f40f885510a9629f426c8a7283e324a448d84d90a86247a0dec145037a1e1448141bd8aa20d4a0a2c5a10f0a175c0a289030aaa27f20a2c3bd279a245420083ff0aaa152c0a281f109b226240de89f083e310041ff899313f206f60ea867123c905160a28a4081830fbca198a5e817707c40108779037a030437f823508ca16841fd83ff23b24b7495880ab047e090c45a885108ee11cc34d84a30175090e3c293f9133108fe2d0840107fe07542e08246818308d496e95230f0a030211aca7d1bc20d4a0f8c0210ef2153c3c28a411bc228220dec1f10f0a06f411a8183047e170426c8972847f060c2e785a107f610041ff84d91422280c4b985bb267207544e788250e521c1442a84e1025e0cac8b7423594fa153c52041bd837a3784541854314f907c696e81f125620e2c3c28a27140622e4060ca170a9227f205dd1d903e24ac44648965070a0e0c06080bb0469013e4d080c70b76207c09e804e837b285c2a18a10804300840bfc779038d00860108a6f047e056600a878514c5052626c8a0880b71aec4464021929605640bf805b00420c0c0e34021802a298c0a492fd25ba0c1c0de88d7060e29142df92fd01560fec20083fd07fe128c239884b109e218441288590f8e075426d81650dfe1c14010836712d506f62df80ab07f610041fe83ff11ba292c251847310962184412851103aa059417c4149860e0fec20083ff028e052c0a48243048a06f405581c70b7e0a4452584a308e6212c41281d5130a08dc1264291838e16fc18e4243838e052c0a4812f060e16fc189835307f610041fe84dd10aa218489387150f0a1de44b994ad144d06f60a4814b025e005412281bd14a2292c2df82430ef2075452a829112f9091600a88e51bc209120dec149029604bc183801507f610040de8a7513be13743828859116602bc9fc82cf135506f68e4857f060e10041ff85bf094606f414a81d51bb50a563bc8380837b0f8410381bd2a51016e0bf815900b64b748ec81f125620e141c180c1017608d414a8307802a16842d58a50852b02ac00a83fb08020ffc14a8a51131626ac0ea85c50d3620944258476852b02ac20083ff0b7e0dd40ea82478f0a20944258294846b517c073810d0405016e0ac817f046a016c2cd856f0ae616848cf832080b7)) (q (ReplayFast.packedGroup 6 0x126e169801e863308342f582d500361754321849b0d7a528430291fb0632198c25a905c893708342f582d50936006a335c2a520c90fce1f1872b279a0d741f945eb841a190c16c8d670cd6152c2df859f0bd6176c43c917f1a525354617466d859a3202335c2d91ace4fd424dcc2f02da167c66183d709363562331c16f02da30720f6c72b23f60d5c35c86bb03d9195e0b7871b2351192e169801a851702e434d9513051604cc17f8e2a8c931c143b1464385aa13aa31fc16f0189086e0b7821a82f31f6445e8174818b0d240bc40718786031403846238ba60fbca8893188c3305bc0b68ab4872b1e045f7435986b22f0c09b8bf283db063c2b6943680e34a2498c87ff00e207b2147c28f07290a0e141857a8c1f152c4d445d19ba2136a23ac69b08e90c761a4831c841b0834a1a85d50ba2188c26d45d1858208322bbc69b180d154611d826289972a8c05c8ab28947128462943d585be15dc5ef420d8aa2136410643ad8ef21e04677420d8ef233842a884d90ef2367c30c84cb0ef215442ea862309460eb430783d50ba2083401a8cac8c1f1e643c08cac841b183c106463189422fba10cd45701720862276c1d30f9a510a24dc49b09d918ae40e815c8c4f037c61e462385aa154230cc2d30aa1184e1338d9a8c2302dc5ca45578d5a00fa19ec33d070a0fe2251c4a30aad183e06e95a88c1b301ca2b8b9e8c1702d405b8ba68c0f2eb455880b9158d18161fd8ae088e714fc57f446588e6390a142c3af05091046208846482430f9c09044db89b61f0a01ac6cd0069090e1dc82428bff0fbc3b5429f868e0a7a2fac5b1146917c62d185da81d7076407545ed879237b22a8c7850aa217ae6b1849b1ab11766099954e8aa31e142a845d788c216ae1b587508aa3154427545798ef235d22a8c5a10af22d746179433078e47dc694816b0e0615440988d648b3b170461745798f0a15e22becb2b28ae2c2a2bccdd109d515d609a8cfc8ae71c141a482df026e15e20a9c3c102a607b22b7c6911959157657e8acd0d6a2bfa2adc6b51ad51186ab6870f00c509de230827687fb0ff43a8426f85e209ba2abcb0709422bd22aac2ff2b19153e2bf92808a7f315406f8ce08a6b14e49b28534835f0694784419983323c2479781af1e6d148e71780408a432cec28cc0df164905562e0815501dd145637a88888a2741047b5819f2105132e16484cb0a231e14570428585be04cc14244cb8996143e3c284eb8ef235b2265c78509d6173ca188dd1111a1b9c26984ca89df11542248f5689db155438144eb89d61e143c08ae489d713ac26dc78509b513ae2ea8785097e12ec6e894350995136e3bc87811b0113565eb8d7329922d92269c4a91ab1132e07a84971fa113066958d27081a349225fc4ad1ad5125e24b8c2e877f19cc03140cd877e0332253c70f0cee1d62138c2712a7104c62ad84c50b9e1ca409884a59bf2469c29a449781be330a240c5390a6a061c2ab44778cfa17f2239c4a7095a362a238c7130e9d11be237847108662512238d0df089a3cca237d0cb21a211047984343868e0d0a234ca95155a2a7c0998ad885374dd49f3829a88cb2bf42508af288af037c66c442d9f663dd407e8ff6884f3db47b886cf1edd108e2c0934a88431a9c3508062882312b42518d9c88071b842f78ddf225910061e783d919690ffe265853887fb17dc38940bd89961bf200ac0bd002901a604c935500d208121fdc4a31ac5015635e805487ab1e04633426f84de0e821d6c7790f022c1a1c0c7790f022e4a0afc019001a057a064c0b12a8900560648028800f001c00a437f8e42040a18ec13703690bb637c812b099d09b692a900e81c30fac13683c306ce00cc18080e1021a55dc8c2403382f604f401942e187c25062148c56b0e01093e2d98234849b17ec979401b849e0b04126801b05220b8425793f285c30a44126801b05c216cc57c856b27e64fdc17642e1849a0a442d9820100350a4614881e1049a006c1278af90ad64fcc1b8831d059e1b9c37680d705c242bc3ac87570dea0dfc07a83071f0d0dfe2e693cf0d021ce42fb8e28863b09349e8801a85db13cc07a8307091a3f62148c24d049e0a4416a831c852308cc5f5424f849a093c148819105d9093e126801b05da359c1bf824f07022be42b5822f060e366405a8313093e361a1c0c0db0ad619e21bfcd67049e093400d8e0b17d50bb61768d6686fb0c846bc87771af509361be83f104990df61238db486cf0f0c66841b9837236da183c307189d0cae455944a849b093416a8d6685c30b8405b80b517510b8664980b317c909361268db6852b1b143ba424d806a2be20dcc6910d26324a083c10703f21c543eb917f1ba6200441686b30529041e1e6834b02d607e43eb87d522fe2004409882d05c1006e5bf8107048a006c3bd8db90f0606446db401b8036041c122836727fa093a00dc10715f209141b381b900360cac126401b848a041c00d8366802b00543c7400b802a002a1bbc01523190dd600a8792860700543c6401b86061dec5f5801b1b7106e60dc8af91b325464195c7b5105e336c1d583cb07ea1dec1a58db914ca350a0dcc1b906070eac3bd8db915f229941818c4f06ea45fc41683f50696350a0dccd9915f21dec0dc401b94ca006a0dccbeb0b9a16d41e1832b042e4ee48b787b10036) (ReplayFast.packedGroup 6 0x215c6f587150a0a1754307943d068a1bfc2b687528d6b1e143c08b64848f091c325824705aa136413c45d78ef23152275cc550d6a314a123c2470dca1e142eb84ea8dcf0d5c63c45d7aada1ca402d888d0d72018c33b85d68dcb1e043c28d6a8dc7088457e44db86da016c26d888d08c31ae423044db8ac6529a13bc27700c50eb665784db05aa090c1d641eda3ee07b2370c49715951b7e28680048dbb219ca2544db8f0a330a038c6dd05a601c456b807109b6175401a8d14816b02d40598c748dbb01c43c28cfa8daf1e045e346d39a2a1df468b44ad895a3452367c6972b2d136e038878505aa33ea11fc38726b9039e0a492b50ee901c607380712b3e1e1418e80e700e20db406984a7251206fc675407181ce1e14367824316ba090c2e983ef0eb617546e8807109460b5c6b3823f0b6e136c06d94ad04d21cfa11fc5d509b6549c11f44d5a992359211fc5bf0f0234c426a823f1ae51b3e8d680e68613150c2a48d5a81cf1e1434084ea80e3039c038429586da15a404b9194830712b466f40a7a51205ec98c81830ba61d6c0ed85bb061224440538599099e17ec30186090e42034c14a44c78e4a131a364d3390fce503a35dc3cd1139136eaa484da814b076c3ad83ef01b652b498c80a525110ab62d782ac82771cac8fd87510d721aec09d46bf83a2513c3ac46a985a61aa2355d2950bee46fa354c6a91ad11a9e1d887050b4e1a9c25e854527d91aa616b94e28d4f1c144d6468389de1a0a096c38502591a8e008800d03350cd60899318814b029419a46a182224c62277c6a109de1472350c443089e11447ad4699a1e63cec0d6901a8d1b405c80081a71e111a167b693d9087a3d82341d53b1ed519e603b81928ce305cc957871281f3003c00680f88cdf0b2c16b86ac8b87049491341758b8621940ba4657821e4c622d5c6730b55170e2e186568cc7205443942eb870a39420a0c2eb02824f7a321c097232d18c61d994148c4b1a1424a460da806493a302c5c51b6917ae2a395a0829b0d344038218827f04fc0a680288afb47ec39583630ad203b43a94573820650a228cc3b70e0a557c45b88528993132469143e5916e2eda193c17116a90c16532830484772e145aa871b16fd0636455832e807f00fc16a818c82f317349dc415b81462e12072c3e504760d840468d2081b305e4a6a40bd8e0a323201fc18d059a2e040c6803f16ba1dec0c88b84811f0f04a54814302b607ca01fcb81031a00fc5ae804b16ea2cec5ae801f16660eac1338a65153a0cb43fa8519164a0c9c5aa403f831a2e0401f8b5d00971dec5c2403f89660844025822526324f6c2d880e516ea036c35c931929d24a24a56852907de172caae81db0eb6299406987450e7a32a43ff808f0252105c06c83a1007e48441e2404b96ea0844532804b165615f458d8b0b16721a6c3e280b922fe544ca6a86ff167a0e8c2af94330e52016c35c838d0e9e02f42b9404b96ba0844599869b00962c5228ed13922b2112c7b64411a9e61a747184233961e2d7c09c8b44831b2e0426682c90d5a06345bd8b310d261ddc5be80a314ca13645898b5316ee0b4c54d80b329a208cc3e28d7d1645063626682c90d5a2e0c348877705a614742da83bd031a028c59493c1279a2e340ca841116b5147606b8f9d0a3a02dc05a8b088a3b2a4405c8a928467063439940a39c02172c857875b03b216d49d482330e024acc051851c899b2d7425cc783170510460b89062860b036c6e885b506090e8e3948dd2855f01d4131420d83fa2d9c3c18b9283fb1ddc3bd8b64818b167c25183a3018a083426682370c0a0abc0ca8411048607f2208c4cd046e17ac0b585d50692183425c841106de41c2306c2d30999181606284cd2802128a2f5c78118910c162e983ef0eb60c122cfc0c505aa13322b9c67700c5128e06284a3099b1e146b144a38746090c06285d5041a0b4c122854b0b7e0b2416a841109721ab40fe84cd21d62e943498be6855f1e046a041d78692075a0fec7811a1d075e157939a80e31d6c1f785d300e24a24aae93191cb21ffc50580a501b5062e31281d682a705bc0b68c2081cf4a240fe93190316056c0a980e6894312845e0813717c5128609981351a190e8e06287791b3d08661a683a507e903163c28781043203146b543198f022f5a11fc7c502de21848d440c5847e0864062823704f103163c08319047e086410682c91b6e152c1d195490d024a2468a86311a8e059406243a38a9616fc34083a2847f1e0410c8319047e33d46b5449b877a0a1a1bdcc9d0d36418a11fc319043208fc18ec7811ad50a2e3c08c36847f0b24106823f0a9616fc2cf828b063a1ed443d84a30bb50c763c0860c851708fc24d8243094205b42a5859f0c620c7464e8d1507661f2caa387f906f60a2a24dc7810486152c2df83a3872a167c2ed887b0f6a1334a2b8c7a863b12842cf86312736345218cc21904f10abe09982ae85a30ee49e642798f021de46df42198c860c6400f86430632552424d820d295a1c5406d86b9296a174c1f781db0eb6167c94481651cb21ffc231821900e24c64aae873f04f2039c2dc8a0b0252526c1d083a305a215cc3e08cfb1a520c746b2457390c252446b242d1998a321467f8d2d1ade0f4413385728433190c18c849b296a0b446618bd119020ecc34d82670431))) (q (q (ReplayFast.packedGroup 6 0x16ec2be878119ed079e005878118f5070600586e90f022b6a0c5c00b296a01c2079c34d106a1e741bc8218801703cc005827883032e8c63f41238a2a0b643ab4103868e09d204dc5bf013503ce00582d50a1d03b6a8e804081cf0b7c1fe40918b7e12a42a485da80cf1a7c048956f031d018637d820a806f1ba4570403383b60f0caae8367006609ba01ac5b91b89002e00580610dc9002e16481810016552411b84d900c21ba42ea801b006e00d40308181046e552437484d90036019c5f785a31a8d019e0308181046e1ba426c801b0016552401b85bf01b6174c859806702060f8c3ad8e3516322cdc19d818b08221bd42a080ed082616dc6d0873e8137150c208406780160604aa4823709b2018437485d5003600dc01a8d470c7e019c2d18bee80cf2c540e08b36806f1ba43c08aaf1542168c56f400b830252b438a954901b6174c26c83e300c20bcc37485d506e2286c970801b07764a2498c955d114e1aac0b280e725361a5c07994e7013619fc2fc822b0976119485590eb213242f486d8f97041e188410e82fd006e019c32887dd00160ddc17a82ff0986048c379418187c6126c0c041d781de037c1eb860c83070f4c0b88de50e05060616481e709b2018437485d5003606040c181d7006a2fbc3848d4729aa168c3e98875166d075e1f1835d23f61cac9e682b322f9060e0f385d5006a060437484d90036079c03085a10306075c3848b9e83af075c5d583d11771075e0eb8cc106562cda0c1c6e90302079c26c806105e60e545c183f301ea0884099802324aa3ef20c0c1e70baa00d416081e700c20bcc2d083b1065e060c6138b9f180e060460943fd84ce13b20c1c5a104420ff45dc8c6f030622ea1fecc9d07a303bc3e983d703aa16ac2bd432f8dd2136400d85d523f603d411086ab065e15a433884bb08ca3fd43b08ff2865f1cac8fd84d90dd2175451e8653097611942128ff71fde141c7f5430980d6064a0f3c78100c21ba457e41c1875e074ca2582672331018616a80608303099c2b8406180c21ba400f86e90f0a2b843c280610b3a0604a5093f50e2a2d7469481e7185d06063c286e900c206048fb801b16ba330c617854b0901060637480f50f0a167424b8e09198634a4617832f05be0f443e9857b0cd901861628060829310949e5860307f9018637483730cfa192400d85cf0f0a01842a08181061101863c283730cfa19242e786e905e62b841b9867d0c920524aa488a7059a1ba400d85bf09a616842ed887d0f6601840e082632446123c344406181a619f43ac86370c72098c247807b228a456489b80610211192639495908b9f1e1432486e919862b84617848189a616840aa40c1911a1ae402d85cf0cee030424046b186c61caca1b463b8f0a34a213ac3a523e903263608275019115ce38787870d6113fe35a84a30d6105461f684ff02a203dc9f2863b0ae51c3e3c28d028e132c9c2d18c268317062c5c146fd8f02306a37cc78116991ba616986e88c7f2d045dc85a38a9618fa19dc7050675075e2d18b41197e075c1d646f58b462e246a681d78a96075a19dc54306751a8e1c2953484e71a8c13946dd8f0a1b7218cc785063115d62a0833a846708cc3758574840747ac9d2807304051bae099813717a5075e0b781d6817b12f405e4149829252b2374c78505ae0c7236ec78119111ac63c08d028d3b1e046b9410d821a4ac209dc67d0275156e2ad8d6c8d13100c6ac46658612359a200c40119960f4469946499ab215246b346178ab6330a240c7290ac6120444646119c160c120abd4d702ad16a62d4957e89df150427740e58bf60392307c5a70c910c061e683008c0b170430245f1875a32c2251c19d0365062e0ce84a2800f00b4003403b8076062a2ebc371039d16ee3c08d1c8b570b7c6a3459f824a066a0c4c189232d15e61af855089f713ac606430187b60f5c6654273824a05820bec097179505060be8140839b0d8c0c281cc81db03b406d41819182034a096c1812ab104362b4814b0b72497427d870d2a35029e3038af4809f013c053881f025a05ec139810c825b0fac1808207027a00cc2c4812c8ae30b7c1e884ec84eb09d4344432b8656537a2b7c56f192d148664185431909145e3088b9b18050e0638583808383070494441b38a2e0bcc16281b283f715c40fd451785e606cc53586e48a0345ac36144d5a43235720abc5bb0d62055a062c0c50d69104636e85f0881f53cc208869d0c2e19921c0c70f0206036a18fc43b229d0ba63a38314835f06840d741ed8f5608e2073c07701cd06ce0d981ed05d20b541c042e9848606ca16cc5fb0bee1ce2123c521153907b60d983b9279a06cc12382d903d9091e03881b3048e0ba40b682430a0a065407a8fc10ef211ca174c2430bad07b6121827883671e145ae8071075a091c3728785185e06cc2a583d702da167c2d08703093252c43e987b50b7e14143bc8711063e553ca37812f015614046b684130e2217540f68195081e419c271876120c61a7c05882e90b5601e218fd4d717a106ce61781b307ae52c43e987b5063e13545e9431fa9621f4c3da94c917a106ce2cf80cf185e05b42a583d729621f5403f85d50b3e4cdc09781b30c1e168438187970fa607542df86e90af2320c0f68267076a34ac3c4831f0a2e10ec6ad46e98b4252c43ea807f0fa6) (ReplayFast.packedGroup 6 0x1c009801b028a02bc060c0c106e619220a3c0072395051600392ea8283393ca6e410d890a4e1a070c68309de038428e8447227d0386229950281bb001c6c440158b921c02009c007002a509c06e80e1002503760038015284e2bea00ac013283603747058015021a1dec68b410d99f60056009941b002a0b14009401581ba382c2da8015040205143bd8d49004a019a03cc71b0009005606e82910b1201e400a810c80f303742b58141103e033c148858b06c6004c9e78e0b0b6a14148c4807923d6478c9d3812f070a0adc9d081470af219ec20d84950d1605243bd863d0f06365a0a4c1490eee35cc3538d5e829335843538d74828f095c35f4141a7a2037203ccad500f10376009941b0026037400380e1858a02ba06ec00701221e0c00982c51605032e1b980ca8143109432a814880270284a13801301c2037409ec2d502471ddc68a40e181ba0284009877b284e33ea06ec0a11c16509c0098d168143001c0098035014202b205dc007014100d60038d128067329434986911921004e00981c7000e3374003803500664baa027c0071b5d00ce00380ad006a004c179875b009e464c94493190ba60fbc06d816501ba545c35994ad25621c540198daf000e0f2c382809b04ce568c92786631a7d026e0038c9a806b001c00982e11ad100860038d44802700d40098021013615ac70582910bd203d42c484af021a0be405d877b18b6311429f80e1189502ee1488589021a382c0a8409b802602360038c508043004c01a80211c16019e3c1877b18cd008600380af157d004e09185690026019c0104013802600d409e8021800e3374009c1230ad200d4009802100cf0a442f48589095e0432010c3b1006a048c00980bb1c161e0c3bd8b06802b052c8f185690041004e0038569029616e41e681d507620bcc0a080ad01be1dec07594df004a0d143e987d70fee200400984c9002a19f465587590eae0cb4927809b0e1a36a435980ab011a019c11f81f48027001c3fb83450ad2052c2dc80130cfa1d643ab870d01620b3463e832d013634fc05587952a7100861b180208283001c06287831605048e01a83b1024605042b58e0b017603d43bd8ce319a614fc2a28fd2827b382c3c1877b19dd02ee2b583cd0b8a0fc407580bb068a02ac14885e922f2478c9d3858b0932051c09e838701ea26fc054807b05b61bb401481cf0d7e0aba0a0c00719ba001c01a877b1b7a001c6d7803502460ec406280eb004a537c3e983cd03aa0b3400385a70e0a05043588d448283001c25e88570a82137c17b857b1935048e01a8123028205462b587830ef617a45808b07095e03d42398af505f203845784141800e048c01a877b1609048e0038e0b15f502ee06f822d03fd01e68c480ba806b0bcc2828079028200d41de92dd01464e8c2b593f306e21bb40914035828201e42b582910bd216242de84af021a2b8401a8d650e0a330c6b187fb190100d625782f902a216d41e1916f025e00d20a8c0f5156e30ac6168c31092e038201acae1198635946b184bd03aa00d4a99414180f203be16a809080e3001c06f8cdc8043050401081ca806b169c3828857115e384c270846706a500561e180350ad2052c0a08071002901e603c80ef02a2337c051877719c10546661807980f203bc0a8815925ba028c0c18c590ad60a445a880f5044213ac62185451ff9060e051877718a905660a880ef186e382c0aac7771871054603c80ef03aa037c1eb8151077a4b749d480a301564e8c16481551a8e0b7ca7d87d30af632720aac7771b661c142d38613193d05460778e0b028b563c6b540f78d261a4463f407981de01e40518aff0eee2bf203cc0ef00f21ddc57240ef800e02bc0038ae3160637843bb8b0481d70f2c8c094de81c310342a28fe68193001c66e40c5800e02ba056c00715f5026e3fb82828127001c6de4091800e35a203cce0b15cd01c604981cc806f08cc5e8400b8e5603da003c07904f21e1401b8079000e070400586e90ae60a2c03885d3070203ac062836d01c21b2498c4037806e1d6c03c80070382002c2b9828b0dba01c41c083eb09fe0a9c1b68229038500de01b8079000e070400586e90baa15cc145831900e2174427f801b02a212fc04d869c806f070401b407980f21e140c58007038230ba003c785000e070418e40798382143a003c1c10a1e07040eb800729421b0439080910932032403c80ac819350c42c594a10e421af40ac80c88123001ca50871527ea1ba40e081e70366136c00d814501221e1433240918382060c31d400783ae07040488007015b1e141fd4007859a001a048c1d7038202443c284d28123002c1d681e703ae06cc1b6800704e216840aa8541094e02c43a987570e160efa003c00b075a1e140eb80ef22fe21e43e980df07ae1ba40e081e70366136c00d8145094617040ea85a102aa02442a085430a421ac46958a0d042a099c1da80ad2b0e1e24171800683cf1e140e0800b19f5075e37481c10a2103de1f491fb112e03dc35c867d2a0a19720e0c2d504f2090c0e082d500161b4c37e92e100e10706164800b03820b041d641c18dd20b5400586d309b2006c0f3820b0df2152c0e085c101de037c8bf81d710f21acc3b784ad0e2a07ec2ed420b85aa0704374800b0da6136400d8de10dae0caca2583ad0f8a45fc25694d50136)) (q (ReplayFast.packedGroup 6 0x299469a8cb702ae2f6c1d4822509ca04b401f834b020615942af801b046e2baca988d848207037419681cb02ae13941b2810301a6086c1b584a68437037419681cb02ae13941b281031a0e0cb406e94ad0e2a072c6e8801b044a055c272812d007e2f6c1b28a65196e34d42d7821a825b03742e5875b06ca0fc42b583770206076c1f794ad040e1c84311812d07420b341e2437781ba15ac1b2836d094e034c081422582ae2f6c1d480dd065a299469a81cb044a555c2b2855f0ad6364400d823716e108969fe80dc82af0cb406e8e0b039608940ab93fd16e1089619680dd1c1608920e5c77b1b1a03749e2832d09ca0d9406e8a65196e34d4259942304222f6c1d5837716d20d941a581cb07ea333c6c7882d0d761ff440785ff187d0dde2e5855f09761ca42528538844b089401f43658ef6363406e819109c90cb63bd8d8c831f0d840c743178abe11c2116c365045909e612b9554846f05bc1a585ea844b16d411293f684632a9c3058bc0816b02d456041f9884a180c30081f8845f145c2658aba83f347ac00b8019062d06be233803e804f009c0d783d0828340348008fbd2602407209cc58b0bc9041e1bb823704f204e417840938902421483a843320f50156261834d074a041c07d877b0d76006c02a8092820f02ec01a8071079a03ec1d2834d04321aec416801b22fe05040fc91f702d60082081cbdb187a08bc5748d8314ca34d4a5187c50f6a33348bf882f020e537c081803f0036136c68342258f06184470585b514ca157c60f819504624eac1128d9d0d5a0dea118c4e50b9650c42af801b14ca18441d58d3506961aec1d58d3506960f2461d8ab918160fd441787f7065a0b3460041578f0613ac6f7855f0036299469a94ad02ae1c5413f82311a2913ae1d58def0abe006c61e8a651a6a0d2c35d44e58f06362a270c4192b5e105a0f7c1e103de55c21a9d55f116e0d4a26fc56103910ebe0a28090843b02ec0564215843a09c41d48214843b0e941d7821c899301c404644c3817600d2030c061074112fe8e3828484db06740f0813304d90dde1bb803484f709ec01f431f897e130c18f84c91ec5125e82d819f2025120624b8445087241ca202c16d02de308a0a9c48102a634f21dfc15d09ca4ed213dc15d0331029e13d83bf014d0a8e20282a289af2bf43c184d68303182c0c080b3179d08ce11986eb17791016202805123050fa668a813307d1135e3bb8ae687b320f42f243cfa22e447c21a8f50879740cc0d0907483cf079c10583d903e9079e1e783cb03cd134e33986770399132626184391eed130e25f831f089e10dc7b2431f88a6114418f44bf8d0a4f6422a843f228d12ee2c085e2895b13c42e140f98aca484c07c841a88230e0ca9644038822100c2f784d68947418c2518f3a895334dc1bf44a3833e406a24dd061033e406224bd08520fa10bc83b448182a605ac62341b18362417a233c68d08ce067c0d6905e88cf3cdc0d18f1488cb473c9b28019001a073c0e4836d02c110462018411088e10bc7b244119eb610ec89843fda4b64a846e943fb8c2e156c66543f78b064c1a1f9c7110be90fb621293cb0cb6374a1f4cd15026e2fda1f2c36b0ead0f5e3c182d31ab10d965328b72860b12c48dc4157a84e172c1f783052aba055a14fc77f19390a262e294df137e1f4c03d87b50a7a0742115cac3096632220d9c16b053d03461d9880b051102de16080c9014b0b041648c6907ae1ddc34982d305920b5416083e50b9a533415483e12a2e058c34b8365036642bca7380a502e61aac2fc83f7045638a405b8aa5159205e4a0b8acf0272034205bc0b71f3906ce15485cd15a22eec6598179016e06cc671431381660c4a1f2c2c105a62b341608c0d05820b4c1eb877707ca33842e58bb329a2078c26c87c5197235f400d43e5814633821f1c5f716f10f5e16082d519bd02de05b80b317622eec2d993c1277208d4121801b176a2c2ca1f8bae87a3009c78a81ab20010f0e8f38500877f181c0598be8876315bc349869b1b550eb63498ba4873f1a443498c02872b15dc624438797561a6c5f3438182da05bc613437f9c32375c0cf8e3686f3430c79d81ab20350c962e2816d0649001e003950c86ef001c4414367800e1aa201fc007007d0d0e0038b8e8677001c59a432f800e31b2195c007167d0c760038dc08633001c65e42ff800e34ba17bc0071aa90bd60038c5685e3001c5c342e3800e352a170c0071ae10ade0038dc68567001c62e42a7800e3062145c00718690a0e0038b6284f3001c5a54275800e346a139c0071a3d09c60038d0084df001c691423f800e2e4211bc007162d08b60038b6e8453001c6434221800e328a10ec00717a908560038bc48417001c66341fb800e2e020fac0071afd079e0038cec83af001c5764107869605ac1e680df020d07563bb8c36839b1d743af806283970ea49699582838f29946a341c18382070e1f6939683830dfca1541b387ca0d4a0c5c00717fa355469183431b8d060e2da94a882fb001c6dd4159800e0564354417b800e2fb20acc151046a16c42c38a650eb6508c0ac93b707de4a24a5680db29ce05ec178868707420b2c1e241518f0605420acc56b10de09cc0be4151a846556a0a4c7050ae900761cf801d00090056009801b0ac600540038d69015f004c00d8563002a) (ReplayFast.packedGroup 6 0x16c01f85b314ca4acc06d8e59266506360c69442894b2c3c0598a96869f0d3c86f401d832a007206bc2cd01ad0bde3bd82f6893f0154046449d828e0a2a17ec2fd208d120609981030aca106a23acfaf1dee0c7c7d844719e660d24798446f88de0ffc1d0831f1fca473c7f4446f9fce0fcc1bb8ff9239e3fb2236c46d1f6a3eb41a48fa888db11b47d383651f5511b61cf83ed1f49119e3bd818a88c3004c00d44599ebe0cb47b44455a27a45341bb8f7488a743a41f990cc88a34dd4096444f9f9e0e8c7ea444d8ac24712225cf15089314347994347806a00841a38090888f0dcc01f44458b921cd2221c5f708510ae62b182b88883017c19488a4887f0d9c2da85cd0232044c5a4443da18a3cf40d2906488771ddc61440f98b6612c440684930c6603e221cd0910db2421221bc56527cd069e79790bf034e415a21acf6d08da3bea0bfc0232a3a05fa219c5b500264f4c00d4431810a3c52068c13501a110be15b877b05c1108e05c84748843108c9e9422d81ae08b2207c40f21be43c41a490d0881f103c1cf83ed2195103e86e8365219d10369e9858108464ebc43544038b9214dc2c085e4880316c427e41398b0604e2052c4590149020e04180a487ff112c05243f3889a02921f6c44901490f6624f80a487af12ac05243d1888e02921e7c4450149020604080a48753114405243a78a9a02921d2c54501490e8e22080a4874310fc052439f887a02921cac43b01490e0e21c80a486f710dc0524377886a02921b2c43301490d2621880a4865b10bc052431f88aa029218dc45301490c1622780a481e70e9407940a78c0e029a09ec2e5027908ae115822885eb0f34aa742ed8eb6135a167c05b07d905661f88158815f03ec05741bf837e12b200ac0fb00290a6ea9e840081cb1824072428f8a5e0bb2142c62d242505361d2814c84db16d48f1804322e904c697b954301c1024e62f805b17f2353c1368d7880b7024c02d40c18886029202dd43509b2024406080c907560a146e8800700b604c40fd803505be06cc17a8705026e0532142d1f700410306060823080b70daca198383071a2234049956d0e520a143a8823100b61182142c6530c5e018c35c82308127157c1d187292782024c8d3842284db05f42e593b91b620d2c0b58de704bb154c05242338e460ffa118c0c502f9007600e8876845f15942ef85dd26f1056e154871d28020652049c5c907b1021604280a480f300fc03c84af17061ddc0ad40798bd216d49f8822f02b60c6c9d4803f018e4efc02482a90146006c0ca8565164a029418d817100f20b6492d87410836024a117d40116a908b6356822f1f3a089e1cf8394814f029c64b40b5816a08c2100c06b2a9a49a40c941c983a2066401f41af839206ba0d1c5130402068c0d68f1e82930524052421b89f605b42464201a082401c0d38f0e81c3038405241ef893a02920ebcc3702da35e20e9c633242503163c180910d9a031416980ac82af06741194149879e51047a6843b222904f61ab953682170d5c085831482670c7c05240e985a603a2096c46f014903a60749319276e0eba081c4030149037620780a4819b1034052c1031ab2037406680a503ae04b45ed868102f207ba066c0cd1a0e089c052812d05562f6a066c2d3027a02940968bdb019a04cca648aeb29a2322c3bb82cf1b2104ce0968bdb014a075c5b58a99297e2cbc3bb82cf16e10336099813d06d203740968bdb014a51bc0559571025e0ee40eb81d3029200fc5b98b6b153208b42d985cb1c0213648598727297e34d400d8b2f051e53542e284bd0842033414d87d3192a384a0a4c13d025a2f6c05294c915d653441648c8a827b04b45ed80a50a7a0fcc06e4133814a03740eb812d17b62c8415595712992305c09783f3187d029611380dd02661f2442c87cb0ff21f148bf812d17b604f40ab8149182e0edc1f0959b02f2059468485eb0b520d143b083f9077631cc0968bdb05a6029456980b327f5052606e87c522fe04f40ab8681059230045358c0b02920b546214149825a2f6c1db87cb0ff21a4c318877727f630ec6c680b3060a2ae209ec64b01ba157c09e8369040234d439881490ead04f626c8133027a342a100c4d90d0208043e2414984960d52099c7c522fe03740998149044e361c0abd4d514ae09720a4c0dd0266075c0968bdb02ae00fc5b68b210b6617340bc85e502922daa0abc0dd02660b5417987c910b2075c0968bdb02ae566c0bc821b050a0f5c1968d8d2a92507469a87ff01e20d24136432d8f92216416a80dd02f204cc10d8777050b183c6c8415785aa310c0ab80dd0f9221640998c410c1e4f1461f425d9a6a29946c64133865a34d406e82d5025a2f6c17981d70abe13641b2803f02660d2412e828502f205741b7900e850b310c3bb8c4484bb1f24404812d17b60a1437f87c5101e0e9c38a874f04ba1d4a100d17f04010d96abc80dc865b037409682f303ae157c1ae87310eae4f049d985b304be09ea127c5350ead089e0eb8b68840330f4aa08d8c83af0b54169832d03ae029416082d30b66093c10082270d8e03d47ec862715d10cb69e881d786ce075c112c2d50189086e00d83d71b25072e1f1824d0e7104b60e582d51b1604b406e41cb82063562096c12d02af1ddc6c6412d8206028c6ac41038f06072c1b280dd065a)))) (q (q (q (ReplayFast.packedGroup 6 0x44020a7c39522a104fe1d586bb069a04fa08ec3db04261ddc2ec8d14822300ac16982cb06ce2ef46388d05076629940688cf119fa47944559580810f04440548b9d010e1dec16580a9023a052c113808700561e0c68a8c67287e0344626414b818e0d9a08ec11101520b4c1b3811d186e2e642da924502324acc0aa411d822202a41b3811d0b6a491408c92b300cd04763c18b9e822300ac0548111010e052c08e812f026a3134388802b06d60c5412a8198823b00ac1db811d07920d2c1fa8dff105d0476054811d06cd052e01583b701520d9c2b28c4d046e04763c181c700cd044e1bb907a822302a40888c4d0226047409fc7831a29047601585470179044e01580a905a60b2c61b8bff1b923052088c0d105861b1c06883670aca00ac1d390f5058602a427d40d1a78a0d9a015c367005615ac06880f78ef6091a063c4b11342031c19340d185a62d72043c0a905a630ba03bd41106cd00ae1b3941106ce00ac532803f005601dc0a8836680ef025c1af811103920624321808700ee1e449d280dc80ef190c04b835f0392062416b82d30596053c6b593a501ba4a0c07b8076810f044404b835f039206248c582c305ae034404386c70cea19ec263866f04ed03468f9809703920b5c337824501a1036e9128a4680ef01dc06d839f07463de206dcf67063e454203bcf7f22c60e848a9402b888e00ac01f809701b6044405481cf039201dc2cf41118ad60d9a06dc03f06ce15ac06d410f9e76434c1bb90e081b70d9c2f4803f012e0d9c0e4802b039e059416182d705961ab406d814b1c1603a406840db85961ab416980db09e6043c068829502b20fec8b2915707423e0a087c2cb01d303a412240db85961ab40978367015208d49e2859b01a20914113824f07560f340f287c522fe534c0dc402b805600fa068c79101a100ae04b83670ac2072409781cf02ca0b5c05482cb00b600ac12282270762036c12783ab288a1f4c3da81e50b364f0206dc3670b920a42015c3670b920a4416582d706ce1ab416180970ac2073c9d981c90f2200ac068c0d11ece3de41a48f5c805711948e8807d0056098a068c0d122820e8489940d187fe0ddc8a840a985ae036c1b380d117064fcc13980db069e36742d682cb06ce03445c183b70ad621bc097809706e6113464e80b903d21f2c42881c503c2173424c811902260cd41aa918502b20e3c09f80a908b6108a068c0db069e367416982730596034408c8335021e322405c8354821f367408780b91939043e3568f9d01d31dec1d840d1821e036c1a78d9d04e60d9c2e68503066603442f694cb02220d2c32b877b1aad034613980db069e367405c85ad01d20b4c6648d73048a099c068411184e6036c1a78d9d066602e410181110239080e1b385cd0a06036c1a78d9d0596187c2ab411186ce3e5c2e68503069e044477883d106363e4c0048f9a821f036c1a78d9d04e60d9c165944d07ce327492580b902260444087820306af3e547cb83951de10d56165834f0d5a03a436382d307f609147dd434f9c220d9a199c0db05963272139c2d704e6036c5f742e587463cd2019c24f0f6a560c01940db8f06036a159cf3d21c60e841d1837721ea43ec86a8565296d036e1b380db09620cd416980e90d9a0fec36382cb0565036e06d82d301d21b341fd86c706ce0b2c70882b38d5a091488040db8d9a0d9c07486a12512036c02d8a650bd20b3c6ee93f3255e1ffc24042ab8bf2104c2314273887e09f41b3424f870e2e9c34a83ac848b0b4c16580f719121a4c34d8d9c83c7114c79a4107820e105431b861f268e12840ce81e308d202141ec8f730ec23dba0f1c19d02ba12849a3861f082a17dc083824503c60b5c1f441e383de0ccc0f1819f07461b6c8ad91490d6e421a122c1070c3e4e1c9a3800909420674122808508d20b5c1f481ef21d1041e20a8637268e041c30f8f3b0ec23cfa0d6cf37073e3cca083c4150bf217dc2fd8417001a003c9a38009033a041c0ae8085035a11a425983e923d2118c12783a3069d093e87885dd0bbe126c7398e710071091621a8f7e83c706b41ff831f075240cc0049042837b0d5c17282570496543c4ab418f916201f41aa413b897604ec868832d21bd04ee1e78383219502362bf8581049d002e85d90b906ca4302003c0910e56016c003836304621fccaa481e323f64fd435885890b7a1ae400581bd02b210943a380ad01ea13247e7844f1faa0e0c04689bf0191001e00393f50461001e3b382472a9205ec26d8091000e16bc11891f702760aac3e488590fe6091415991fb0e56183c35c818f18990916aa382448277001c1538273064a04ec13a44db801608c209dc3610275002e1ab800a836f0e9c04281b689b3449488b8365223d132e903875082fb0b540be44a5894a2cb225dd0db219a0d9487444ad87ae2a72253c2d5083b2e0c3bb8246878b16cc20e43278b66179c1fb85e927d220340288436853b18a40814247970a0f140fd824703861c540c8803f14ca016c25684b1053a50749e28541094e0c9a14ec247053a02da256d1b9007d12ae5868b57017a2d0a253c78316c22d3c58f8de316bd0c9e5ac8b271716378c5c442478b9600fc51c805b0036299412383271649091e123805b14ca0654aba43c5894e2e12030c1db078a0182253c1fb07de174caae82072632) (ReplayFast.packedGroup 6 0xac02d801b006a013c5d995190f8a45fca6a8a651971013e1e685c50932037c0ff82cd0c1500d66618d6317a2537c14087d2804b001c01584af15e60b3416a802b15c22b340158aab005607c45624007805602b405d80610ece126407783f1079a00d40bd8007042a013c12380ad00b615a400d802505120d1407540258be2009418c403581de0fc401580ad015e00d406f8070806b00ac0fb80ef015a02ec0578035093212d407a80cf1f9a053491191f1090a015a01ac2cd006901c61958055041500d6030802b015a12640388147029a03241da826703f600ac0568499010a04dc08480bb0c0a1eb401a91f707aa00820a6c32f0fa204dc19d4147815a01c4205814702f60c4c04d41479b4e118209bc085137d03ce82d906106ca4162062d549075e02f6062817c809f05ec15684c28097010427c4013843a00d4048804f00c2012c009877b047e04dc3828147058a0d840f380bd01e60b7442f828d0c1e006a0a3c0610096024417b834305be02f63bd82b7048e1c1409b814c80970244025821d015a0054030846680970874030842f009609bc3bd8270809702b400a817b08ee02f400d4013843a02b403080130036012c24e80610122015433e877b031617f45c2404b812202b400a804a8027063c00981c5009701840a380ad00c2015402541c580c209c4170828b03ea0a0c52b87d310ae183a0c7c09100c2063c3bd826e831f01840bd877b056e02f61d280bc80c30b5402d82d7038a15b4230817b00c208740c7801b000e071c0f280bd03c107961708275004a0b8a0e2c06105ae08740c7805b003603bc0e284610d6205ec0e381e1004a02f417141e185ae087401a41c7989a02f415341c580c20b5c10e805b003602b40fd8055189a0a9c2d387050ec604dc079885e831f016c16b801b015a01842a0818f074a313417884610d6205ec171821d29aa09d43e980250f6a0b84a6882c90441063e12e83a70639018616b801f05aa0b5c056821d002a001c2e983ef0eb652d4a568623059a018209fc4f5031d024e049813e837316cc97241b7a1a643e41b290e0836b0f5c1ec8d9c82330464866419d88e20ffc1d090ca8333193c2204189831244dc7ab83a1225906260c483ff06ee45120c4cf6106923daa09fc13f2275055629593ca827f45241bb8f6e82333cd41bb90da81a33cc41ca90ca815305bc0db409381260cb41ca8f5c812744cc1e88f66806730cc0b58d2c80570d9c019802b01a20662019d3ef005700cc09f82d31ace024c09f8033015200ac08c877b18c1046609f80a900660d9c108878318bd00ae16b8367012600ac9228119027e00cc16985b525660df2015c13f00663444015819d026e05542a0834d079a0864418807f036a05ac16b813f00660d9c3c18d4f14ca0c82049c189015204fc01982d700560b4c049415583120d9c9ed8154833b04fc0198dac82ab02a40158033027e0b4c0aa809386ce066453287830125066609f803305a60df20c4c03305a604fc6b3415586ce00cc09f93db0b6a4fdc6d6802b04ba0b0c363848d21e9053e18d8154827f04fc1b393db029d017602e84e902cb17dc155801723d105668798f3b063e0ffc1d090f921a623648704155a092067c844414f829e016c1699592829f0b4c6b5805b2ab504fe2af836682373cc41e78f38822b3c441c18f0c81d3405480c831b1e11031e07480c707a20f3c7a940e9a22e3d441f99124818f3d3418d911a811f0f448684087a10a0f4483b4077819a4332029c5b5011d00ce16b82cb0066014c074811506ce01dc2b282cb018e014c356802b010e05b428280a9023606748318023290648041bc411b80560674054836703061abc0a190630cf2043a08ac36700ee159416580c700a61ab408a811b0c3e491409f90eb21a60f3c12f90f8827f014c019808700560b2c12283b1049e549414f87d30f6a515c3bf8d9c8187053c7bc4077805600cc02983a705961ab407490f280a7014c1b3856500ed014e1b384b10a0a0b2c0618053084a0f8c2a78a3880a70d9c06384b10186055401980530056021c0b685c50206095c09f83ab0d760d2c2f4877b0e821d1c08881bd025e0bd45e6415581860d9c258811507ee2032061c5050186054621280f98bee22fc20d40c386ce031c02984b10056021c0b6819d00ee4dd40618351064e170c08a905b20ba0e5478a40c380ee0d9c06380530962021c01580a9027e0eac35d834507ee0b0c07c80c3083652dca82413f806600ac04382d317a2359419283db1ad90476248880d07c6093422e8425053a018a088c74d05d100ce1b385cb14721414054802b033a0d9c5328195010e05b416586ad0066091483140338596031c35681110a0a02a4015819d06ce29940ca80d1010e05b4019906282230d9c2da924502324aca019d52500661f4a063c02b010e05b42e28505027e0b0c063815100560b4c180811d00560b4c08885d917b10546015819d01520b4c1b38a6501a206540ae81572001031e015808706ce04fc0aa8151018e09120aac3670596031c356415186ce00ac043816d0a0a0674054815502a2172c5328def14720ff40ca815905f241fc792837720f10546161802b010e04fc0a8415986ce02a408a811b04be478c9d09087211e0e0c97b907e82a30b4c0a8415585a60b0c0158087027e03440a8c3fb0d8e)) (q (ReplayFast.packedGroup 6 0x6b418f83a321b90aa61b087fe854f40ec1b29032846306ec06283108377002420a861f082e17dca468132818303040dd4189831208c47ac832d1ec50a8ea5b828500a20742150d3cd07ba45f214dd2f903a10a560758414846306241ca83d1225d06e60dc912b0692446a0dcc41f06ca0a6a04ac19d02fa09f4118809502fa106420b844303710a0614a9122846308c41b9817d05021d5c299840e853f06740be827d81d604da118c67d04fa025c118829d81d612da14cc55505f90a5688a83ed2241030606083050529030614c837b018244c214cc29922710a6e88c839f22290a661a49146852b06ec1cf83ed22590a4607581df23690a367f8831f1e0509f60be814484eb067427341bb837644dc8978383227d06ee0dd914506ca45620ddc32d079e453a0dcc27d098a06ec13a40138372004a145c2b300250a1e26f8012823b04740094283886e004a140c40d002509fe201801284fb4f5400942778842004a13ac401002509ce222801284e30f14009415b82b6004a03cc079002509b6136801284030804009426f862e004a117c22f002500be017801284cf4c4c00941398272004a12ec4e10025093e1518012849b0efc00942458a06004a11fc2cf002505e60bc8012846f4f14009423587ee004a118d3d30025060e0c180128383070400941c38386004a114c2f90025089e1488012844b1c04009409f813e004a110d2b30025087613e8012842f374c00941218242004a10ac27f0025084e9cb801284232994009420d9c02004a105c5f5002508266fe80128407383c00941ff8e3e004a0fed3bf002507eeacd801283ef554400941f5a7e6004a0f9d4cd002507c6a60801283df51fc00941e9a74e004a0f3d3a900250796925801283c34ff400941d5a782004a0e5d3b90025071e9fb8012838b4f3c00941b5a5f6004a0d9d1e3002506c61048012834f42bc009419d8b92004a0c8c5dd0025063e2ac80128317159c009417d8ac2004a0bdc55f002505d62d8801282af172c009414d8b9a004a0a3c4af002505162f480128287179c00941378bca004a082c5e1002503ee2ef801281df16d400940eb8b66004a073c56b0025034e2e38db8818b497c00940bd8aca004a05dc0130b66194c1e1407580ea02ec7ba83cf1f0102ee1f983d122c102e62fb841a80eb450c7af831b2279014e1c183a31ee9012605c8aa8807b004c2c685850bca000601e804900a6000405e80130ad615940ae855f095e134c259861f25ee11a47168e2506ca389a000c01300a6012401e856b0aca0574000839d072603ec1438075095e00fc29183411c3602ec250407582ba1d6c1068e1b02ae1e0c1f44053802615ac1c980c500a60a1c3ad807480a7004c062856b095e014c01f40c58026012401e856b0aca057405e84b308d2386a05ec393050e00ac17640bb8c1637da024c03d00020e4c1cc9407080e00ac009856b0aca536c3ad92b700920bb403ac20d00a702146ec404980264adc2af84af09a64dac024403d80260e4c2c281f30176509ca6b855f021a02f4a03803d095e134c25982cd28fa200c024d1eb025900f600994270b0a45bc0a1855f01a607cc024875b06fa0314033805302da38e4009855f00020e4c1cc80752906065401e87ec81a7004c2c68393042e081caae8196818b1d6c1768067010a03149aa8dd8817b004c3ad8079017902ee0098565017503160b68e388177004c2c2916f005610cc0af855f23d6004c2c281f3021a45bc015843302be4adc05d812c817b00fc5c284af03f902ee3af83990b260192059ca79002502be9f08012815b021426b40ab8cfa12da051d07520f60d94842406780ce075461c404f836a013c5794091833a3cdc86e8377219d007e3928d208027004c01580ac802b0cb478e4013817a02440098015046203ec00f8144802b004c0fd8091093e08c2009c23101f6004c2b480cb0e22005410a817b0cfa0dcc3ab88c1058a028c06280d305360b340a285af04e20bfc10580e70451028e11882c501f603d42648fd51fa60e7c18f8fcf275e3bf204dc09b01f602f49d480ab0166006c05180bb016d028e16a80bd015e02cc05b82c1059201e407d801b074e4efc9d480490156028c04d83bd05524f340ad836f019203ac07795970d8e13ec8468fc50aca11cc0ba8c4c81df032478c8f210aca313407781050e7a072c79387611e4904163a8956b0dfe302463385a70c2503be3a0824b1e520c8c78b40eb8876351a064c16f08760e0205dc0df020a537a059c71d017902be05e80fb0865026e11280fb010a10cc03c407180f6069c0d281b080c30214a594057a2e251ba02ac4bd0a8e0a62027c1ef036a2bf201ac82123d10096a6d92b680430f4ca6c4007800e0b1c00381910122001c0c8802b015a00d4012821d002a05ec15f802101360d1c15040358056001c0c882c7015a1d9c0488055048d00969fa80078056001c25785cb004a16d405184331bde00d45708acd14ca2bcc01f81f715ba05ac02781b315ae535c3578af7019a4162027c1d90eb60654294851f0eda1dc49c08b1c806b001c5328007095e00ac0128433007e07dc07a85cb0e3a4ee400d819505f205b482c8fc101be115c0668cd4804b0b54015805b003617140038025095e126401a83cd009e2f8466a80df03fe02cc1668c8e809f001c25782d5004a) (ReplayFast.packedGroup 6 0x1b1c07a800b034241543358fc0811705ec00d80e701da07ec6bb82d501f60644253821f045a022c10686c70281022e0fd82d5046e022c9928140811742cc0d380b10116189211bd2af034e0b62116c17b017a484c93a85fb0bee4abc3a881a70e71087e800816d045907be17593cc801f06449aa8031001e008c1ee94f483d705641e581a1055906667908f1b07da3c8a06fc19901be07ac37082370ef611ca0f5c199046e11cc16a87770dc50726371877708e506fe1838af88333115c62640c982da0322087c10f0229063e0118195066e062e8c88750821f043c719819f03560e5483741659e460e0c78f410f822a043c71981a11e460e0c78e4115822a059481f83952085041e01f94eb020e03a20bbc03f009e3092086c283090e043209ed375037e19641e0813c82d316640b3d1af051e1d420b2c11502d20c6c81d405380a645847c0839522a9056611c82a6810f0aac04383f3063641d200ac0151e35023e0f1831b011d05561ca83a32109047e79c83831e65043e7a88f4f07063d4a086c023020305340a140e381c61362068c0d1065a0f4479940f98a1a3d82071c0e3065a0f3c89140e3a2360e0c88a409d81d6050a049c11108d1000e0718003013a024c061800901d652dc02681008187027407c80c3072a0e8405e915a818703e4001809d22920ea405e80c281f3000c7b3809d1ede0dec06180e3012603e402680bd296d03e607c80eb013a04069f4814281f3000c04e809301c63d9c7b7837b018602f400440e3813a000c0718f671ede0e0c7bf40e381c60c6c1ca915281c7457c1d19148813b000c79d809d01c500ee00080fb03224dac02884f1090a11e444a82c70bf600ec093817d099d038e87083a321f1027604e8003021d036e01f81470999027604e862d105602f4073874d082a0de40a3841c813b027487940b983960a5409b409d80063cec1d090e0810735b43c18dbe80df01bc0e4405981f6064420b8415001e17ec2fc830b08c60b1a01dc051024e45d4a834003800600ec79d83f321f100eeaa1819d005a04dc0758158805b05ecaa14003817200ec001808321a601648f091131cea027407c92f124b6423c882832900be1fac3f791ed0f7e036c282819d0a36063c954848926ea41347dc910d251e00b430a85f7043e47a4179815e81b7027492d910523c2444c978908f00be1fc42158e7505be457c0a88a5309e23ffc826810127ad02768f0911301d639d401591630752457c23c809d220a036c9d2801b0a16423a06dc64f1cea14140ce85990a5a423c194805f0fde1efc43892a903d6413497c916880b3434c05c803b000639d4aa191cf001a0164a5b40b98076000c73a90d300bb0c440ce805d04ba003c00691e9120a17dc20a84e7049d000e76f8ebf0c5a000a041c03b1eba3dfc31686550106523420c40838c5a37a473a9543239e003420d805984e611e4062403b9cea01647ae8de9010200ac7bc83051ede00ec7c292f91e2602e40758479013a47848828f4b010614140ce85990a5a0ce479240b98c6e02fc20c800f001a0c444828274807702047bc83051ede37a473a803b220a14c404e865f279601748f4800d04b90276075847902a900ee0408f79060a3dbc0158de91cea1bc401d80eb08f247847a580830a0a06742cc852d02ce3c92041c01b274a142c792403b9bd239d43238f45056a134401d8f130622067402e408182f6062a02cc31b21a601640408083062239d416f815109e241140cf92f1210d020e02c831b1cea149c04182df21d5020e9b584a28103434c18f8059010a0204041831b22b602740ce8ed71cea478488880b90d32017602e879081730674282831f0636456c76b8e7501d611e42cc852b0a5a44148458199033e1bc482592f922cd027627a91110c8a4e941888a532542422c2428ffb22ca3edc152809d01c5016618d831f00b2456c05c84f522224e949e5831114a6422c88284851ff6017c06d8fb681730c7c18d805922b63b5c73a819d017205d4262859908f2059420c800f001a241205cc2b523c244440868fb7033a141476b8e7501d611e42cc852b0a5a4414845832900be1fbc3f887bf08564aa4523904b1ff6014405c924c80b30c6c73a82b905be03e40c58505031e14942939375220a421c84c953f23c2016430e910f0652017c3f587ef23da1efc10f92a902ee0bcc822811f0c99062e05e815081f305f40c580f903dd0ae601f818b05710b7e07d819108f20b7c163851b05c747ac2128019246108e611c8383079e40c211cd03f065a40da08ac1151e1d014e0298f6906364532107c20f22c20c7c7ba420f860a0ea47c041ed88aa11641e88395226905ae3298629252a07048f3416987460e0c78740d986c21dec58f8b6101b22d3a0b3c6f10331038e071816702d207b2071c20f06ea0c0c3f887a9047205ac07142e1a9b6068a16fc1750322138c16342dd88120b1a16bd01920260d9480842418ef635aa0e1c24103c905ce10b81c302e50b3e05e817b0b2a164c1178409004d0b2e1c8839703b605ec3a0895703290b1e2cc813700030e2c00042c39e7243c41d090de856f417415b905a857f033461042b7865a4162159c4a9007d0a9e1539042855b41cc1c1907685573c7c78d83cf1e4501ce0ed81b5040e01cc52983eb25be4dc2140c023241506e60dc8280835b))) (q (q (ReplayFast.packedGroup 6 0x30ba055c02b003500ce007817b1ace039c01f8089002e02c401980d1001e02f405540d18e8e004c00780e7017a04bc0d0803723b60522055c03f02de05342a08635098234ac6938bc9097a1694149403381ce00fc00780bd0a8200cc0b68c4d173204d405540338162039c01f800f02f600cc1088d7b0eee19f40eb40b1802e004c09d40ab82da31345cc8c2d097a169ca6480cd0a1102760a982110ef6312a00bc02b0112039c01f8013096e0274096800b002e0b5c021c1a101e5005e01580e7017a4adc0128043002e0064068826c8113004c044802b016202ac09640d1859a0352058c02b02f6039c9aa8011040212dc16286ce813f000407d819102f602f40b382c6813b00ac05540898026043400980d10111024e3ff8195043a4802044c013023101b633e804e80b3059478e403982aa41f418d907a805b0a648944013805a003c0bd80e7017a004c01d80590072022403682850117009c06d4089807e187c013406d8026000407d8191005a05ec05e84790b3201b400884cf28161bdc3a8406d80260004016819101f611e42cc80bd01ce05ec02c80390076003c015841b0bf6133c00c8099004e01a6123877b16b900e600080fb0322008c20d84170bf611e401c40598026000407d8191005a05ec05e806907ce081c0f2806d00b211e40b4406d800203ec0c8802b017a52dc00484790d2e1664072840880d3004c0c8802b02f6039c05e8069011652da034c0e7002600ac0c8806d008e01a2036c0bd26ea05ec073826300da02240da87ff0cc2062a044c02b017a48d43a88697232101b615882028027039c0bd806d00260534015808901171ffc102820707d61a5a044c0bd01ce05ec016806d00260534044802b01664dd4007841b27ce105c2fb82150116024caae883708220b6a049c09904c6477415881c2811703ac2fd814d08fe122439f8409099e0fac0b18204802701b40a68089005602f40094089817a027400440138026011c1f381e526ea154434b4013a7ce105c090809f002501b605e808b0452052c05e808b014652dc07782210102003c0bd80e70112024c036801a8127028c20d85f90bee4f9ca5b80930ddd028e02680510365022e045867d0056022c044823501ce003c04080bd01460134023805106ae041c08780eb048e124c352877b0949028e04580bd08364f9c20b85f70bf21bbc0f08093858a1b2a044c17b01ce008c044408b81ce003c0158081017a4dd40bd808b009a011c028802318ca03fc57e8ae10146024c8098f09072a4052051c0e7021e1dfc123408b81ce003c015817b0036020405e94b7082e03ac110808900db01b4033c4cd02da019a044c0bd296e4dd40bd80e7031e4d54131406da0b641841c1905c805b00b40738297017a4dd40bd81db032a0e241cb830f1c6e386472b85f31cbd012e015801b1c6e1b7c735402d83ba076c05e937502f6039c01680230612064ca5b82ae805b039c14b858f0b0e003c383823d0112050c1bf80da801f05ec05e806d02a200b4169804b0116003c0518086805b00b403640a380da0b54169804b011607ec00780e702f6129c05e801b01460e0430c809b07ae38cca6d80c9256a069a051c17b00da02f409f80a080db0b54169804b011607ec00780e702f6129c05e80a302061d0410681ed003601b400a80c9280218aa00ac01520ea044c78f4015802a0e541e8907280db0524719806d016206ac00a406d834a01b2051c2d505a6012c04581fb001e039c0bd84a7017a4dd405187411056044410681fd1c66006c0a080b101920f7419e40b1a00a0e5478340a3817a4dd4169804b0116003c073817b094e043c02892f908361d44051940119ea0b62051c15d244e0ee4173406d8a1a0684786404b8162039c045800f02f6129c05e82d50582097c025806d045a4bdc08e406d81de087a025c0e704aa097c16082d50162022c0fd800f02f6129c05e83b90036038c07781e719ea026c025955506622bf430c855d00da1b1c21c80a307064202071c17b01ce097c05e802525ee022c00780e7094e02f4675921302b2038c0d081eb01460f3c196907c8163022c058414187d20f5c234411d82ba056407183e908d206841eb80a2816309240f7408b801e039c0bd80bd011602c40a683e102860fe401580eb070a00c430f91d3021b097c09d40b180460b4c9aa408b81ce056c007817b017a08d416a80b1005605740bb80eb028605340ca93cd077605fc08e810d0925003e16080e7011602f40bd800f25e200ac0a0866104961d44096818f232207ce34b81f28283039c04580bd02f6003c978800101f606440158141046e0654150874108a2098a11bc1db03e60f8422f81630e7e1664a0582a082830b54076c02b096d02c60bd80e70d020b440ca400f80560b04007408b858200ac16a84b701f6039c25380bd0282022c67a8243034e1c9caa5815d252a4abc13483bb004e484c07684948117050439e817b27961d040fd82d501f600ac07384a7017a086c12a8249016e55540f7822d0162022c10fc1fd077a057c025414183f60b5401580e702f6129c106821b049207bc0a0421b8d8e10f410d84310ab9050616a820d005612dc0fd800101f60644073817b094e097c12492f7016e1d4411680b1011607640fe81e708fa481c117408b8056039c164824904be02f4012808a8163) (ReplayFast.packedGroup 6 0xdac005400f8002002c3a6817b017a0044007801327ce4bdc00cc1e3011e046a00ac00b02f6039c98f401382f622fa007c011001e0004005874d017a005408193e7090e028c0a1814d0002002c3a6810300a2045405e93750e961d140bd80e70046005c009836906ba083406483588027004c03393170425005e01c8058802b0044000800b0e9a02f40e9813a80270fa43c180368023004412d800a80230004008800b0e9a004c015804f21b60b9487440138002002c11a801100061d340818745017a03ac2498221009a106c8dd806305150046000800b0e9a05ec05e92f702a208d40f182670056013a007c0e708390006005874d01ce003c97880bd02f64bdc8f5800d084a17dc20d801501f6064400080130056051c11f80730022019a00ad06120b20fcc78a4013a3d600340fc81df03b2077415994db005100461b7800a801f00ac005874d01ce003c008812d052e00ea008c00b01ce02f41b58054801f002c12d800f00161d14002802b0e9a05ec073801b0896004425380da8023125c1d1849a801f00ac005874d02f6039c05e800f025a004407d81910ffe065420d841703b617ec23c82dc80230d84005400f801605ec1b08030801705ec07380bd001e004c00b80150056051c00c802d0066007c23d845d004e04b40db802505ae002c01893550022011410086cf0576042c01b88a309720fa436d86d121f5002e05e80e7005a005401580190026009c0968025001e002a013c015002e05ec016814701ce02f497b92f123d6536c01340339ce239941b283f31cd64bdc6eb401f8032005c00a819101d6004c007817b01ce02f4163809f003e0b8c005402d8032005400b81d900664bfc016847d013d00ce00b801503b20064015801302f6039c05e801f08fa07a41e080a100aa04b2016c0150032004c007817b01ce02f40c180a10017002c16b804301b5007e00a8191002e03ac1638019000205ec05e8032803300b400f817b2a86004c00c90e321aa0ddc79e4019802a1d0400c801f042e005c007814707f61e0c025402d8082006401580e70d9e06d40208019002e00ac0bd80e70d9e00b41004041802e00540a3800f01ce133400a874101ce003c00b801f042e0064002817b2a861d1c0158147017a097c16d82570436033c0ca802309ae06f4900828b010a495c95e401981ce00540158017003e051c00c819102f61d1c3a082ef01ca01042cb825f042e003c00d802b01b6135c064843080830654104819680331d0400f821702f6005c00a9543001e00ac0a380e70032010423d825f0006036c26b80851e7a018e368804b861a001200cc17b002e00540a380010056039c05e85910b2a1024267822f0022006404c8027804e1072020c001032200ac07582c70522076c1c881dd0736012c8d992390325007e0bd8017002a550c3a08147032200ac075801301ce194c0b5801f0d8e1b0c22e849500820b1c0ed81d900960aec0bf4041802e03ac0098015028e05ac329801f0d86117424a91bd02f6003c015800101ce02f42ca8409099e08bc00c80410115007e00b8015028e05ac33d86530e820644075801302f6039c05e87670382084c0b982470d8a0e4422e9453092a0b3c2678019022d005600780e7002a2d7407380f7002b00ac00b80eb02f60054073801f02020652016c6750cf607340a681db01d604ac094826500c9007e016824b0422004c0bd802d002a1d043a3801701d6039c33e867b0cea0b2c05d801f09aa088c031853b0b12050a031c017001e018c3b982da803f073400b80eb017a05341f3801f08120994031405582be4ada00ac02d04be00ac009817b005a550c0a48015034a1d040f68449003500b6009802d02064bc4043808902f6004c01680e7048e1d9c08184f5279601d419f823a805b004c0bd92f70275005e009817b01ce00fc00b806d005a01dc07d805525ee022606381a502363cd203bc01702f64bdc03b8191011201b4016801701ce00fc0bd80bd03f2397c0d28dd680ef0404036802d02f6005c073803f002602f49e584f5067e054c015801b02da186462683d900ed019e033837c81130004059406da5e2005a02ac17b002e47cc97a80e7017a03bc07d94db005619f40bb402d82f600b4aa18016805b005c009817b017a00b4043819101f6000471b81f8806708bc093940b099500b600b817b25ed005e00b808900260adc073803f02f600cc052806d005a02ac05e816d02de313402a8b9704221dec5d0402d80da029405887410112039c01f8013017a0274057802d2662057204ec17b015501b60bd80ab01ce00fc05e816d02de027401682bf189900b6058801301ce00fc00b8741005a05240f681a50a1a00ac0368f60805b02c46ee80e7007e05bc0528747002e02f412c867d0056009402791db213200b40918cf8813b039c01f816d0066022404e814d0c690276073803f02f602f404e8c4c814b00cc00b80e7007e05ec05e821d015605b462680a5013b033404e40a58162005c10e80bd01ce00fc0bd80ab02da31343a08089002603440a985a701490346009874102f602ac10e80bd02da31340b785a5014a308a057c0af0a1a44540d09030815f44740d09038814b12f43338541067e1a8c05784dd10b62124128814903da069428680a4815f04bc0574033802e039c01f800f02f600cc10e80ab02da)) (q (ReplayFast.packedGroup 6 0x5340038019033a06540c8803502ae032482f400b833a001c0ab80251b71001e00381570022007c003c00d0056067400d800b000201a4003814d02ae019c1d3905e801700ac0ce814d050201a400d83a70002055c00b80ad1e6d00260018001033a14c4aa18756800b003c01180030002002405f87588007096c001801d000200b2001c01d002a002c1b9836f002600ac00d800709ea08fc9d292f725424f2c015800109ae133404283a71eb23ddc7a48f7b0332001430d8002802700ac00a836f06e6002c003801d00020bec11f92a12796135c266808504a6009a005c3730056000400e803101c20054014802100364e949508a53279600dc24580170016004a01bc0010dde00ac5c1800b22ba109c107850b063e4212009c0131539008601580150002007401880e100360e9c9e5874f04a64be40104029800200740148031802a4bda00ec373003a005600081450062005200ec02b06c21d0c000801b2a860074015800104c219f400d9543029a00dc1d3803904fa12da01cc001048a04140c480eb037500de0a6800104fa00fa01ac019094d00ce12f8001081d00c607581d4805f00040f840118022020a00fc0110eee090200cc00103ea00c41388033003e0b0400c8097006a00bc97b801103923f3c7ea839f1fa500d616080f48067097c00c40318032025c00884b6803f006404b8011053a071a00cc371003200bc00f4019806200641b8875303a24be40484019805e00ac2308011006600d41ee81c506b607440e78125030a1cec10881f7282e0b04a0481c908de006201ac033005e00ac23083710e7607dc0e881cf024a09e4160882102c207cc0cd403383ea00ac008862d06e21cec03782c101720a8c138848301ea055c06181c90ec23f6a018c655005e54842eb402f853e00ac00884b703e900b60d682c2804b00ac57f802501362fc2012c001028a00ac57f8499004a36cc0e585bd0b1205e462a81750b5e00b46a4817107a65354aa787d3025e1ed410594bd28861bfc68b8c9f097e0af41238ce106e20a22016c5af00562bfc9e683bb193e063405b4025802e36fc0128bf1005a35249e682d10776345c64f869306a500b60128bf10002005c6df802d18aa1a041388d170a32367a016c02517e200040a2802b15fe12646e694d51a2e1f4c1b483b9280e1ed41ef94c919c20a241234025800200ac282846103fe01e40ad940129da101499440238002001c0988022801f00040038011033a0314017803f0376003c0118025005a00a421493af0bee0f94137402d800e00448e792c126ca0b82011c001000e19f40604021aa864bdc9e592a1274a00ac0d1814f004d005e003800c802b03b4003c001028e005c0038011007e01ec1b5801500e1001e003814d004600840088147007e005c042807b03b600ac0e58139049a09ec23481af006200b43a480bf20920fcc81a4031863e19f480c402d8cfa41243a783a300fa40f200bc017004300040ff8006802f004401586ed05aa008412d8255058a0b343678001002200ac0a38523000e053401f86cd026e08140f281b102ea01ac235838d07ce187c04c830f0ffe02349d7846d0372005c1a680b4804300040a382d5004200b436682cd002d00b601082d517a20b54015849900ae2b82010c147000e076c376877b0056123c01680d7004100b616680a680470e2c01e40219df63be46e7839f07da3bd402e8ef2800f0b1416a8007004231543bd8c2e804312640088147007e00b40428007185e008c0158021106201fc1088c23069602a402d81be80430084617402382121ecc41980218756008c1088c22800f00b400380330a7e0b541808011028e00fc042849900c204246b685c501a61eb43d9917f1066008410c8d490062345a019c02b005a171c00382d5060200440a3803f010a12644df80610ef61b82016c02b157a00ac003802d15fd00c6000867d0dcd00b616a877b00562b82014c0e1046204ca013d1e100364e941d38f7b1e863d247bb8f211efa1874001c6d500050096301826b0465008e1e494fc8023000433e801080333bfc78283491e010046008801906e6007e3ab875927960a6c06e401986e600340a387590032011c9f1401980224bdc20740178056060457980490455004e23a842d29320a3428580fd1e3d00460ce81cb005e05f400880bf0195004604a817d03aa004c00881ce802705f433e809501ba061c00940158cfa1d5c03e80dd0c8e098c1628660802747a403e86030bee02341b6826e80230db40ce822702fa072c13f8277050e1cb401a400f893200360008144801712b45c140038c8219a490f805e8003000c000800b0e9a096c00c400380161d3412d80030102047c1ca831b21bd000e005874d0002096c3a2817b01ce000c123808100a61da4015801b0e36039c123817b094e000400580bd0a820dac1b080d9043a12aa001c0bd0016000412d817b01ce003402893e7083600ac00185f700221094000800b0e9a003c00b4011827a024a007c00100161d14002817b00361d2c286876122950036000800b0e9a03a4007800100161d143a6817b017a0034377802b0036004400a8023058a03c4347841a80230544009400d817a4f9c011800d0002002c3a2874d02f6004400f835923d6004a011c00b02f6039c154401f817a028c9f34013800a005c0cf80f88023) (q (ReplayFast.packedGroup 2 0xac00384b70019001e001800104f9000e015819d0036005c015800315fa1ddc0054003805600340c8819d000e00d400c814d074e021400180091e6e0a04019825f0352003c27b8758801f00ac003800d0136064424c8035003205342de81a900e205741dc82d1001e501c2a383c707be313406f94b2801f) (ReplayFast.packedGroup 0 0x6072c0038003000208940178004800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29816 : (runProg 6 (evenMask 217) (s29816,get4 s29816 0) p29816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h39 h62 h64 h80 h84 h88 h100 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R (R Z7173 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z768,Z4518,Z768,Z768⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5212 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6084,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z150,Z3765,Z7366,Z150⟩,⟨Z1114,Z4679,Z1114,Z1114⟩,⟨Z1961,(R (R Z5456 u39 39) u103 103),Z1961,Z1961⟩,⟨(R u49 Z2682 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z4078,(R (R Z7479 u16 16) u80 80),Z360⟩,⟨Z1323,Z4888,Z1323,Z1323⟩,⟨Z2187,Z5603,Z2187,Z2187⟩,⟨(R u62 Z2953 62),Z6739,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z544,(R (R Z4223 u39 39) u103 103),Z544,Z544⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5031 u39 39) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z5749,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6872,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7200 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z920 84),Z4538,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1788 u39 39),Z5249,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z6190,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R (R Z7408 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1161,Z4747,Z1161,Z1161⟩,⟨Z2044,Z5488,Z2044,Z2044⟩,⟨Z2770,Z6496,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),Z4106,Z7698,(R u1 Z408 1)⟩,⟨Z1368,(R Z4927 u100 100),Z1368,Z1368⟩,⟨Z2220,Z5643,Z2220,Z2220⟩,⟨(R u124 Z3026 124),Z6772,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z568,Z4336,Z568,Z568⟩,⟨(R u93 Z1499 93),Z5072,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5798,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3352,(R (R Z6943 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7265,(R u65 Z62 65)⟩,⟨Z988,(R Z4587 u100 100),Z988,Z988⟩,⟨Z1828,(R Z5271 u100 100),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6250,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z284,Z3978,(R (R Z7438 u16 16) u80 80),Z284⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4800,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u45 Z2095 45),Z5531,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2831,Z6556,Z2831,Z2831⟩⟩,⟨⟨Z489,Z4148,Z7749,Z489⟩,⟨Z1411,Z4975,Z1411,Z1411⟩,⟨Z2242,Z5676,Z2242,Z2242⟩,⟨(R u124 Z3086 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z600,Z4403,Z600,Z600⟩,⟨(R u93 Z1532 93),Z5118,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z5838,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3432,(R (R Z7053 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R (R Z7301 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u84 Z1035 84),(R (R Z4630 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1917 109),Z5302,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z4027,(R (R Z7456 u16 16) u80 80),Z314⟩,⟨(R u29 Z1261 29),(R (R Z4851 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2161,(R (R Z5565 u39 39) u103 103),Z2161,Z2161⟩,⟨Z2869,Z6660,Z2869,Z2869⟩⟩,⟨⟨Z510,Z4187,Z7806,Z510⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5006,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2275,(R Z5716 u100 100),Z2275,Z2275⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6848,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨(R u93 Z1582 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u128 128),Z5996,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3491,Z7102,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,Z7185,(R u1 Z11 1)⟩,⟨(R Z774 u80 80),(R (R Z4523 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5221,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6109 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z163,Z3797,Z7377,Z163⟩,⟨(R Z1119 u24 24),Z4706,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,Z5460,Z1968,Z1968⟩,⟨Z2731,Z6358,Z2731,Z2731⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4083 u100 100),(R (R Z7486 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨Z1345,Z4906,Z1345,Z1345⟩,⟨Z2198,(R Z5610 u100 100),Z2198,Z2198⟩,⟨(R u124 Z2975 124),(R (R Z6749 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z548,Z4231,Z548,Z548⟩,⟨(R u93 Z1487 93),Z5038,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5763 u39 39) u100 100) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,(R (R Z6902 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7240,(R u65 Z34 65)⟩,⟨Z926,(R Z4555 u100 100),Z926,Z926⟩,⟨(R (R Z1814 u100 100) u103 103),Z5257,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2549 113),Z6204,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3866,(R (R Z7414 u16 16) u80 80),Z244⟩,⟨(R Z1170 u24 24),Z4757,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2048,Z5499,Z2048,Z2048⟩,⟨(R Z2782 u126 126),Z6508,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4119,Z7709,(R u65 Z446 65)⟩,⟨Z1380,Z4936,Z1380,Z1380⟩,⟨Z2225,(R (R Z5655 u39 39) u103 103),Z2225,Z2225⟩,⟨(R u124 Z3031 124),Z6777,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z575,Z4350,Z575,Z575⟩,⟨(R u29 Z1503 29),Z5096,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z5810,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3384,Z6995,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,Z7272,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4594,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1832,Z5281,Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z6264,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3991,(R (R Z7442 u16 16) u80 80),Z290⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4813,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u109 Z2116 109),Z5538,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2838 u103 103),Z6580,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z497,(R (R Z4158 u39 39) u103 103),Z7771,Z497⟩,⟨Z1416,Z4985,Z1416,Z1416⟩,⟨Z2247,(R (R Z5686 u39 39) u103 103),Z2247,Z2247⟩,⟨(R u124 Z3093 124),Z6811,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4422,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1554 29),Z5127,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z5853,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,(R (R Z7069 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R (R Z7305 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u29 Z1056 29),(R (R Z4635 u39 39) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1936,(R (R Z5423 u39 39) u103 103),Z1936,Z1936⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6313 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z334,Z4046,(R (R Z7462 u16 16) u80 80),Z334⟩,⟨(R u93 Z1287 93),(R (R (R Z4860 u39 39) u100 100) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z5576,Z2171,Z2171⟩,⟨(R u88 Z2879 88),Z6680,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z515,Z4202,Z7834,Z515⟩,⟨(R u124 Z1452 124),(R (R (R Z5013 u39 39) u100 100) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2284 124),(R (R Z5727 u39 39) u103 103),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 Z3216 64),Z6854,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z696,(R Z4475 u100 100),Z696,Z696⟩,⟨(R u93 Z1592 93),Z5164,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6012,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3498,Z7131,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R Z7192 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4527,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5230,Z1736,Z1736⟩,⟨(R u113 Z2520 113),Z6148,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3818,Z7384,(R Z167 u20 20)⟩,⟨(R u88 Z1124 88),Z4733,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1973,Z5474,Z1973,Z1973⟩,⟨(R u62 Z2748 62),Z6416,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u88 Z385 88),Z4088,Z7613,(R u88 Z385 88)⟩,⟨Z1355,(R Z4911 u100 100),Z1355,Z1355⟩,⟨Z2211,(R (R Z5626 u39 39) u103 103),Z2211,Z2211⟩,⟨(R u124 Z2988 124),Z6758,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z559,Z4250,Z559,Z559⟩,⟨(R u93 Z1491 93),Z5050,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z5770 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R (R Z6935 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z7248,(R u1 Z38 1)⟩,⟨Z954,(R Z4562 u100 100),Z954,Z954⟩,⟨Z1820,Z5261,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6220,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z259,Z3875,(R (R Z7418 u16 16) u80 80),Z259⟩,⟨(R u88 Z1180 88),Z4767,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2071,Z5516,Z2071,Z2071⟩,⟨(R Z2786 u126 126),Z6522,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z465,Z4131,Z7735,Z465⟩,⟨Z1394,Z4957,Z1394,Z1394⟩,⟨Z2232,Z5659,Z2232,Z2232⟩,⟨(R u124 Z3035 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z585,Z4366,Z585,Z585⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5106,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2356 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3394,Z7010,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7290,(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z4603,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1836,(R (R Z5287 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6280,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z294,Z4007,(R (R Z7447 u16 16) u80 80),Z294⟩,⟨(R u88 Z1243 88),Z4825,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2136,(R Z5546 u100 100),Z2136,Z2136⟩,⟨(R u64 Z2842 64),Z6596,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z501,Z4163,Z7777,Z501⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4992 u100 100),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2255,Z5697,Z2255,Z2255⟩,⟨(R (R u124 Z3100 124) u128 128),Z6831,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4430 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z5960,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,(R (R Z7074 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7345,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R (R Z4648 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,Z5432,Z1945,Z1945⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6326 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4054,(R (R Z7468 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1304,(R Z4867 u100 100),Z1304,Z1304⟩,⟨Z2177,Z5587,Z2177,Z2177⟩,⟨(R u49 Z2895 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4210,Z531,Z531⟩,⟨(R u124 Z1458 124),(R Z5017 u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2298 45),Z5733,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3260 u128 128),Z6859,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4491,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,(R (R Z5171 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z6032,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R (R Z7196 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z883,Z4532,Z883,Z883⟩,⟨(R Z1761 u100 100),Z5242,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2524 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3841,(R (R Z7403 u16 16) u80 80),(R Z189 u100 100)⟩,⟨(R u88 Z1137 88),(R Z4741 u100 100),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2030,(R (R Z5482 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2753,Z6432,Z2753,Z2753⟩⟩,⟨⟨(R u88 Z395 88),Z4094,Z7690,(R u88 Z395 88)⟩,⟨Z1359,Z4917,Z1359,Z1359⟩,⟨Z2215,Z5632,Z2215,Z2215⟩,⟨Z3015,Z6768,Z3015,Z3015⟩⟩,⟨⟨Z563,Z4327,Z563,Z563⟩,⟨(R u93 Z1495 93),Z5062,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,(R (R Z6939 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7255,(R u1 Z42 1)⟩,⟨Z962,(R Z4568 u100 100),Z962,Z962⟩,⟨Z1824,Z5267,Z1824,Z1824⟩,⟨(R u113 Z2557 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3879,(R (R Z7434 u16 16) u80 80),Z267⟩,⟨Z1200,(R Z4774 u100 100),Z1200,Z1200⟩,⟨(R Z2080 u103 103),(R (R Z5524 u39 39) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2815,Z6536,Z2815,Z2815⟩⟩,⟨⟨Z478,Z4142,Z7742,Z478⟩,⟨Z1407,Z4967,Z1407,Z1407⟩,⟨Z2238,(R Z5668 u100 100),Z2238,Z2238⟩,⟨Z3051,(R (R Z6787 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4390 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),Z5111,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3410,Z7022,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R (R Z7297 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1031 84),(R (R Z4623 u39 39) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1842,Z5294,Z1842,Z1842⟩,⟨(R u113 Z2612 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,(R (R Z4020 u39 39) u103 103),(R (R Z7451 u16 16) u80 80),Z298⟩,⟨(R u88 Z1247 88),Z4831,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2156,(R (R Z5559 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u64 Z2848 64),Z6640,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z506,Z4172,Z7797,Z506⟩,⟨(R u84 Z1444 84),Z4998,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2269,(R (R (R Z5709 u39 39) u100 100) u103 103),Z2269,Z2269⟩,⟨(R (R u124 Z3104 124) u128 128),Z6841,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4439 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z5147,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2452 64),(R (R Z5972 u16 16) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3465,(R (R Z7078 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7357,(R u65 Z130 65)⟩,⟨Z1091,Z4660,Z1091,Z1091⟩,⟨Z1951,Z5438,Z1951,Z1951⟩,⟨(R u84 Z2667 84),(R (R Z6337 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z352 u103 103),Z4070,(R (R Z7474 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1316,(R (R Z4877 u39 39) u103 103),Z1316,Z1316⟩,⟨Z2183,Z5597,Z2183,Z2183⟩,⟨(R u113 Z2933 113),Z6724,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z537,(R Z4216 u100 100),Z537,Z537⟩,⟨(R u29 Z1473 29),Z5024,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),Z5739,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6864,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4511,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5179,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),Z6052,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7152,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,Z7177,(R u1 Z5 1)⟩,⟨(R Z771 u80 80),Z4519,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5213,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6092,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z156,Z3773,Z7370,Z156⟩,⟨(R Z1116 u24 24),Z4691,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1962,Z5457,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z4079,(R (R Z7480 u16 16) u80 80),Z366⟩,⟨Z1325,Z4894,Z1325,Z1325⟩,⟨Z2188,Z5604,Z2188,Z2188⟩,⟨Z2956,Z6740,Z2956,Z2956⟩⟩,⟨⟨Z545,Z4226,Z545,Z545⟩,⟨(R u93 Z1484 93),(R (R Z5032 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z5753 u39 39) u100 100) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6874,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7210,(R u65 Z30 65)⟩,⟨(R u84 Z922 84),Z4539,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,(R (R Z5250 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6192,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R (R Z7409 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1165,Z4751,Z1165,Z1165⟩,⟨Z2045,Z5489,Z2045,Z2045⟩,⟨Z2772,Z6500,Z2772,Z2772⟩⟩,⟨⟨Z429,Z4107,Z7699,Z429⟩,⟨Z1369,Z4928,Z1369,Z1369⟩,⟨Z2222,Z5646,Z2222,Z2222⟩,⟨(R u124 Z3028 124),Z6773,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z569,(R (R Z4338 u39 39) u103 103),Z569,Z569⟩,⟨Z1500,Z5091,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z5803,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3355,(R (R Z6944 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7266,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4588 u100 100),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1829,(R Z5273 u100 100),Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6252,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z286,Z3982,(R (R Z7439 u16 16) u80 80),Z286⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4802,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R u45 Z2096 45),(R (R Z5534 u39 39) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2834 u103 103),Z6564,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z491,(R Z4151 u100 100),Z7757,Z491⟩,⟨Z1412,Z4979,Z1412,Z1412⟩,⟨Z2243,(R (R Z5681 u39 39) u103 103),Z2243,Z2243⟩,⟨(R u124 Z3087 124),Z6799,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z606,Z4404,Z606,Z606⟩,⟨(R u93 Z1534 93),Z5121,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z5842,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3434,Z7057,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R (R Z7302 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z1039 84),(R (R Z4631 u39 39) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1920 u103 103),Z5303,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z321,Z4030,(R (R Z7457 u16 16) u80 80),Z321⟩,⟨(R u29 Z1266 29),Z4854,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2164,Z5571,Z2164,Z2164⟩,⟨(R u88 Z2870 88),Z6664,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z511,Z4194,Z7818,Z511⟩,⟨(R u124 Z1449 124),Z5007,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2278 124),(R (R Z5717 u39 39) u103 103),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u64 (R u62 Z3170 62) 64),Z6849,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4455,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1583 93),Z5158,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2483 u80 80),Z6000,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3493,Z7123,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R (R Z7188 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z776,(R (R Z4524 u39 39) u103 103),Z776,Z776⟩,⟨Z1712,(R Z5225 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6120,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3799,Z7378,(R Z164 u20 20)⟩,⟨Z1120,Z4707,Z1120,Z1120⟩,⟨Z1969,(R Z5466 u100 100),Z1969,Z1969⟩,⟨Z2734,Z6406,Z2734,Z2734⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4084 u100 100),Z7499,(R (R Z379 u16 16) u24 24)⟩,⟨Z1352,Z4907,Z1352,Z1352⟩,⟨Z2199,(R Z5616 u100 100),Z2199,Z2199⟩,⟨(R u124 Z2976 124),Z6754,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z550,Z4235,Z550,Z550⟩,⟨(R u93 Z1488 93),Z5043,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z5764 u39 39) u100 100) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R (R Z6917 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7243,Z35⟩,⟨Z934,(R (R (R Z4558 u39 39) u100 100) u103 103),Z934,Z934⟩,⟨(R Z1815 u100 100),(R Z5258 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2550 113),Z6208,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3868,(R (R Z7415 u16 16) u80 80),Z247⟩,⟨(R Z1172 u24 24),(R (R Z4760 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2049,Z5502,Z2049,Z2049⟩,⟨Z2783,Z6512,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z4122,Z7712,(R u65 Z447 65)⟩,⟨Z1381,Z4952,Z1381,Z1381⟩,⟨Z2229,Z5656,Z2229,Z2229⟩,⟨(R u124 Z3032 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z579,Z4351,Z579,Z579⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5098,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5813,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3385,Z7002,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,Z7273,(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4595,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1833,Z5284,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6268,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z3998,(R (R Z7444 u16 16) u80 80),Z291⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4815,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u109 Z2121 109),Z5541,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2839 u103 103),Z6584,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z498,(R (R Z4159 u39 39) u103 103),Z7773,Z498⟩,⟨Z1419,Z4986,Z1419,Z1419⟩,⟨Z2249,Z5688,Z2249,Z2249⟩,⟨(R u124 Z3094 124),Z6813,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4423,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1555 29),Z5133,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z5859,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,(R (R Z7071 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,Z7307,(R u65 Z116 65)⟩,⟨(R u29 Z1057 29),(R (R Z4636 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1937,Z5425,Z1937,Z1937⟩,⟨(R Z2651 u20 20),(R (R Z6314 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z340,Z4047,(R (R Z7463 u16 16) u80 80),Z340⟩,⟨(R u93 Z1292 93),(R Z4861 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2173,Z5577,Z2173,Z2173⟩,⟨(R u88 Z2882 88),Z6692,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z518,Z4203,Z518,Z518⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5014 u100 100),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2287 124),(R (R Z5728 u39 39) u103 103),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3237 u61 61),Z6856,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z714,(R (R Z4483 u39 39) u103 103),Z714,Z714⟩,⟨(R u93 Z1593 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6016,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3500,Z7137,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7193 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4528,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5231,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6164,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3823,(R (R Z7398 u16 16) u80 80),(R u84 Z175 84)⟩,⟨(R u88 Z1133 88),Z4736,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1974,Z5475,Z1974,Z1974⟩,⟨(R u62 Z2749 62),Z6420,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4090 u39 39) u103 103),Z7618,(R u88 Z389 88)⟩,⟨Z1356,Z4912,Z1356,Z1356⟩,⟨Z2212,(R (R Z5627 u39 39) u103 103),Z2212,Z2212⟩,⟨(R Z2997 u126 126),Z6759,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z560,Z4251,Z560,Z560⟩,⟨(R u93 Z1492 93),Z5053,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z5775 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z6936 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7249,(R u1 Z39 1)⟩,⟨(R Z957 u20 20),(R Z4563 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,Z5262,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6224,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z3876,(R (R Z7419 u16 16) u80 80),Z261⟩,⟨(R u88 Z1181 88),Z4769,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2076,Z5520,Z2076,Z2076⟩,⟨Z2787,Z6524,Z2787,Z2787⟩⟩,⟨⟨Z471,Z4134,Z7736,Z471⟩,⟨Z1396,(R (R Z4958 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2235,Z5662,Z2235,Z2235⟩,⟨Z3038,(R (R Z6784 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R Z587 u16 16),Z4370,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5107 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,Z7014,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R (R Z7293 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4608,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1837,(R (R Z5288 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6284,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z295,(R Z4010 u100 100),(R (R Z7448 u16 16) u80 80),Z295⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z4828 u100 100),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2150,(R Z5550 u100 100),Z2150,Z2150⟩,⟨Z2843,Z6612,Z2843,Z2843⟩⟩,⟨⟨Z502,Z4166,Z7782,Z502⟩,⟨(R (R Z1439 u20 20) u60 60),Z4993,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2257,Z5698,Z2257,Z2257⟩,⟨(R (R u124 Z3101 124) u128 128),Z6833,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4431 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5141,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z5964,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3462,(R (R Z7075 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,Z7353,(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z4651,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,(R Z5433 u100 100),Z1946,Z1946⟩,⟨(R u124 Z2659 124),(R (R Z6328 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4055,(R (R Z7469 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1307,(R (R Z4868 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2179,Z5592,Z2179,Z2179⟩,⟨(R Z2916 u61 61),Z6721,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z533,Z4211,Z533,Z533⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5020 u100 100),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2301 45),Z5734,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3261 u128 128),Z6860,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4495,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u64 Z1619 64),Z5172,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2497 49),Z6036,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3506,Z7147,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R (R Z7197 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),Z4533,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1762 u100 100),Z5243,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2525 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3847,(R (R Z7404 u16 16) u80 80),Z194⟩,⟨Z1146,Z4742,Z1146,Z1146⟩,⟨Z2041,(R (R Z5483 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u62 Z2754 62),Z6436,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u88 Z398 88),Z4095,Z7691,(R u88 Z398 88)⟩,⟨Z1360,Z4923,Z1360,Z1360⟩,⟨Z2217,Z5633,Z2217,Z2217⟩,⟨Z3018,Z6769,Z3018,Z3018⟩⟩,⟨⟨Z564,Z4328,Z564,Z564⟩,⟨(R u93 Z1496 93),Z5064,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R (R Z5791 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3337,(R (R Z6940 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7257,(R u1 Z43 1)⟩,⟨(R u84 Z967 84),(R Z4574 u100 100),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,(R Z5268 u100 100),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6238,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z275,Z3881,(R (R Z7435 u16 16) u80 80),Z275⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4775,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5526,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2818,Z6544,Z2818,Z2818⟩⟩,⟨⟨Z483,Z4143,Z7743,Z483⟩,⟨Z1408,(R (R Z4971 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2239,(R Z5671 u100 100),Z2239,Z2239⟩,⟨(R u124 Z3080 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z593,Z4398,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5114,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3417,Z7027,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R (R Z7298 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4624 u39 39) u103 103),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1871,Z5297,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z299,Z4022,(R (R Z7453 u16 16) u80 80),Z299⟩,⟨(R u88 Z1251 88),Z4834,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2157,(R (R Z5560 u39 39) u103 103),Z2157,Z2157⟩,⟨(R u64 Z2851 64),Z6644,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z507,Z4174,Z7798,Z507⟩,⟨Z1445,Z5001,Z1445,Z1445⟩,⟨(R u124 Z2271 124),(R Z5710 u100 100),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6842,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4442,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R (R (R Z5149 u39 39) u100 100) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2457 u16 16),Z5980,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,(R (R Z7079 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z7362,Z141⟩,⟨Z1095,Z4670,Z1095,Z1095⟩,⟨Z1953,Z5439,Z1953,Z1953⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6338 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z353,Z4071,(R (R Z7475 u16 16) u80 80),Z353⟩,⟨Z1318,(R (R Z4878 u39 39) u103 103),Z1318,Z1318⟩,⟨Z2184,(R (R Z5600 u39 39) u103 103),Z2184,Z2184⟩,⟨(R u113 Z2934 113),Z6725,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,Z4218,Z539,Z539⟩,⟨(R u29 Z1474 29),Z5025,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2310 45),Z5742,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6865,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4514 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5183,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6060,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3533,Z7153,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7179,(R u1 Z9 1)⟩,⟨(R Z772 u80 80),Z4520,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5217,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6096,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z159,Z3793,Z7371,Z159⟩,⟨(R Z1117 u24 24),Z4694,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1963,Z5458,Z1963,Z1963⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4080,(R (R Z7481 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨Z1327,Z4897,Z1327,Z1327⟩,⟨Z2189,Z5607,Z2189,Z2189⟩,⟨(R u62 Z2965 62),Z6741,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z546,Z4227,Z546,Z546⟩,⟨(R u93 Z1485 93),(R (R Z5035 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z5754 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6875,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7216,(R u65 Z31 65)⟩,⟨(R u84 Z923 84),Z4550,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5253,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),Z6196,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R (R Z7412 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1167,Z4754,Z1167,Z1167⟩,⟨Z2046,Z5490,Z2046,Z2046⟩,⟨Z2776,Z6504,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4108,Z7706,(R u65 Z434 65)⟩,⟨Z1370,(R (R Z4929 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2223,(R Z5653 u100 100),Z2223,Z2223⟩,⟨(R u124 Z3029 124),Z6774,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z573,Z4342,Z573,Z573⟩,⟨(R u29 Z1501 29),Z5093,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5806,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,Z7267,(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),(R (R Z4591 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1830,(R Z5276 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6256,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z287,Z3983,(R (R Z7440 u16 16) u80 80),Z287⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z4805 u39 39) u103 103),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u109 Z2110 109),Z5536,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2836 u103 103),Z6572,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z492,(R Z4152 u100 100),Z7769,Z492⟩,⟨Z1413,Z4980,Z1413,Z1413⟩,⟨Z2244,(R (R Z5682 u39 39) u103 103),Z2244,Z2244⟩,⟨(R u124 Z3088 124),Z6801,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z607,Z4406,Z607,Z607⟩,⟨(R Z1552 u126 126),Z5122,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2395 45),Z5843,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,Z7064,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R (R Z7303 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z4632 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1924,Z5306,Z1924,Z1924⟩,⟨Z2626,(R (R Z6310 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z328,Z4031,(R (R Z7459 u16 16) u80 80),Z328⟩,⟨(R u93 Z1281 93),Z4855,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z5572,Z2166,Z2166⟩,⟨(R u88 Z2873 88),Z6668,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z512,Z4195,Z7823,Z512⟩,⟨(R u84 Z1450 84),Z5008,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 Z2280 124),(R (R Z5725 u39 39) u103 103),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6850,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z694 u16 16),Z4466,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),Z5159,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6004,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3495,Z7128,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R (R Z7189 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4525,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R (R Z5227 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6136,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3800,Z7379,(R Z165 u20 20)⟩,⟨(R Z1121 u24 24),Z4718,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1971,(R Z5468 u100 100),Z1971,Z1971⟩,⟨Z2744,Z6408,Z2744,Z2744⟩⟩,⟨⟨Z380,Z4086,Z7552,Z380⟩,⟨Z1353,Z4909,Z1353,Z1353⟩,⟨Z2209,Z5618,Z2209,Z2209⟩,⟨(R u124 Z2986 124),Z6755,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z555,Z4238,Z555,Z555⟩,⟨(R u93 Z1489 93),Z5046,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z5767 u39 39) u100 100) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,(R (R Z6932 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z7245,(R u1 Z36 1)⟩,⟨Z936,(R (R (R Z4559 u39 39) u100 100) u103 103),Z936,Z936⟩,⟨(R Z1817 u103 103),Z5259,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z250,Z3873,(R (R Z7416 u16 16) u80 80),Z250⟩,⟨(R u88 Z1175 88),Z4761,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2050,Z5505,Z2050,Z2050⟩,⟨(R Z2784 u126 126),Z6516,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z455,Z4123,Z7733,Z455⟩,⟨Z1383,Z4955,Z1383,Z1383⟩,⟨Z2230,Z5657,Z2230,Z2230⟩,⟨(R u124 Z3033 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z580,Z4352,Z580,Z580⟩,⟨(R u29 Z1505 29),Z5101,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),(R (R Z5817 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3392,Z7003,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,Z7278,(R u65 Z68 65)⟩,⟨(R u84 Z1023 84),Z4596,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1834,(R (R Z5285 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6272,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z4002,(R (R Z7445 u16 16) u80 80),Z292⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z4818 u39 39) u103 103),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u109 Z2128 109),(R (R (R Z5543 u39 39) u100 100) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z6588,Z2840,Z2840⟩⟩,⟨⟨Z499,(R (R Z4160 u39 39) u103 103),Z7774,Z499⟩,⟨Z1425,Z4987,Z1425,Z1425⟩,⟨Z2251,Z5689,Z2251,Z2251⟩,⟨(R u124 Z3098 124),Z6829,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z615,Z4426,Z615,Z615⟩,⟨(R u29 Z1556 29),Z5137,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z5865,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,(R (R Z7072 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7323,(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R (R Z4646 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z5426,Z1940,Z1940⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6316 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z343,Z4050,(R (R Z7465 u16 16) u80 80),Z343⟩,⟨(R u93 Z1293 93),(R Z4863 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,Z5580,Z2175,Z2175⟩,⟨(R u88 Z2885 88),Z6696,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z519,Z4206,Z519,Z519⟩,⟨(R u124 Z1455 124),(R Z5015 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2290 u100 100),(R (R Z5731 u39 39) u103 103),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R Z3258 u128 128),Z6857,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z718 u80 80),Z4486,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6020,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,Z7138,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R (R Z7194 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4530,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),Z5236,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2522,Z6170,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z181 84),Z3830,(R (R Z7400 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u88 Z1134 88),Z4738,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1975,Z5476,Z1975,Z1975⟩,⟨Z2750,Z6424,Z2750,Z2750⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4091 u39 39) u103 103),Z7688,(R u88 Z391 88)⟩,⟨Z1357,(R (R Z4913 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2213,(R (R Z5628 u39 39) u103 103),Z2213,Z2213⟩,⟨Z2999,(R (R Z6764 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z561,Z4314,Z561,Z561⟩,⟨(R u93 Z1493 93),Z5058,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z5778 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R (R Z6937 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7250,(R u1 Z40 1)⟩,⟨(R Z959 u20 20),(R Z4564 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1822,Z5263,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6228,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z3877,(R (R Z7420 u16 16) u80 80),Z262⟩,⟨(R u88 Z1184 88),Z4772,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5521,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2796,Z6526,Z2796,Z2796⟩⟩,⟨⟨Z472,Z4138,Z7739,Z472⟩,⟨Z1402,Z4961,Z1402,Z1402⟩,⟨Z2236,(R (R (R Z5664 u39 39) u100 100) u103 103),Z2236,Z2236⟩,⟨Z3043,(R (R Z6785 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R Z588 u16 16),Z4374,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5108,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2359 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3397,Z7016,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R (R Z7294 u16 16) u80 80),Z88⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4619,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1838,(R (R Z5291 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6288,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,(R (R Z4018 u39 39) u103 103),(R (R Z7449 u16 16) u80 80),Z296⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4829,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2151,(R (R Z5551 u39 39) u103 103),Z2151,Z2151⟩,⟨(R u64 Z2845 64),Z6632,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z503,Z4167,Z7785,Z503⟩,⟨Z1440,(R (R Z4994 u39 39) u103 103),Z1440,Z1440⟩,⟨Z2260,Z5701,Z2260,Z2260⟩,⟨(R u124 Z3102 124),Z6839,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4434,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),Z5143,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z5968,Z2435,Z2435⟩,⟨Z3463,(R (R Z7076 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7354,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4655,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,Z5434,Z1948,Z1948⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6330 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z350 u103 103),Z4062,(R (R Z7470 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1309,Z4875,Z1309,Z1309⟩,⟨Z2180,Z5593,Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z6722,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z535,Z4212,Z535,Z535⟩,⟨(R u29 Z1469 29),(R (R Z5021 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z5737,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,Z6861,Z3263,Z3263⟩⟩,⟨⟨Z722,Z4498,Z722,Z722⟩,⟨(R (R Z1627 u16 16) u24 24),Z5173,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2505 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,Z7149,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R (R Z7198 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z906 u20 20),Z4534,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,Z5247,Z1763,Z1763⟩,⟨(R u49 Z2526 49),Z6182,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3849,(R (R Z7406 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z4743 u39 39) u103 103),Z1148,Z1148⟩,⟨Z2042,(R (R Z5484 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2757,Z6440,Z2757,Z2757⟩⟩,⟨⟨(R Z401 u80 80),Z4098,Z7695,(R Z401 u80 80)⟩,⟨Z1362,Z4924,Z1362,Z1362⟩,⟨Z2218,Z5634,Z2218,Z2218⟩,⟨(R Z3021 u60 60),Z6770,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z565,(R Z4331 u100 100),Z565,Z565⟩,⟨(R u93 Z1497 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),(R (R Z5792 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R Z6941 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7258,(R u1 Z44 1)⟩,⟨(R u84 Z970 84),(R Z4576 u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1826,(R (R (R Z5269 u39 39) u100 100) u103 103),Z1826,Z1826⟩,⟨Z2575,Z6240,Z2575,Z2575⟩⟩,⟨⟨Z281,Z3885,(R (R Z7436 u16 16) u80 80),Z281⟩,⟨(R u88 Z1229 88),(R (R Z4776 u39 39) u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z2084 45),Z5527,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z6548,Z2822,Z2822⟩⟩,⟨⟨Z486,Z4146,Z7746,Z486⟩,⟨Z1409,Z4973,Z1409,Z1409⟩,⟨Z2240,Z5674,Z2240,Z2240⟩,⟨(R u124 Z3081 124),(R (R Z6789 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z594,Z4399,Z594,Z594⟩,⟨(R u93 Z1529 93),Z5116,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R (R Z5831 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3422,(R (R Z7038 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R (R Z7299 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4626 u39 39) u103 103),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u109 Z1905 109),Z5298,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R (R Z6305 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4023,(R (R Z7454 u16 16) u80 80),Z300⟩,⟨Z1254,(R (R Z4841 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2158,(R (R Z5561 u39 39) u103 103),Z2158,Z2158⟩,⟨Z2852,Z6648,Z2852,Z2852⟩⟩,⟨⟨Z508,Z4175,Z7799,Z508⟩,⟨(R u124 Z1446 124),(R (R Z5004 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2272,(R Z5712 u100 100),Z2272,Z2272⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6843,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4447,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5150 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2466,Z5988,Z2466,Z2466⟩,⟨Z3488,(R (R Z7080 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z146,Z3761,Z7364,Z146⟩,⟨Z1102,Z4671,Z1102,Z1102⟩,⟨Z1954,Z5449,Z1954,Z1954⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z6340 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z354,Z4074,(R (R Z7476 u16 16) u80 80),Z354⟩,⟨Z1321,(R (R Z4879 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2185,Z5601,Z2185,Z2185⟩,⟨Z2942,(R (R Z6733 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z541,Z4219,Z541,Z541⟩,⟨(R u29 Z1475 29),Z5028,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5743,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u64 Z3272 64),Z6867,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4515 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6068,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,Z7154,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,Z7180,(R u1 Z10 1)⟩,⟨(R Z773 u80 80),(R (R Z4522 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5218,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6104,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3794,Z7372,(R Z162 u20 20)⟩,⟨(R Z1118 u24 24),Z4696,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1967,Z5459,Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z6352,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4082 u100 100),(R (R Z7484 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨Z1330,Z4900,Z1330,Z1330⟩,⟨Z2197,(R (R (R Z5609 u39 39) u100 100) u103 103),Z2197,Z2197⟩,⟨(R Z2970 u60 60),Z6748,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z547,Z4230,Z547,Z547⟩,⟨(R u93 Z1486 93),Z5037,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z5762 u39 39) u100 100) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3284 64),(R (R Z6886 u16 16) u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7224,(R u65 Z32 65)⟩,⟨(R u84 Z924 84),Z4551,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5254,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),Z6200,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R (R Z7413 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1169 u24 24),Z4755,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2047,Z5498,Z2047,Z2047⟩,⟨Z2779,Z6506,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z4118,Z7707,(R u65 Z441 65)⟩,⟨Z1374,Z4933,Z1374,Z1374⟩,⟨Z2224,Z5654,Z2224,Z2224⟩,⟨(R u124 Z3030 124),Z6776,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z574,Z4346,Z574,Z574⟩,⟨(R u29 Z1502 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5807,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3359,Z6994,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,Z7269,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4592 u39 39) u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1831,Z5279,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6260,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z288,Z3990,(R (R Z7441 u16 16) u80 80),Z288⟩,⟨(R u88 Z1236 88),Z4812,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2115 109),Z5537,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2837 u103 103),Z6576,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z496,Z4155,Z7770,Z496⟩,⟨Z1414,(R Z4981 u100 100),Z1414,Z1414⟩,⟨Z2246,(R (R Z5683 u39 39) u103 103),Z2246,Z2246⟩,⟨(R u124 Z3092 124),Z6809,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4418,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,Z5123,Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z5846,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,(R (R Z7068 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R (R Z7304 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R (R Z4634 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,Z5309,Z1930,Z1930⟩,⟨Z2628,(R (R Z6312 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z331,Z4034,(R (R Z7461 u16 16) u80 80),Z331⟩,⟨(R u93 Z1286 93),Z4858,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z5573,Z2170,Z2170⟩,⟨(R u88 Z2876 88),Z6676,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z513,Z4199,Z7824,Z513⟩,⟨Z1451,Z5011,Z1451,Z1451⟩,⟨Z2281,(R (R Z5726 u39 39) u103 103),Z2281,Z2281⟩,⟨Z3211,Z6851,Z3211,Z3211⟩⟩,⟨⟨(R Z695 u16 16),Z4470,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z5161,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6008,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3496,Z7130,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R (R Z7191 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4526,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z5229,Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z6144,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3813,Z7383,(R Z166 u20 20)⟩,⟨(R u88 Z1122 88),Z4719,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1972,(R (R Z5473 u39 39) u103 103),Z1972,Z1972⟩,⟨(R u62 Z2745 62),Z6412,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u88 Z382 88),Z4087,Z7607,(R u88 Z382 88)⟩,⟨Z1354,Z4910,Z1354,Z1354⟩,⟨Z2210,Z5621,Z2210,Z2210⟩,⟨(R u124 Z2987 124),Z6756,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z557,Z4239,Z557,Z557⟩,⟨(R u93 Z1490 93),Z5047,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R Z5768 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R (R Z6933 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7246,(R u1 Z37 1)⟩,⟨Z953,(R (R (R Z4560 u39 39) u100 100) u103 103),Z953,Z953⟩,⟨Z1819,(R (R Z5260 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6216,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z258,Z3874,(R (R Z7417 u16 16) u80 80),Z258⟩,⟨(R u88 Z1178 88),Z4764,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2070,(R (R Z5513 u39 39) u103 103),Z2070,Z2070⟩,⟨(R Z2785 u126 126),Z6520,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,Z4130,Z7734,Z459⟩,⟨Z1386,(R Z4956 u100 100),Z1386,Z1386⟩,⟨Z2231,Z5658,Z2231,Z2231⟩,⟨(R u124 Z3034 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z581,Z4356,Z581,Z581⟩,⟨(R u29 Z1506 29),Z5102,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5818 u39 39) u103 103),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3393,Z7009,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,Z7284,(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),Z4598,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1835,(R (R Z5286 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z6276,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,Z4006,(R (R Z7446 u16 16) u80 80),Z293⟩,⟨(R u88 Z1242 88),Z4819,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2133,(R Z5544 u100 100),Z2133,Z2133⟩,⟨Z2841,Z6592,Z2841,Z2841⟩⟩,⟨⟨Z500,Z4162,Z7776,Z500⟩,⟨(R (R Z1437 u20 20) u60 60),Z4991,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2253,Z5694,Z2253,Z2253⟩,⟨(R (R u124 Z3099 124) u128 128),Z6830,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z616 u80 80),Z4427,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1557 29),Z5139,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z5956,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3458,(R (R Z7073 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7344,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z4647 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5427,Z1943,Z1943⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6324 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z347,Z4051,(R (R Z7466 u16 16) u80 80),Z347⟩,⟨(R u93 Z1299 93),(R Z4864 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,Z5583,Z2176,Z2176⟩,⟨(R Z2887 u128 128),Z6704,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z522,Z4207,Z522,Z522⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5016 u100 100),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2297 45),Z5732,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3259 u128 128),Z6858,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4487,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1595 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z6024,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3503,Z7145,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R (R Z7195 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4531,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),(R Z5237 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2523 49),Z6172,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3840,(R (R Z7402 u16 16) u80 80),(R u84 Z184 84)⟩,⟨(R u88 Z1135 88),Z4740,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1976,Z5480,Z1976,Z1976⟩,⟨(R u62 Z2752 62),Z6428,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z392,(R (R Z4092 u39 39) u103 103),Z7689,Z392⟩,⟨Z1358,Z4916,Z1358,Z1358⟩,⟨Z2214,(R (R Z5631 u39 39) u103 103),Z2214,Z2214⟩,⟨Z3012,Z6766,Z3012,Z3012⟩⟩,⟨⟨Z562,Z4318,Z562,Z562⟩,⟨(R u93 Z1494 93),Z5061,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R Z5785 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R (R Z6938 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7251,(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R Z4567 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1823,Z5264,Z1823,Z1823⟩,⟨(R u113 Z2556 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3878,(R (R Z7421 u16 16) u80 80),Z263⟩,⟨Z1190,Z4773,Z1190,Z1190⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5522 u100 100),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z2809,Z6528,Z2809,Z2809⟩⟩,⟨⟨Z475,Z4139,Z7741,Z475⟩,⟨Z1406,Z4962,Z1406,Z1406⟩,⟨Z2237,(R Z5666 u100 100),Z2237,Z2237⟩,⟨Z3044,(R (R Z6786 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z590 u16 16),Z4386,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5110,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2360 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,Z7017,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R (R Z7296 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4620,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1840,Z5293,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z297,(R (R Z4019 u39 39) u103 103),(R (R Z7450 u16 16) u80 80),Z297⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z4830 u39 39) u103 103),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2152,Z5553,Z2152,Z2152⟩,⟨Z2846,Z6636,Z2846,Z2846⟩⟩,⟨⟨Z504,Z4170,Z7787,Z504⟩,⟨(R u124 Z1443 124),Z4995,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2267 u60 60),Z5704,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6840,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4438 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1567 29),Z5144,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2441 64),(R (R Z5970 u16 16) u80 80),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3464,(R (R Z7077 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7356,(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),Z4658,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1949,Z5437,Z1949,Z1949⟩,⟨(R u124 Z2665 124),(R (R Z6332 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4066,(R (R Z7472 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1310,(R (R Z4876 u39 39) u103 103),Z1310,Z1310⟩,⟨Z2182,Z5594,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z6723,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,(R Z4215 u100 100),Z536,Z536⟩,⟨(R u29 Z1470 29),Z5023,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2305 45),Z5738,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6863,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z724,Z4510,Z724,Z724⟩,⟨(R u88 Z1643 88),Z5174,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2506 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,Z7150,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R (R Z7199 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z907 u20 20),Z4535,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,(R Z5248 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6184,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3850,(R (R Z7407 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1160,Z4744,Z1160,Z1160⟩,⟨Z2043,(R (R Z5487 u39 39) u103 103),Z2043,Z2043⟩,⟨Z2763,Z6444,Z2763,Z2763⟩⟩,⟨⟨Z406,Z4099,Z7697,Z406⟩,⟨Z1364,Z4926,Z1364,Z1364⟩,⟨Z2219,Z5638,Z2219,Z2219⟩,⟨(R Z3023 u60 60),Z6771,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z567,Z4334,Z567,Z567⟩,⟨(R u93 Z1498 93),Z5069,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),(R (R Z5795 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R (R Z6942 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7259,(R u1 Z45 1)⟩,⟨Z980,(R Z4586 u100 100),Z980,Z980⟩,⟨Z1827,(R Z5270 u100 100),Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z6244,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z3974,(R (R Z7437 u16 16) u80 80),Z282⟩,⟨(R u88 Z1231 88),Z4779,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u45 Z2089 45),Z5528,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2828,Z6552,Z2828,Z2828⟩⟩,⟨⟨Z488,Z4147,Z7748,Z488⟩,⟨Z1410,Z4974,Z1410,Z1410⟩,⟨Z2241,Z5675,Z2241,Z2241⟩,⟨(R u124 Z3082 124),(R (R Z6790 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z595,Z4402,Z595,Z595⟩,⟨(R u93 Z1531 93),(R Z5117 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R (R Z5834 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,Z7050,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R (R Z7300 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4627 u39 39) u103 103),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z1906 109),Z5299,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z4026,(R (R Z7455 u16 16) u80 80),Z308⟩,⟨(R u29 Z1255 29),Z4845,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,(R (R Z5562 u39 39) u103 103),Z2159,Z2159⟩,⟨Z2867,Z6656,Z2867,Z2867⟩⟩,⟨⟨Z509,Z4186,Z7803,Z509⟩,⟨(R u84 Z1447 84),Z5005,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 Z2274 124),(R Z5713 u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6846,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4451,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5152 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,Z5992,Z2472,Z2472⟩,⟨Z3489,Z7096,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z148,Z3763,Z7365,Z148⟩,⟨Z1113,Z4678,Z1113,Z1113⟩,⟨Z1957,Z5455,Z1957,Z1957⟩,⟨Z2681,(R (R Z6341 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z357,Z4075,(R (R Z7477 u16 16) u80 80),Z357⟩,⟨Z1322,(R (R Z4882 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2186,Z5602,Z2186,Z2186⟩,⟨Z2946,Z6738,Z2946,Z2946⟩⟩,⟨⟨Z543,(R (R Z4222 u39 39) u103 103),Z543,Z543⟩,⟨(R u29 Z1477 29),(R (R Z5030 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z5746,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3273 64),Z6869,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4516 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5211,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6080,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3538,Z7158,Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29816 ok29816)
