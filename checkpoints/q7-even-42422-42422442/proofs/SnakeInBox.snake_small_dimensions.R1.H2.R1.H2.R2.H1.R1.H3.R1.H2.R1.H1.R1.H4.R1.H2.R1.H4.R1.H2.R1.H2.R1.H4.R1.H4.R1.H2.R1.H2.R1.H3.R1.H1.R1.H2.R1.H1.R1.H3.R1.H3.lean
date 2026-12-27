import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1024123) (lf 8559928836122088685576) (lf 57349)) (node (lf 1035927981061849222) (lf 11543273516) (lf 1044925280483475492) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 98966515908636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 8855392028460266979400) (lf 1990891) (lf 1990891))) (node (node (lf 1122313) (lf 3440925) (lf 1107960283043397640) (lf 1122313)) (node (lf 12953444525) (lf 900806791725080606) (lf 8560226106682844512324) (lf 12953444525)) (node (lf 1044949476249747592) (lf 112162266251316) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789404873) (lf 1130512367516958732) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 3391821) (lf 8559964868217642598414) (lf 9346855575561)) (node (lf 101717107859607) (lf 1144013272338382900) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 7896017197248293535772) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 10403102742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 3187075) (lf 8781388850795878055956) (lf 1269899)) (node (lf 4362575925) (lf 1144031961552699459) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1117002666804314152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134705544077493) (lf 138001997561926) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335435) (lf 1139548160517701820) (lf 6125057697579801018376) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 14228414548) (lf 828753596807315494) (lf 90068884478223274941366282)) (node (lf 5839052807) (lf 105563719991326) (lf 5839052807) (lf 5839052807)) (node (lf 6778560549) (lf 9150548947436481200212) (lf 6778560549) (lf 6778560549))) (node (node (lf 13422895236) (lf 3211559) (lf 78074720927756) (lf 13422895236)) (node (lf 12282388627) (lf 1144001175226966046) (lf 1044943972181147718) (lf 12282388627)) (node (lf 100344237589254090412032012) (lf 112163071557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 828747553117241358) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7305658328797149446158) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 918839882200670272) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726246480931749908) (lf 1116979577059868702) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792662138960) (lf 1130504672680280102) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86441664369572064459407374) (lf 1335363) (lf 90170020102166) (lf 86441664369572064459407374)) (node (lf 12684992669) (lf 327696) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 9297969755648862617644) (lf 6241820749) (lf 6241820749)) (node (lf 65427854778423) (lf 1130534362313244752) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 8781397851398063046664) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 17046683715) (lf 11140792358) (lf 11068532865973856010252)) (node (lf 48933703852103) (lf 14227767336) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 747682759421771784) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957921293) (lf 3424567) (lf 6789149493632830849036) (lf 24740957921293)) (node (lf 134702591025331) (lf 810742501865848876) (lf 127557308317776) (lf 134702591025331)) (node (lf 8117504253868195217548) (lf 131955086458956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 698140415546802196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087519248530) (lf 3195235) (lf 101164599672846) (lf 954862087519248530)) (node (lf 105565532897460) (lf 1144024264971190307) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426915254295) (lf 7896026205547059920926) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 16845684774) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 100066497314832) (lf 101165136543766) (lf 1351843)) (node (lf 12953575583) (lf 900806791724777488) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 9371909855430677545006) (lf 1826911) (lf 1826911)) (node (lf 140204310323383) (lf 1130537662458789992) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1543626759) (lf 3260681) (lf 8781532959386884407304) (lf 1543626759)) (node (lf 11142112669538808283150) (lf 1080949679992627228) (lf 8781587028970692018232) (lf 11142112669538808283150)) (node (lf 99135754527527676485877828) (lf 138550008840236) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1130534357481406472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 3547567) (lf 8707908114877520871436) (lf 7527046286980775231620)) (node (lf 9002839869819446395028) (lf 918829992434565166) (lf 135255500439656) (lf 9002839869819446395028)) (node (lf 5436448785) (lf 138555109113976) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007368016167084) (lf 1130537656821645332) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145171) (lf 3408241) (lf 114358739402766) (lf 118209782145171)) (node (lf 1548467) (lf 1144026466477916236) (lf 1548467) (lf 1548467)) (node (lf 1108007568553853078) (lf 900814488306286632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187076642734132) (lf 12349300792) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1026919682161262724) (lf 131954482479120) (lf 747687704002871332) (lf 1026919682161262724)) (node (lf 1581247) (lf 900818886352863248) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 7896107283534492270646) (lf 843877) (lf 843877)) (node (lf 66528306077753) (lf 16510050422) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 548871) (lf 2056435) (lf 6124985639985762959368) (lf 548871)) (node (lf 57727112241189) (lf 12080144436) (lf 8707908128071660404772) (lf 57727112241189)) (node (lf 125907840344261) (lf 112160655638556) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 8855401035659521736776) (lf 1990819) (lf 1990819))) (node (node (lf 40134926016521) (lf 3359007) (lf 127552476479496) (lf 40134926016521)) (node (lf 12886327468) (lf 918841536971112478) (lf 1098986069003272260) (lf 12886327468)) (node (lf 876619) (lf 138550545711156) (lf 876619) (lf 876619)) (node (lf 136904835899593) (lf 137998105247756) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1224988445433233416) (lf 3539277) (lf 6125057700878335901710) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 918834390481076278) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 8855337961075482624028) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 828752501791981604) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164998020038606860) (lf 3416479) (lf 101165002326036) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 1135039055815114819) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1080976068271767592) (lf 2056413) (lf 2056413)) (node (lf 9150688575524852891828) (lf 1071965573368102982) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902529086) (lf 738665111585325064) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 14362001475) (lf 9002839861568947552294) (lf 11745452171)) (node (lf 127007083520135) (lf 117658348077086) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 9150666042126304673878) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3457321) (lf 7231790286609372577804) (lf 11476770955)) (node (lf 31339638579237) (lf 105564055535656) (lf 13288276038) (lf 31339638579237)) (node (lf 114912724082885) (lf 136352327729216) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930667) (lf 1130512367651176462) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 3211609) (lf 8707610878401625505806) (lf 46732801187861)) (node (lf 66524816023607) (lf 1080969471201927232) (lf 66524816023607) (lf 66524816023607)) (node (lf 134705007206597) (lf 9297933719155262193694) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194349) (lf 1130512369261789222) (lf 16175194349) (lf 16175194349))) (node (node (lf 12819095695) (lf 89620666875920) (lf 7674593214670058078230) (lf 12819095695)) (node (lf 4362592311) (lf 12214255632) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 7527172396562072010796) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672243) (lf 127553751547992) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 7305739390291907379208) (lf 10000375941)) (node (lf 130303739125925) (lf 774704902311346204) (lf 129753513033766) (lf 130303739125925)) (node (lf 48933166964745) (lf 16912449576) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 882790748243132424) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 101164465455116) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 918828887084392492) (lf 135253889826896) (lf 103916265447589)) (node (lf 7449747527) (lf 117661971955796) (lf 7449747527) (lf 7449747527)) (node (lf 130307900154029) (lf 747682760227078164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3178857) (lf 107761669537806) (lf 1237015)) (node (lf 136352328261812) (lf 954875276826345539) (lf 136352328261812) (lf 136352328261812)) (node (lf 103367511432038939215151126) (lf 9150449838557864919070) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 1130512370469748792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 109955995164688) (lf 114359276273686) (lf 1351717)) (node (lf 17114325175) (lf 98959536488464) (lf 17114325175) (lf 17114325175)) (node (lf 1040479) (lf 7379562419573154644020) (lf 1040479) (lf 1040479)) (node (lf 9372063017957968363702) (lf 1130534364192292972) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4764917767) (lf 3375377) (lf 8560181037701221892104) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 1134992876326379548) (lf 12348751928) (lf 11142328850567594819598)) (node (lf 110514274869385) (lf 105564793733166) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731139051561) (lf 16845438984) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 25840603766799) (lf 3260741) (lf 135249326424076) (lf 25840603766799)) (node (lf 31339772796967) (lf 1135002774548742190) (lf 135256305746036) (lf 31339772796967)) (node (lf 62127843418185) (lf 6641539521041959993372) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 1130494776001740822) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145159) (lf 3539313) (lf 9530179598) (lf 118209782145159)) (node (lf 1564851) (lf 1080980466318344259) (lf 1564851) (lf 1564851)) (node (lf 66526426882121) (lf 900818886352863272) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664576213) (lf 138001863344196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 25841275035655) (lf 138546787147792) (lf 7305739405685070168100) (lf 25841275035655)) (node (lf 581699) (lf 1144014369366392848) (lf 581699) (lf 581699)) (node (lf 843843) (lf 7527172407557188288576) (lf 843843) (lf 843843)) (node (lf 13872496543863466033208) (lf 6124949611188743929864) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1204357) (lf 14020088513050675347516) (lf 8559955857719852957704) (lf 1204357)) (node (lf 31338833158153) (lf 12886237248) (lf 129753378816036) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 136349911810076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 9150666034429723279432) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205152082650513412) (lf 3490079) (lf 134149546344456) (lf 9740205152082650513412)) (node (lf 16107700396) (lf 963877533244899358) (lf 129755526299716) (lf 16107700396)) (node (lf 1053954476615417994) (lf 112162400469046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 1071941932861472780) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023080250834952) (lf 3457359) (lf 7674584203072756809742) (lf 1225023080250834952)) (node (lf 135801968320663) (lf 1116992774085738550) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 9150503880653881835548) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788341934) (lf 1130512369127571492) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12684861581) (lf 3539325) (lf 9932832788) (lf 12684861581)) (node (lf 8389107757) (lf 1135043453861691459) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 963886874261880872) (lf 2056415) (lf 2056415)) (node (lf 69827109511283) (lf 13288824902) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 2483101701) (lf 140204310388959) (lf 90169080578056) (lf 2483101701)) (node (lf 24741897609229) (lf 16107724912) (lf 8560181054193896308774) (lf 24741897609229)) (node (lf 1035937878814244998) (lf 139648580960286) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1130480481410842632) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 9002677717688710758412) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 112163272884264) (lf 134153707094086) (lf 64325255864357)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 1044920335231418382) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670547) (lf 3359067) (lf 91268994875406) (lf 117108525670547)) (node (lf 66524279119913) (lf 918844288233209928) (lf 66524279119913) (lf 66524279119913)) (node (lf 990909030104334484) (lf 9150368773764572102686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856721) (lf 1044926383417786406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302685) (lf 86865915133968) (lf 8781397859094644441110) (lf 1302685)) (node (lf 4228309039) (lf 14227767312) (lf 4228309039) (lf 4228309039)) (node (lf 2072797) (lf 9371846803936382615596) (lf 2072797) (lf 2072797)) (node (lf 140204444672215) (lf 138004682096728) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8781478916191355863048) (lf 13221666949)) (node (lf 12684992653) (lf 864776894858919964) (lf 7674737348549831868472) (lf 12684992653)) (node (lf 44535120437257) (lf 100067101294636) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 936833943771676680) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3522875) (lf 8560181039900245147660) (lf 95118293049477)) (node (lf 134702591025317) (lf 1135001675037114412) (lf 15838576728) (lf 134702591025317)) (node (lf 12322920488879407054918) (lf 139652204838996) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104396091597) (lf 1130511268542185492) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830836371463) (lf 3342697) (lf 8707754993589701623822) (lf 47830836371463)) (node (lf 499739) (lf 1080976068271767619) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 9371846796239801221150) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415221) (lf 1044936279022436408) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274378863047984037892) (lf 112163272884240) (lf 127553416003606) (lf 88255274378863047984037892)) (node (lf 9371810785588483047582) (lf 138546786926608) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2089183) (lf 9150485879449511854132) (lf 2089183) (lf 2089183)) (node (lf 9372058511608756486326) (lf 1099009161364930670) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 936823495189987336) (lf 11208302727)) (node (lf 12819226791) (lf 89620801191966) (lf 130854232637496) (lf 12819226791)) (node (lf 128107132035269) (lf 117659421818926) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 666609718919331852) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911371) (lf 3211591) (lf 81373390077966) (lf 96217938911371)) (node (lf 30239992635415) (lf 900818892459933748) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716465226405969936) (lf 9371657643955939688476) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826572574767) (lf 1130511268676403222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 3309941) (lf 130851414065166) (lf 963870385950048390)) (node (lf 1466539) (lf 1135023665269669972) (lf 1466539) (lf 1466539)) (node (lf 1549304248486510664) (lf 900819985864507432) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 139104933028053) (lf 1071964473856475204) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88859811120682653817520134) (lf 10469269532) (lf 101166076067876) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 1117004865827602448) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9298059838636526469184) (lf 1925349) (lf 1925349)) (node (lf 136905775456441) (lf 8781280757807751200776) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1204359) (lf 139104664527037) (lf 6124994647185017716744) (lf 1204359)) (node (lf 10920940896786378440712) (lf 13423370312) (lf 135250937036836) (lf 10920940896786378440712)) (node (lf 8412670172895966150788) (lf 94568603549726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 9371900864724097204300) (lf 7315693637) (lf 7315693637))) (node (node (lf 109960357789828) (lf 3260709) (lf 6051171644292049518604) (lf 109960357789828)) (node (lf 7717953587) (lf 1134996726899245086) (lf 936857580050448454) (lf 7717953587)) (node (lf 44535388872717) (lf 136351656640566) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 698139315632504846) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3391829) (lf 9002749776382260445198) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 900825483422728227) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 9298239962830412316700) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 1130537657895387172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551816850382935736334) (lf 3441023) (lf 134150351650836) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 1144052852273938499) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1135043453861691432) (lf 1728667) (lf 1728667)) (node (lf 69826975260759) (lf 1044949473161969744) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630618117) (lf 1148555359906676926) (lf 7674593206973476683784) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 16912449603) (lf 8781587019075087368230) (lf 11068532865973856059428)) (node (lf 44535120453701) (lf 12214255656) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1130484879457419272) (lf 7449944167) (lf 7449944167))) (node (node (lf 42332338626571) (lf 3522863) (lf 8559964867118130970636) (lf 42332338626571)) (node (lf 93091568025198314593337380) (lf 136350381572136) (lf 1098992666073038928) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 138551887888456) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1130534357884059662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 3539291) (lf 828740402667782158) (lf 117110136348821)) (node (lf 106115288719541) (lf 963880277192015939) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653250196) (lf 7822230222052832739358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085498367919587536) (lf 1130534359494672422) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1335331) (lf 94562496643088) (lf 7305739397988488773654) (lf 1335331)) (node (lf 8523341871) (lf 16912449552) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 9298276000423524368428) (lf 14832803997) (lf 14832803997)) (node (lf 136905775308983) (lf 2056280) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 7674728314962298044424) (lf 1006706695)) (node (lf 1433647) (lf 918841536836894748) (lf 8781541992974418231352) (lf 1433647)) (node (lf 57730333810761) (lf 116559775957036) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 1044920334828765192) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3440961) (lf 114358605185036) (lf 774704907278172292)) (node (lf 134702322458773) (lf 819750794189783086) (lf 8781713156148537688168) (lf 134702322458773)) (node (lf 12322920488879407022094) (lf 139652339056726) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139104127590573) (lf 1130531059751780372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777044238822162438) (lf 3260781) (lf 936826793724870670) (lf 10256777044238822162438)) (node (lf 1007679) (lf 1117004870861127756) (lf 1007679) (lf 1007679)) (node (lf 1108007568553951430) (lf 9371909846634584522782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329169461) (lf 1130534360702631992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229502117) (lf 117658683621392) (lf 135249997512726) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 900815587817930768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 9150539922645040398388) (lf 17114587295) (lf 17114587295)) (node (lf 66528440295513) (lf 15973179502) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13355835527) (lf 3162391) (lf 114358336749576) (lf 13355835527)) (node (lf 16040583343) (lf 783713201077731358) (lf 891820484265033796) (lf 16040583343)) (node (lf 1044949476249747652) (lf 139649654702126) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751456828358694338600) (lf 1130494775330652172) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95667109314694) (lf 3408201) (lf 7231799294908138962958) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 954870335466537012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948553) (lf 8855211860285916020764) (lf 16174948553) (lf 16174948553)) (node (lf 8523735087) (lf 1130533258909286422) (lf 8523735087) (lf 8523735087))) (node (node (lf 253979) (lf 3342711) (lf 82473304375316) (lf 253979)) (node (lf 2056363) (lf 1080981565829988387) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 918844280247222312) (lf 761931) (lf 761931)) (node (lf 136905641074869) (lf 13154607172) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 127005875298439) (lf 10603749406) (lf 8560181053094384680996) (lf 127005875298439)) (node (lf 55531042086981) (lf 86871887822876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 7822338331533634011208) (lf 1925351) (lf 1925351)) (node (lf 136905708437688) (lf 6124958618387998687240) (lf 136905708437688) (lf 136905708437688)))))) (node (node (node (node (node (lf 155653) (lf 1040507) (lf 8781289765007005958152) (lf 155653)) (node (lf 8486322024707295297670) (lf 11678277678) (lf 1062939679261392932) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 100066027552796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 9150539933640156676168) (lf 1925315) (lf 1925315))) (node (node (lf 22541129293831) (lf 3473693) (lf 9127526408) (lf 22541129293831)) (node (lf 16174669997) (lf 900827138461597726) (lf 114362363281476) (lf 16174669997)) (node (lf 1044949476249731208) (lf 117659824472116) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915977) (lf 936833944040112140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898509) (lf 3440973) (lf 8781325797102559870990) (lf 44531361898509)) (node (lf 135802102669479) (lf 1144013269854871604) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 7896026204447548293148) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 16845553686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 3219847) (lf 6789149498030877360148) (lf 1286173)) (node (lf 4362575917) (lf 1117024659922944112) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1135017065582231592) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513108) (lf 1044943975603830854) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1597579) (lf 9335178535360133824700) (lf 6789140484234552836104) (lf 1597579)) (node (lf 11745468587) (lf 14227767363) (lf 8560118003799113007142) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 109961766567966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 9150666041026793046100) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3260711) (lf 6051198665889813790732) (lf 1006739467)) (node (lf 16308953267) (lf 94568939094056) (lf 1071965570348023878) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 116561118134336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 1130504671069667342) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3424599) (lf 7674593210272011567118) (lf 1220629)) (node (lf 31339772813353) (lf 954868685058244672) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470319301) (lf 7379472335485979164702) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792527921232) (lf 882796796832153638) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671546511) (lf 1335312) (lf 6789149499130388987926) (lf 10671546511)) (node (lf 16980091053) (lf 11543085072) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 7896026213243641315372) (lf 8389369941) (lf 8389369941)) (node (lf 113039213253971786519461942) (lf 1130537660848177232) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 9076545756577952743432) (lf 10000343173)) (node (lf 11611234469) (lf 711654507528044572) (lf 8707908129171172032550) (lf 11611234469)) (node (lf 57729796874311) (lf 14362001448) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 1130494775062216712) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143965709) (lf 3178809) (lf 7305658327697637818380) (lf 42333143965709)) (node (lf 99517816152213) (lf 819749701120606252) (lf 129756331606096) (lf 99517816152213)) (node (lf 8707854109071898132620) (lf 136353133035596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 1130485979774369812) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087049461892) (lf 3228003) (lf 7305793436785970806798) (lf 954862087049461892)) (node (lf 1116998273120780468) (lf 1144024264971190339) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426780905495) (lf 9150404802561591132190) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 882806692436803640) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 100060054863888) (lf 107762206408726) (lf 1368227)) (node (lf 17114341567) (lf 1116979577059786768) (lf 17114341567) (lf 17114341567)) (node (lf 778327) (lf 7379517383576880857140) (lf 778327) (lf 778327)) (node (lf 140204310192311) (lf 1130538761970434152) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617368583) (lf 3293449) (lf 107761266884616) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 1080971123422527516) (lf 114361557975096) (lf 11142328850567594852390)) (node (lf 99135164195684672269221896) (lf 139649520484396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1130537656016338952) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707908) (lf 3178821) (lf 127552744914956) (lf 918828892453707908)) (node (lf 9002857884217955877012) (lf 918829986596020270) (lf 134156257230956) (lf 9002857884217955877012)) (node (lf 7583965257) (lf 139654620758136) (lf 7583965257) (lf 7583965257)) (node (lf 8855504637150434525356) (lf 16845537300) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488007) (lf 3457393) (lf 1062927584633487374) (lf 100615985488007)) (node (lf 1548459) (lf 1144026463994478659) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 1116987273641295912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 16845832248) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8412526040113556504708) (lf 136350381572112) (lf 8707610890496253411364) (lf 8412526040113556504708)) (node (lf 1581245) (lf 954862082686615568) (lf 1581245) (lf 1581245)) (node (lf 942181) (lf 8855337975369133785142) (lf 942181) (lf 942181)) (node (lf 66528305946681) (lf 16846340214) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056427) (lf 6789068426640514777096) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 12215148598) (lf 8781695104366632828964) (lf 31338833174537)) (node (lf 112713432342661) (lf 116558702215196) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 9150548940839411433544) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061023700435124228) (lf 3408159) (lf 9003074032256896827400) (lf 9740061023700435124228)) (node (lf 16107552940) (lf 954852741804097566) (lf 13154058308) (lf 16107552940)) (node (lf 15772262603) (lf 139650057355316) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 1044920335097200652) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10035389073414974177288) (lf 3359055) (lf 6789140487533087719438) (lf 10035389073414974177288)) (node (lf 135801968418967) (lf 918834384642531382) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929188018558074372242) (lf 9150485866255372320796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788374758) (lf 1130504672546062372) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 85837127663780156267462668) (lf 3441021) (lf 8560181044298291658772) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 1135039060579942512) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 1117004865827602472) (lf 1810587) (lf 1810587)) (node (lf 9298262528114529304756) (lf 1130534361642156102) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1089541) (lf 14093884496544902398014) (lf 8707601867903835865096) (lf 1089541)) (node (lf 15772016811) (lf 16107044899) (lf 101166210285606) (lf 15772016811)) (node (lf 127008023044231) (lf 131951999451166) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 9372026971011221946454) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3309867) (lf 7305577262904345001996) (lf 13624254603)) (node (lf 31339638579221) (lf 109962102112296) (lf 127556637229126) (lf 31339638579221)) (node (lf 130306155323595) (lf 138551351017536) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478797) (lf 936833944174329870) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182981046450943836164) (lf 3277145) (lf 8781397854696597929998) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 1116998271643877440) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510330671253) (lf 6715398556030482104350) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 1130517866820010022) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966579343) (lf 85766403489808) (lf 747680007421476886) (lf 14966579343)) (node (lf 4362592303) (lf 12885426192) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 7822320301741961707564) (lf 8389369885) (lf 8389369885)) (node (lf 136905775538391) (lf 138004279394392) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 7674674271766769500168) (lf 11074117765)) (node (lf 12684992677) (lf 819744752848519196) (lf 134151559610406) (lf 12684992677)) (node (lf 57729259986953) (lf 17046683688) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1130511267736879112) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3391803) (lf 7674728317161321299980) (lf 95118293049483)) (node (lf 103916265447573) (lf 954857689941966892) (lf 1062977062656868440) (lf 103916265447573)) (node (lf 5436399631) (lf 131955623329876) (lf 5436399631) (lf 5436399631)) (node (lf 139104396091621) (lf 1130494775867523092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650327059) (lf 3211625) (lf 7674737325460087685134) (lf 30238650327059)) (node (lf 516157) (lf 954875284275494988) (lf 516157) (lf 516157)) (node (lf 103367511432038389123694614) (lf 7527172388865490616350) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 936849887965347896) (lf 2007157) (lf 2007157))) (node (node (lf 29140078370853) (lf 109964249595920) (lf 1062931982679998486) (lf 29140078370853)) (node (lf 12819226783) (lf 105557411561488) (lf 12819226783) (lf 12819226783)) (node (lf 778271) (lf 7527172400960118521908) (lf 778271) (lf 778271)) (node (lf 9372063017957968232630) (lf 1130537662727225452) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 8781541966586139164680) (lf 4765048839)) (node (lf 11745452199) (lf 1135014318951071772) (lf 8707908139066776682552) (lf 11745452199)) (node (lf 128107132035271) (lf 109962840309806) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 698136016963354636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2080514063) (lf 3293509) (lf 6051198666989325418510) (lf 2080514063)) (node (lf 31339772698647) (lf 1135002771931029550) (lf 31339772698647) (lf 31339772698647)) (node (lf 44535388905489) (lf 6715326497336932417564) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 828747553654112278) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 3178869) (lf 8707908115977032499214) (lf 819742003734659206)) (node (lf 1564843) (lf 1080980471888609364) (lf 1564843) (lf 1564843)) (node (lf 66526426865737) (lf 954862082686615592) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104664576181) (lf 1044942876092203076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 56628003282983) (lf 138551552344080) (lf 828752497295687716) (lf 56628003282983)) (node (lf 614467) (lf 918844280247222288) (lf 614467) (lf 614467)) (node (lf 942147) (lf 7822320312737077985344) (lf 942147) (lf 942147)) (node (lf 13872496543862660726840) (lf 6789032397843495747592) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1335429) (lf 14020088513050675216444) (lf 8707529810309797806088) (lf 1335429)) (node (lf 57728185999397) (lf 12885450816) (lf 9076870031144286797860) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 138548935098396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 9298239987019668127816) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205152083120300038) (lf 3522847) (lf 135249057988616) (lf 9740205152083120300038)) (node (lf 1466419) (lf 1080953531370700830) (lf 130855037943876) (lf 1466419)) (node (lf 1679437) (lf 116560447045686) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 1130537656284774412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1543675923) (lf 3539279) (lf 738668410120208398) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1135007172595253302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610181) (lf 9298077833243826683932) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144045712696983726) (lf 90170356072484) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 103914386137229) (lf 3359103) (lf 8707908119275567382548) (lf 103914386137229)) (node (lf 8389107741) (lf 1144050655733727352) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1117009263874179112) (lf 1826971) (lf 1826971)) (node (lf 69827109511255) (lf 16845946950) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 4630585349) (lf 1148555360443678942) (lf 6789149491433807593480) (lf 4630585349)) (node (lf 59926403964965) (lf 16644333688) (lf 8781541983078813581350) (lf 59926403964965)) (node (lf 8486466154191170060422) (lf 11543085096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 698136016694919176) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3359023) (lf 81373255860236) (lf 1155085)) (node (lf 64325255864341) (lf 116561319460904) (lf 135253218738246) (lf 64325255864341)) (node (lf 130305886871693) (lf 117661166649416) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 1130531059349127182) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136283283) (lf 3391835) (lf 7231952417295469838350) (lf 117110136283283)) (node (lf 66524816023593) (lf 954873077803057219) (lf 66524816023593) (lf 66524816023593)) (node (lf 1098999269653364884) (lf 9297942726354516951070) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175177961) (lf 1130531060959739942) (lf 16175177961) (lf 16175177961))) (node (node (lf 1581215) (lf 10939072528) (lf 9002758787979561713686) (lf 1581215)) (node (lf 4228309023) (lf 14362001424) (lf 4228309023) (lf 4228309023)) (node (lf 1810589) (lf 7896125292435443646508) (lf 1810589) (lf 1810589)) (node (lf 140204444672183) (lf 138005084799064) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 9002839845076273135624) (lf 13221798021)) (node (lf 15906218125) (lf 900827138327379996) (lf 891813887195267128) (lf 15906218125)) (node (lf 57730333745221) (lf 105564659515436) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1130517864806744072) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3350935) (lf 9076689873965052117004) (lf 112710479093893)) (node (lf 134702591025301) (lf 1144008874291871788) (lf 15972810840) (lf 134702591025301)) (node (lf 12322848423588385046542) (lf 131955757547606) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104396091565) (lf 891797948303196180) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3178861) (lf 8781541969884674048014) (lf 47832447049751)) (node (lf 1007677) (lf 1080976073842098252) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 7896125284738862252062) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867093) (lf 1130531062167699512) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88255274414891845003001860) (lf 116559171977232) (lf 129752439291926) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 139646432772112) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 9298059832039456702516) (lf 1826975) (lf 1826975)) (node (lf 2039929) (lf 1130537662861443182) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355786375) (lf 3195157) (lf 8560226073697495678984) (lf 13355786375)) (node (lf 11745419407) (lf 774708756708950046) (lf 134152767569976) (lf 11745419407)) (node (lf 114912455598217) (lf 131953073193006) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820872) (lf 1130484879725854732) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 96217938911367) (lf 3260743) (lf 6051207674188580175886) (lf 96217938911367)) (node (lf 65424633159703) (lf 918833290969448500) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 1116978477548240924) (lf 14027432137) (lf 14027432137)) (node (lf 7584210991) (lf 85222218203158) (lf 7584210991) (lf 7584210991))) (node (node (lf 963870386419851398) (lf 3342709) (lf 134149948997646) (lf 963870386419851398)) (node (lf 1466523) (lf 1135023667417153620) (lf 1466523) (lf 1466523)) (node (lf 1549304248486494280) (lf 963870381587218472) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 139104933028021) (lf 1130534361507938372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811120685952352403462) (lf 10940022812) (lf 8781532974780047196196) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1117009263874179088) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9371846814931498893376) (lf 1990885) (lf 1990885)) (node (lf 136905641238713) (lf 76974940848136) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1335431) (lf 1139548161054703836) (lf 8559964864919107715080) (lf 1335431)) (node (lf 10920940896786378424328) (lf 13691543628) (lf 7231952430489609371686) (lf 10920940896786378424328)) (node (lf 1630279) (lf 95668115193886) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 9150548943038434689100) (lf 7315693605) (lf 7315693605))) (node (node (lf 109960357789828) (lf 3309861) (lf 6789041407241773760524) (lf 109960357789828)) (node (lf 12282405043) (lf 1134993975838007326) (lf 8560226107782356140102) (lf 12282405043)) (node (lf 59928820162573) (lf 138550679928886) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 738675560569667598) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3424597) (lf 90169483231246) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 900825489529700416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 819741997224230942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 11007123492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960965571011592206) (lf 3473791) (lf 6125057705276382412822) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 1144052856904466556) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 1144050653250650152) (lf 2056395) (lf 2056395)) (node (lf 69826975260727) (lf 1130531063778312272) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483200005) (lf 9408965512754617893054) (lf 747672310840082440) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 16913031292) (lf 114360350015526) (lf 11068532857727317475340)) (node (lf 48933166964805) (lf 12885426216) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 1130485978969063432) (lf 7986815079) (lf 7986815079))) (node (node (lf 15944059559941) (lf 3391797) (lf 82472767504396) (lf 15944059559941)) (node (lf 93091568025198314593337364) (lf 138549404860456) (lf 1107999865461997648) (lf 93091568025198314593337364)) (node (lf 130306960629957) (lf 139651399532616) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 1130537656418992142) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136283269) (lf 3318163) (lf 8560117990604973473806) (lf 117110136283269)) (node (lf 136901614297269) (lf 1080973874818842696) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 7896017198347805163550) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1130537658029604902) (lf 7986913395) (lf 7986913395))) (node (node (lf 303139) (lf 95668450738192) (lf 828744800714293270) (lf 303139)) (node (lf 8523341855) (lf 17046683664) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 7896026214343152943150) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421719) (lf 1130533264412213352) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 882780299661443080) (lf 1543577607)) (node (lf 25841409253391) (lf 954852741669879836) (lf 9002902921859335503928) (lf 25841409253391)) (node (lf 48933703852041) (lf 117659287601196) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 1130531058946473992) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 3473729) (lf 1044912086343942156) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 864786796906020910) (lf 9003074085033454960744) (lf 6936804533563976614036)) (node (lf 1712209) (lf 136355548954736) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 1130533258775068692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044239291965446) (lf 3162479) (lf 8560226076996030562318) (lf 10256777044239291965446)) (node (lf 417835) (lf 1135019267223158860) (lf 417835) (lf 417835)) (node (lf 999917328870719638) (lf 9298275992726942973982) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389300) (lf 1130537659237564472) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 810742502000967812) (lf 117660831105040) (lf 6789149506826970382372) (lf 810742502000967812)) (node (lf 175926223028284) (lf 1116988373152940048) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827025) (lf 9298113875234985246772) (lf 1827025) (lf 1827025)) (node (lf 66528440295481) (lf 16846274670) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 1044909887320686600) (lf 11208417415)) (node (lf 16040452239) (lf 810737553727979550) (lf 8560181070686570725444) (lf 16040452239)) (node (lf 936859236700815496) (lf 100067638165556) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108807751488355205487591464) (lf 828747552983023628) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 95668115988618) (lf 3424585) (lf 7305586271203111387150) (lf 95668115988618)) (node (lf 101717107957927) (lf 963869287243235380) (lf 101717107957927) (lf 101717107957927)) (node (lf 131955422757064) (lf 9150359765465805717532) (lf 131955422757064) (lf 131955422757064)) (node (lf 110621361578709332567834670) (lf 1130534358420930582) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1286299) (lf 3408249) (lf 6125057704176870785044) (lf 1286299)) (node (lf 2056347) (lf 1117010363385823267) (lf 2056347) (lf 2056347)) (node (lf 1007709) (lf 954873077803057192) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 16845930564) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 819750800901554310) (lf 1335336) (lf 8781541981979301953572) (lf 819750800901554310)) (node (lf 46734412128261) (lf 10469310492) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 8855355999663247949896) (lf 1990887) (lf 1990887)) (node (lf 1121531563521933496) (lf 6789041405042750504968) (lf 1121531563521933496) (lf 1121531563521933496)))))) (node (node (node (node (node (lf 155655) (lf 2072827) (lf 78074452492296) (lf 155655)) (node (lf 31338833174565) (lf 11677491246) (lf 1071946878650351652) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 105563585773596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 9298113886230101524552) (lf 1925283) (lf 1925283))) (node (node (lf 40133315338247) (lf 3490077) (lf 8707908112678497615880) (lf 40133315338247)) (node (lf 16174817455) (lf 918823944785068062) (lf 1044942872669519940) (lf 16174817455)) (node (lf 1663051) (lf 131953475846196) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1130517865075179532) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44531361898505) (lf 3457357) (lf 9076473702282449567758) (lf 44531361898505)) (node (lf 135802102669463) (lf 864791194952532022) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 7379562406379015110684) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 747687708499165220) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478020865789331144716) (lf 3375485) (lf 7305739396888977145876) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 1117024657037197379) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1144024264971190312) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513076) (lf 1130531063107223622) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1335443) (lf 2089087) (lf 7231862342004387381256) (lf 1335443)) (node (lf 11611234443) (lf 14362001443) (lf 8707691956389057855526) (lf 11611234443)) (node (lf 127008023060679) (lf 112160789856286) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 9298239993616737894484) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 3309863) (lf 6124985642184786214924) (lf 2885804043)) (node (lf 8929043885775664726162) (lf 95668450738216) (lf 1098987168514900038) (lf 8929043885775664726162)) (node (lf 100344827939109294114947084) (lf 117660629778496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1130511268139532302) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 3490135) (lf 747675609374965774) (lf 29139004465171)) (node (lf 66524279136309) (lf 963875884313002048) (lf 66524279136309) (lf 66524279136309)) (node (lf 117112149942421) (lf 7895981169550786134046) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1130511269750145062) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095703) (lf 548880) (lf 7231871356900223533078) (lf 12819095703)) (node (lf 16980091037) (lf 11677319184) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 7379562415175108132908) (lf 6241820701) (lf 6241820701)) (node (lf 113038991888536552793096246) (lf 1130538760359821392) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 11074084997) (lf 3260675) (lf 91268592222216) (lf 11074084997)) (node (lf 11611234445) (lf 89620666974236) (lf 9076843010646034153510) (lf 11611234445)) (node (lf 44535120453641) (lf 16107044904) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 828747552714588168) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 3211577) (lf 747674509863337996) (lf 42334217707533)) (node (lf 134702322573477) (lf 864785697394393132) (lf 130855843250256) (lf 134702322573477)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 738675560972320788) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957683957892) (lf 3309923) (lf 882783598196326414) (lf 7822230220957683957892)) (node (lf 1116998273120780468) (lf 1144024269602144328) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 103367511432038939215151174) (lf 9297978755151535980574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 1130511270958104632) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 105564055535632) (lf 108861718052886) (lf 1400995)) (node (lf 12819292335) (lf 1134993975837704208) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 7822239241346715402292) (lf 8523604055) (lf 8523604055)) (node (lf 135805189939383) (lf 15570526312) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 7674737322161552801800) (lf 4764852231)) (node (lf 11142328842320922066958) (lf 1116982328255512604) (lf 1044936275599753272) (lf 11142328842320922066958)) (node (lf 114912455614661) (lf 98967723868206) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227529) (lf 1130538755527983112) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3195205) (lf 129751768203276) (lf 1171471)) (node (lf 9002857885867424645268) (lf 954858789453594670) (lf 135255768875116) (lf 9002857885867424645268)) (node (lf 5436416017) (lf 139654889193596) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368015970476) (lf 738675561106538518) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532423) (lf 3482023) (lf 1071934784022446094) (lf 118208171532423)) (node (lf 1548443) (lf 1144026468625399884) (lf 1548443) (lf 1548443)) (node (lf 48934106603593) (lf 900815587817930792) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641320661) (lf 891820488761327684) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1368103) (lf 136352529055760) (lf 91270471270436) (lf 1368103)) (node (lf 1581241) (lf 1116991671687872528) (lf 1581241) (lf 1581241)) (node (lf 827459) (lf 9371846809433940754486) (lf 827459) (lf 827459)) (node (lf 66527500640313) (lf 5460866824533992112136) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 7305577260705321746440) (lf 1106053)) (node (lf 57728185999399) (lf 12214362166) (lf 9076843009546522525732) (lf 57728185999399)) (node (lf 125908377247941) (lf 117658213859356) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 9298122893429356281928) (lf 1876069) (lf 1876069))) (node (node (lf 9740205138888510980100) (lf 3440927) (lf 129751499767816) (lf 9740205138888510980100)) (node (lf 131954281660588) (lf 954849988058832926) (lf 8707908145663846449220) (lf 131954281660588)) (node (lf 13758980235) (lf 105565330604086) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 1130531059214909452) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1225023080250851340) (lf 3408207) (lf 7231862345302922264590) (lf 1225023080250851340)) (node (lf 105015642742935) (lf 963870386754863158) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 7896125283639350624284) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 882795697320525860) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10537312397) (lf 3473789) (lf 1044916484390453268) (lf 10537312397)) (node (lf 8389107765) (lf 1144046257687216240) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 1135019264605519912) (lf 1827027) (lf 1827027)) (node (lf 9298276040562678857908) (lf 1130537660177088582) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 872488965) (lf 14093884496544365527102) (lf 8781388844198808289288) (lf 872488965)) (node (lf 8633859947400709554314) (lf 16107462768) (lf 107763280150566) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 136350046027806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 9298276023513268551766) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3375405) (lf 7674512144379207122956) (lf 11476787339)) (node (lf 64324987412517) (lf 109964249595944) (lf 129755660517446) (lf 64324987412517)) (node (lf 114912724082829) (lf 139650862661696) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 1130517865209397262) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981059645083369476) (lf 3293529) (lf 9002758783581515202574) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 1135012670153392192) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704470204565) (lf 7084333437505344225310) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194345) (lf 91269867700262) (lf 16175194345) (lf 16175194345))) (node (node (lf 8191210140077751713934) (lf 107212852920336) (lf 8560036930209727168534) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 13422362640) (lf 4362592287) (lf 4362592287)) (node (lf 1810645) (lf 8855337969871575646252) (lf 1810645) (lf 1810645)) (node (lf 136905775538359) (lf 138004547862616) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 828737104132898824) (lf 13221601413)) (node (lf 11611185293) (lf 819740898585133084) (lf 135251071254566) (lf 11611185293)) (node (lf 48933703852101) (lf 95669054717996) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 891797947497889800) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3473723) (lf 107761535320076) (lf 112710479093899)) (node (lf 134702859493557) (lf 963864889196724268) (lf 1099005860212703320) (lf 134702859493557)) (node (lf 7449747471) (lf 136353669906516) (lf 7449747471) (lf 7449747471)) (node (lf 132507057823949) (lf 828747553519894548) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836371475) (lf 3260777) (lf 891790797451083790) (lf 47830836371475)) (node (lf 499763) (lf 963882476215304259) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 8855337962174994251806) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 101165472350264) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 55528357437477) (lf 112161125400592) (lf 10067050518) (lf 55528357437477)) (node (lf 17114325167) (lf 116553870016528) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 7822320306140008218676) (lf 8523603999) (lf 8523603999)) (node (lf 9150697582724241866934) (lf 15838961772) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 9076689871766028861448) (lf 9597689991)) (node (lf 11745452175) (lf 1144003926019784732) (lf 127555697705016) (lf 11745452175)) (node (lf 114912455614601) (lf 112161863598126) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1130481581190922252) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154255887) (lf 3342661) (lf 7305577264003856629774) (lf 3154255887)) (node (lf 65424767508519) (lf 1144009973803499566) (lf 65424767508519) (lf 65424767508519)) (node (lf 62127843418129) (lf 7895918118056491204636) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574823) (lf 1130504671606538262) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 963857191810515078) (lf 3195253) (lf 127552879132686) (lf 963857191810515078)) (node (lf 1564827) (lf 1117009266760155220) (lf 1564827) (lf 1564827)) (node (lf 1549304248486510676) (lf 1116991671687872552) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 134706483601589) (lf 1130531062973005892) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 56628540153895) (lf 139648916504592) (lf 8781478931584518651940) (lf 56628540153895)) (node (lf 680003) (lf 1080973869248479248) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 8855337980866691924032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554793) (lf 630578720528236552) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1597573) (lf 14020088513050138345532) (lf 81372987424776) (lf 1597573)) (node (lf 57727112224777) (lf 13423108168) (lf 130852890460196) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 139648446742556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 9298276015816687157320) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205152083120300036) (lf 3178789) (lf 5460875833932270125068) (lf 9740205152083120300036)) (node (lf 3691421747) (lf 1080971123556745246) (lf 134153572876356) (lf 3691421747)) (node (lf 42336231399437) (lf 117659958689846) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465800) (lf 10403020812) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10134659219) (lf 3244369) (lf 8560027918612425900046) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1135007169977540662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 9150548916650155622428) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 1044925283906158628) (lf 1974385) (lf 1974385))) (node (node (lf 8117414155484147122316) (lf 3383707) (lf 127553281785876) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1144050653250650179) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1135023662652096552) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 114359611883600) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1409392645) (lf 1148555360443678910) (lf 7231871349203642138632) (lf 1409392645)) (node (lf 59926403915789) (lf 16643981379) (lf 108862791794726) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 11677319208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1130481580922486792) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559947) (lf 3457327) (lf 6124994649384040972300) (lf 15944059559947)) (node (lf 64324987297813) (lf 117660831105064) (lf 1044949469739286608) (lf 64324987297813)) (node (lf 130306155323589) (lf 131954818023496) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 1130533258372415502) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626117) (lf 3440987) (lf 7305739393590442262542) (lf 99516339626117)) (node (lf 11511308765289750364200) (lf 963880277192015907) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1098995421161226388) (lf 9371729702649489375262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16175177937) (lf 1130533259983028262) (lf 16175177937) (lf 16175177937))) (node (node (lf 1581213) (lf 13086556176) (lf 9076545764274534137878) (lf 1581213)) (node (lf 8523341879) (lf 16107044880) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 9150503889449974857772) (lf 14832804045) (lf 14832804045)) (node (lf 136905775440087) (lf 138005219033176) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 101164197019656) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 918823944650850332) (lf 8560181064089500958776) (lf 130303739076749)) (node (lf 48933166948361) (lf 109962706092076) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 85221278679048) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3375425) (lf 108861046964236) (lf 112711552835717)) (node (lf 103915996881045) (lf 1144008871808360492) (lf 16375513176) (lf 103915996881045)) (node (lf 12322920481182422974478) (lf 136353804124246) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 132507057627309) (lf 1130512368053829652) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832446984199) (lf 3195245) (lf 9076689875064563744782) (lf 47832446984199)) (node (lf 516147) (lf 1117004868713644108) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 7896161313535881281566) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727597867061) (lf 1130533261190987832) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88255274414894044026257412) (lf 116553870237712) (lf 130851950936086) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 900814488306286608) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587351) (lf 9371846808334429126708) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393833) (lf 1108016360619688046) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 8707800026287440527368) (lf 10134610055)) (node (lf 16040452263) (lf 774706001822973982) (lf 135252279214136) (lf 16040452263)) (node (lf 128106595131529) (lf 136351119769646) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 738675560435449868) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 783713206178758790) (lf 3293511) (lf 6124994650483552600078) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 918833285130903604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 7527046286976412385308) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735147) (lf 1044920335768289302) (lf 8523735147) (lf 8523735147))) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 6124994653782087483412) (lf 7896026205551422750854)) (node (lf 2056371) (lf 1144030862041055299) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 1116992771199516712) (lf 778333) (lf 778333)) (node (lf 136905641205973) (lf 1130537660042870852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100617059360903) (lf 10469531676) (lf 107763145932836) (lf 100617059360903)) (node (lf 1728707) (lf 1135023662652096528) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 7896125303430559924288) (lf 1876163) (lf 1876163)) (node (lf 136905708437736) (lf 5534662808028219293704) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 1597575) (lf 1139548161054703804) (lf 8707538817509052563464) (lf 1597575)) (node (lf 1400875) (lf 13690830915) (lf 7305739406784581795878) (lf 1400875)) (node (lf 5839069255) (lf 98966650126366) (lf 5839069255) (lf 5839069255)) (node (lf 7852564549) (lf 9371909871923351961676) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960357789828) (lf 3326245) (lf 7305550241306580729868) (lf 109960357789828)) (node (lf 12148170899) (lf 1135014319085289502) (lf 9076734941847163109446) (lf 12148170899)) (node (lf 59928551661581) (lf 139650191573046) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 747682759824424974) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 3539285) (lf 6789149494732342476814) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 900825483422752832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 864777994169024542) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 16845668388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399830) (lf 3506559) (lf 6789140491931134230550) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 10469212176) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 7379508371979579588652) (lf 1663131) (lf 1663131)) (node (lf 69826975162455) (lf 1130533262801600592) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 8560036922513145774088) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 17046683683) (lf 1044926379995103270) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 13422362664) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 738675560167014408) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740152582149) (lf 3424565) (lf 8707601870102859120652) (lf 24740152582149)) (node (lf 101716973740197) (lf 139648916504616) (lf 13959364688) (lf 101716973740197)) (node (lf 130305886822541) (lf 116561923440716) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 10403037198) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 810733704834072708) (lf 3514795) (lf 8781478919489890746382) (lf 810733704834072708)) (node (lf 136902151184567) (lf 1135017065582231619) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426915254343) (lf 9297969747952281223198) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 1130538757541249062) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 95662008287248) (lf 8560117995003019984918) (lf 319523)) (node (lf 12953575607) (lf 1116978477548142608) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 9371765740242601426990) (lf 14832738461) (lf 14832738461)) (node (lf 140204310421687) (lf 1071984265065775208) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 8560172030501967134728) (lf 2617319431)) (node (lf 61026049810471) (lf 963856087935901724) (lf 9076689898154307928120) (lf 61026049810471)) (node (lf 57729796874249) (lf 131952938975276) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1130533257969762312) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3506497) (lf 1062926485121859596) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 864786790463569966) (lf 130857453863016) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 138554572243056) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 1071941933398343700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488019) (lf 3285391) (lf 8781587005880947834894) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 1135019264605519939) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951382) (lf 9372062969021915398174) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187077582258228) (lf 1107986673805738040) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1026919682631049378) (lf 131952334995472) (lf 7231871364596804927524) (lf 1026919682631049378)) (node (lf 175926223028280) (lf 1135002771930857488) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810641) (lf 9298122882434240004148) (lf 1810641) (lf 1810641)) (node (lf 66528440164409) (lf 1130538762775740532) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 1062924286098604040) (lf 13355901063)) (node (lf 131403384938639) (lf 819744752982736926) (lf 108864805060676) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 105565196386356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 1130504670935449612) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 95668115988614) (lf 3457353) (lf 7674521152677973508110) (lf 95668115988614)) (node (lf 101717107957911) (lf 1080962877555081268) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 7895990175650529263644) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 1130537656955863062) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302683) (lf 3424633) (lf 6789140490831622602772) (lf 1302683)) (node (lf 9224227824150015983770) (lf 1117010366271782998) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 963880277192015912) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 1130517868967493702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1035927981531652258) (lf 548904) (lf 108862657576996) (lf 1035927981531652258)) (node (lf 97926681115943860034904130) (lf 94568469331996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 9371864833728054919240) (lf 1892547) (lf 1892547)) (node (lf 136905708339384) (lf 7305550239107557474312) (lf 136905708339384) (lf 136905708339384)))))) (node (node (node (node (node (lf 286727) (lf 2089211) (lf 6051198663690790535176) (lf 286727)) (node (lf 22542605918217) (lf 12080930868) (lf 11006574628) (lf 22542605918217)) (node (lf 117111747322053) (lf 109961632350236) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 9371900862525073948744) (lf 1990851) (lf 1990851))) (node (node (lf 40134925950981) (lf 3522845) (lf 9076842994153359736840) (lf 40134925950981)) (node (lf 16174817453) (lf 918821190502998046) (lf 1062957271447437380) (lf 16174817453)) (node (lf 630859) (lf 136351522422836) (lf 630859) (lf 630859)) (node (lf 132506789388489) (lf 85221547114508) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361882121) (lf 3490125) (lf 82472901722126) (lf 44531361882121)) (node (lf 100617327796375) (lf 900819991971561526) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 9298023790048298139676) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 1130494776941264932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164998020038606868) (lf 3391869) (lf 9076626827968315326484) (lf 10478164998020038606868)) (node (lf 8389140541) (lf 1135039058432458864) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 954875276826345512) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618382004) (lf 1130533262130511942) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 7305649318299359805448) (lf 1597587)) (node (lf 15772000427) (lf 14362632278) (lf 8781478932684030279718) (lf 15772000427)) (node (lf 118210990497927) (lf 116558836432926) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 9372081013107238862932) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3326247) (lf 6789068428839538032652) (lf 9597722763)) (node (lf 1482805) (lf 100066497314856) (lf 1107994367903858758) (lf 1482805)) (node (lf 100344827939109294114897932) (lf 131954281152576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 891797947900542990) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 3178841) (lf 8560036925811680657422) (lf 46731190509587)) (node (lf 35737953558569) (lf 1080969474624847936) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319253) (lf 9150359766565317345310) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107217) (lf 891803996086911014) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14966579351) (lf 1597456) (lf 7305658333195195957270) (lf 14966579351)) (node (lf 1564735) (lf 12080021520) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 7896071249239915102252) (lf 8389369933) (lf 8389369933)) (node (lf 113039213253971785714155574) (lf 16846028880) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 7231952413996934955016) (lf 13221568645)) (node (lf 15906218155) (lf 774708756574732316) (lf 127554489745446) (lf 15906218155)) (node (lf 57730333745223) (lf 16643981352) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 1130504670667014152) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 3277113) (lf 7674674273965792755724) (lf 42334217805837)) (node (lf 134702322573461) (lf 918828892922937388) (lf 134154378182736) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 139651667968076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 1130493676355878932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248516) (lf 3342691) (lf 8560172033800502018062) (lf 954862087519248516)) (node (lf 136352328261814) (lf 954875282128011340) (lf 136352328261814) (lf 136352328261814)) (node (lf 103366625961301253300994070) (lf 7896071241543333707806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 891813891691561016) (lf 16309182643) (lf 16309182643))) (node (node (lf 1466531) (lf 105557613084688) (lf 8560226081394077073430) (lf 1466531)) (node (lf 12819292319) (lf 1144001175226662928) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 9297978767246163886132) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363734) (lf 16846225512) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 2617434119) (lf 3195149) (lf 891787498916200456) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 1134996726765027356) (lf 1107986671322464312) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 100067235512366) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 10402988040) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 17043571204107) (lf 3227973) (lf 130851279847436) (lf 17043571204107)) (node (lf 1499191) (lf 1080959579020197934) (lf 134156391448686) (lf 1499191)) (node (lf 7583965201) (lf 6420178592157042720796) (lf 7583965201) (lf 7583965201)) (node (lf 9298226494919463764140) (lf 747682760361295894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 3506545) (lf 1107963581578280974) (lf 118209782210711)) (node (lf 2056381) (lf 1080980469741125716) (lf 2056381) (lf 2056381)) (node (lf 66526426882133) (lf 1116988373152940072) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641320629) (lf 1130512371275055172) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 30239724216359) (lf 138549404860432) (lf 7231952429390097743908) (lf 30239724216359)) (node (lf 565315) (lf 1135006070465789968) (lf 565315) (lf 565315)) (node (lf 942183) (lf 9150548930943806783542) (lf 942183) (lf 942183)) (node (lf 13872496543863466164280) (lf 6051162634893771505672) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347548) (lf 666607517547266056) (lf 1138821)) (node (lf 57727112241161) (lf 12885426211) (lf 127554355527716) (lf 57727112241161)) (node (lf 117111747289221) (lf 131951865233436) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 9371909869724328706120) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605864921497911300) (lf 3473695) (lf 130851011411976) (lf 79791760605864921497911300)) (node (lf 16107700398) (lf 963857187447791646) (lf 127556503011396) (lf 16107700398)) (node (lf 15772246155) (lf 109963377180726) (lf 15772246155) (lf 15772246155)) (node (lf 1117024664621465828) (lf 1130533258238197772) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1225023080250851336) (lf 3440975) (lf 7305649321597894688782) (lf 1225023080250851336)) (node (lf 135802505322663) (lf 1080963977066709046) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369477) (lf 8855355975473992138780) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144046262788374702) (lf 891802896575283236) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14832345237) (lf 3506557) (lf 1062930883168370708) (lf 14832345237)) (node (lf 4094009373) (lf 1144046255204073539) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 1144026463994478632) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1130538759688732742) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 115457101795695841518534718) (lf 9076536749378697986056) (lf 1409359877)) (node (lf 1417261) (lf 16107044931) (lf 7674737338654227218470) (lf 1417261)) (node (lf 963880284776317062) (lf 138549069316126) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 698134917183275016) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3391789) (lf 666609716570521612) (lf 13624270987)) (node (lf 31339638464533) (lf 112155286634531) (lf 130855172161606) (lf 31339638464533)) (node (lf 130305886871749) (lf 112163608428616) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930661) (lf 85221681332238) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516339626131) (lf 3342681) (lf 9076545759876487626766) (lf 99516339626131)) (node (lf 66524816023605) (lf 1144019869408149568) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269653364932) (lf 7895990176750040891422) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194321) (lf 137999850078246) (lf 16175194321) (lf 16175194321))) (node (node (lf 12953313437) (lf 89620801110032) (lf 8707610882799672016918) (lf 12953313437)) (node (lf 8523358271) (lf 13690830864) (lf 8523358271) (lf 8523358271)) (node (lf 1810637) (lf 9298059827641410191404) (lf 1810637) (lf 1810637)) (node (lf 140204444672231) (lf 130852286480472) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 8707691939896383438856) (lf 11074183301)) (node (lf 15906218149) (lf 864780749122306076) (lf 107764488110136) (lf 15906218149)) (node (lf 57729796874309) (lf 98967589650476) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1130512367248523272) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3506491) (lf 7674737324360576057356) (lf 112711552835723)) (node (lf 101716973625493) (lf 1116987276527599660) (lf 15570108504) (lf 101716973625493)) (node (lf 7449665551) (lf 138552693194836) (lf 7449665551) (lf 7449665551)) (node (lf 132507057823917) (lf 1130504671472320532) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327047) (lf 3309929) (lf 8560181040999756775438) (lf 30238650327047)) (node (lf 499755) (lf 1080976071694614604) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 9298059819944828796958) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415253) (lf 138001058037816) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139809902597) (lf 112155286855696) (lf 8707908120375079010326) (lf 29139809902597)) (node (lf 17114325151) (lf 136347495235600) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 7896107282434980642868) (lf 1827031) (lf 1827031)) (node (lf 9372063017957162926262) (lf 16846258284) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 108860778528776) (lf 10134560903)) (node (lf 16040452267) (lf 1144000075715338268) (lf 129754720993336) (lf 16040452267)) (node (lf 128106595147913) (lf 116559910174766) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 698139315498287116) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3154370575) (lf 3162439) (lf 7674512145478718750734) (lf 3154370575)) (node (lf 65424767508503) (lf 864790095440904244) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843385361) (lf 9150296715071022415900) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523751535) (lf 882790749182656534) (lf 8523751535) (lf 8523751535))) (node (node (lf 963870386419851410) (lf 3277173) (lf 129751902421006) (lf 963870386419851410)) (node (lf 2056383) (lf 1117009263874179139) (lf 2056383) (lf 2056383)) (node (lf 12691900403601495457864) (lf 1135006070465789992) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104933028069) (lf 1130533261996294212) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88859811084653856798556166) (lf 139646432993296) (lf 9002839860469435924516) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 1135017065582231568) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9150485886046581620800) (lf 1892581) (lf 1892581)) (node (lf 136905775554745) (lf 8559919828922833928200) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 6051207670890045292552) (lf 1138823)) (node (lf 57728185999369) (lf 13422362691) (lf 134151425392676) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 10603528222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 9372062992111659581512) (lf 7852630117) (lf 7852630117))) (node (node (lf 9195012228) (lf 3195173) (lf 5534662810227242549260) (lf 9195012228)) (node (lf 3557187603) (lf 1116982328389730334) (lf 135253084520516) (lf 3557187603)) (node (lf 59928820162629) (lf 131953610063926) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621449416) (lf 16845471756) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 12013707411) (lf 3375445) (lf 8781388847497343172622) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1144014371850010678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610133) (lf 9371909845535072895004) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 1071946881670430756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 3408255) (lf 130851816718356) (lf 1302559)) (node (lf 12953559213) (lf 1144052854756982908) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1117024657037197352) (lf 2056403) (lf 2056403)) (node (lf 66528440148023) (lf 138002668650576) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 2483134469) (lf 1148555360443547838) (lf 7305658325498614562824) (lf 2483134469)) (node (lf 11068316684945203691532) (lf 16912769148) (lf 8560226090190170095654) (lf 11068316684945203691532)) (node (lf 1646665) (lf 12080021544) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 698139315229851656) (lf 1892455) (lf 1892455))) (node (node (lf 24740152582155) (lf 3506479) (lf 7674521151578461880332) (lf 24740152582155)) (node (lf 93089501971846011145191444) (lf 131952334995496) (lf 1062963868517204048) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 136352864600136) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429613) (lf 1071941932995690510) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117108525670533) (lf 3473755) (lf 7674674275065304383502) (lf 117108525670533)) (node (lf 11511308769138242388008) (lf 963880282359513160) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9003002017000365523092) (lf 7379508364282998194206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145169) (lf 1071947981182058534) (lf 16175145169) (lf 16175145169))) (node (node (lf 12886196380) (lf 94568939094032) (lf 91269531746326) (lf 12886196380)) (node (lf 4228243487) (lf 16643981328) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 9371909854331165917228) (lf 16980353237) (lf 16980353237)) (node (lf 136905775440055) (lf 1269848) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7305793433487435923464) (lf 1105927)) (node (lf 8707709974640019669132) (lf 918820090991370268) (lf 8707755016679445807160) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 112161729380396) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 137997836812296) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3408193) (lf 936825694213242892) (lf 112711552966797)) (node (lf 134702859460773) (lf 819750800632234030) (lf 16509747288) (lf 134702859460773)) (node (lf 12322920488879407054862) (lf 138552827412566) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104127590605) (lf 1044920335634071572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777044239291965458) (lf 3244397) (lf 108861181181966) (lf 10256777044239291965458)) (node (lf 516139) (lf 1117004865827602499) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 9150548917749667250206) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305913909) (lf 1071957876786708536) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99517413499013) (lf 116561319460880) (lf 134150485868566) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1116987273641295888) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 8855392017465150701620) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393817) (lf 1130538762373087342) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 11208351879) (lf 3293461) (lf 9076734907762302648328) (lf 11208351879)) (node (lf 12819226767) (lf 783715955963707422) (lf 7674737355146901635140) (lf 12819226767)) (node (lf 128107132035209) (lf 138550143057966) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 747682759690207244) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 86871016292486) (lf 3342663) (lf 6789077437138304417806) (lf 86871016292486)) (node (lf 93696104730989123407855654) (lf 954862087988478004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948557) (lf 7895981168451274506268) (lf 16174948557) (lf 16174948557)) (node (lf 8523735143) (lf 1130531059885998102) (lf 8523735143) (lf 8523735143))) (node (node (lf 237595) (lf 3277175) (lf 6789077440436839301140) (lf 237595)) (node (lf 1400987) (lf 1144030866671910996) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 900825483422728232) (lf 761939) (lf 761939)) (node (lf 136905641205941) (lf 1130538759554515012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005875364007) (lf 10940039198) (lf 891802892078989348) (lf 127005875364007)) (node (lf 1613893) (lf 1135043453861691408) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 9371909865326282195008) (lf 1876131) (lf 1876131)) (node (lf 1121531563521933496) (lf 6051171642093026263048) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1204363) (lf 1139548161054572732) (lf 82472499068936) (lf 1204363)) (node (lf 3154485291) (lf 13691805772) (lf 7674674288259443916838) (lf 3154485291)) (node (lf 6912925767) (lf 100066161770526) (lf 6912925767) (lf 6912925767)) (node (lf 7852564517) (lf 9298276018015710412876) (lf 7852564517) (lf 7852564517))) (node (node (lf 13422895238) (lf 3162407) (lf 639588118806249484) (lf 13422895238)) (node (lf 16308936883) (lf 1144003926154002462) (lf 114362497499206) (lf 16308936883)) (node (lf 100344827939109294114947140) (lf 109964048269376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1130494775464869902) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161436819) (lf 3359063) (lf 7231871352502177021966) (lf 14161436819)) (node (lf 1515577) (lf 918839888039215168) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 900806791724859422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171728) (lf 828753601303609382) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777399822) (lf 3539327) (lf 8560027923010472411158) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 10603446288) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 7896017206044386557996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975031351) (lf 1071971070926241872) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 8707610875103090622472) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 17046986878) (lf 1062940778773020710) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 13690830888) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1130493675550572552) (lf 7047274535) (lf 7047274535))) (node (node (lf 42332338626565) (lf 3359031) (lf 90169349013516) (lf 42332338626565)) (node (lf 101716973740181) (lf 139646432993320) (lf 8707908152260916215888) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 117661435084876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 16845488142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954848892909928580) (lf 3162467) (lf 9002839848374808018958) (lf 954848892909928580)) (node (lf 136902151184565) (lf 1135017070347386952) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106488855) (lf 7084369466302363254814) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 11141341222) (lf 16443662547) (lf 16443662547))) (node (node (lf 352291) (lf 98966985670672) (lf 9076626829067826954262) (lf 352291)) (node (lf 12953575599) (lf 819741997224149008) (lf 12953575599) (lf 12953575599)) (node (lf 16980353181) (lf 9150548926545760272430) (lf 16980353181) (lf 16980353181)) (node (lf 140204310323415) (lf 1130534363923857512) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4764803079) (lf 3227913) (lf 8707745983091911983112) (lf 4764803079)) (node (lf 61026049777679) (lf 1080953531236483100) (lf 108863999754296) (lf 61026049777679)) (node (lf 57730333745161) (lf 136350985551916) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 1071941932593037320) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707914) (lf 3522881) (lf 9395961868) (lf 918828892453707914)) (node (lf 9002857885867424759956) (lf 900815587818102830) (lf 134155988795496) (lf 9002857885867424759956)) (node (lf 7583965261) (lf 139654083887216) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 1130534358286712852) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171532435) (lf 3375473) (lf 9076734911060837531662) (lf 118208171532435)) (node (lf 1564861) (lf 1135019269370642508) (lf 1564861) (lf 1564861)) (node (lf 1108003719927611542) (lf 9372080983420424912926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434528969722038816768052) (lf 1130538758749208632) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1026915284114751620) (lf 131948912074768) (lf 7305658340891777351716) (lf 1026915284114751620)) (node (lf 175926223011896) (lf 1144009971319816208) (lf 175926223011896) (lf 175926223011896)) (node (lf 14899970256) (lf 7379562420672666271798) (lf 14899970256) (lf 14899970256)) (node (lf 66528306077785) (lf 16846323828) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 1098953083654438920) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 864780749256523806) (lf 936856480538820676) (lf 8781505959233624260750)) (node (lf 1044945627757707400) (lf 109963242962996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803303) (lf 1130511268005314572) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 783713206178758790) (lf 3375437) (lf 675618015336906766) (lf 783713206178758790)) (node (lf 105015777091751) (lf 1116991674574110772) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 7822230220953321111580) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 1130538756467507222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269907) (lf 3449251) (lf 8707601874500905631764) (lf 1269907)) (node (lf 1548349) (lf 1135024764781297750) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 1080973869248479272) (lf 680011) (lf 680011)) (node (lf 139104664330421) (lf 108862053744710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1035923583015338118) (lf 11544059948) (lf 114360215797796) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 95667980976156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 7896161336625625464904) (lf 1892515) (lf 1892515)) (node (lf 136905574121656) (lf 639585919782993928) (lf 136905574121656) (lf 136905574121656)))))))
set_option maxRecDepth 524288 in
private def p36342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e0c87651b3838646ca9c1c2af000d46ce9dc855890eb0b9c02b93c6800f001c00086390fca185443a517588ca0fc49e6842f0bde17e42aa854f0bba167c2548491001e105275cc12b05ce041c041808500ba016402b93eb1d724f1c8914eb9a78e447c2328c3c9d6f119c9f34971896a1cd427d495b800a00049c1493f909625c2474ceb91d6e167a43ac67903a64ebc4a5487388ca4f3241fc63500a6105237dc6410012001c30787170d3219e44a4883f127e256c2f6879b0df504ae173805b00ba017c02b91b327ca4fc402d805d00ae4e948d5805d00ae4e9402d810723524fa48d6812b23460f9443a91b10e5e0a3a0c7c93b11d504ae02d805d00b243d402b8107235203e4057801f001e03ec0d593e9235a3ba477383f1010602143f2812b22ea23a48d886570e5e10d4386853b0d3646bc24e93bf271246d4286854d027e063c2cf412b80ba016c02b810723524fa48d687e507e2020c0428515025621cc29d91b10cae10d29fbc1a302d6007c07a53f58e6e0a3a9f8d1a727b7070c0fd412b8a2a0014000812aa70704b49c1856ea79724a49d7c983112d4e7e0d180faa3670b9c9d783f7020e020c042805b00ba017c02c808100ae4f949e893db27d246cc9e590f4a367016c02e827b04e646c48d691ab10eb020c042805b00ba21d48ba88e9234646cc44e919b059e0d028d9c7d30fbe0d1416991b291d3020c042805b00ba1f94439939f113a144c24e919b236646bc0e0804f0c5e093c16c81e290eb18e43098083010a016c02e8009000a000428a88730806468c47288e91086211c4a588750cf204b43e982a706894f961738057278e4f949f853f3864230da9f8c05d00be016489083f701060214040805727974f2c61e53e580ae0b9c9e393eb27c94fbe33c894d27db211c4958570a7d70b9c9f153e988d64f9e32893cca7cb017402c9130a7c7015c0e19392a7c3045c1be53c783464f1a44ec6390c26001c000939f0cf203144a881d1109b213444e53df830202c29eec27104d60df2439c0090002184c31c87e50cf24df4201412b8ade4e244948983018621cc09553dba1f609cc8d353d992ba24aa9ebc0af01ed4f562cf836703294f4e1f8842ea7a343f413991a8a79f4eac23f53cd87e210c29e5c1c327954eee1f893baa7970804329865f08fd4ef600f8174a75f4ef404193aea793134c9e2d391111d203e400880ea77b4ef417380830166016c02e805900ae030406293c4a78f03dc00f816aa6334c6448853c587c62fec61f817b0b7a06549db91b7278709cc88353bd81064ef49d753c18d361c2a9dfc7d90c764dfa9dec083018206bc5fd50f984e643e29ddc65f08614ee632e8200a76f04540b553b5984206c460253b3826e04c401453b18b6a14c29d7c28118654eb632d93ab87e210d29d4c1b3036a2fe29d3c3f10cbe10d29d2c1c30cbe080a9d1c5af09e613029d0c6a70e3d4e7e31c937e92172654485539d92ba21d24abc97512ad4e6e2d784c0a7074e0c4395399873e4e5e4028820a72b260c47253938cbe080248fc995123d4e464298910915f26244574925927a24929c7c85112454e36475893b11354e2e2dd84c4a713002400083ff270f15bc9c2c8e52707260c4945381917a25fc4404835900e20d29bfc0090002184c200867926fb23944c1894aa6f705f40c080f6a6f31d541c68812a6ef4d9438f5375917a25fc4c553738caa1c2a9b8c64f0d191a5e31287850bf61a3234ac6950bde1a5a9b7c5fb0c021c2a9b6c5ef0be21c2a9b5c885131d4da632a87c8a6b71bbc9ad93678e424d964c9899512bd4d8e09d840f0a714d8699986b3131a4d7e38f896390a6258a999c38f26654d769808984a6b7200c2e486ef104d4d2e1c5934aa6b30c749abc37104fd4d560e281c706f9215e2bc887109ae215c48953538c4a1a5a97dc8030dde4bea9a8c89f1302238a9a7c80507461b74411532790024c9a9a6c00f01ed4d2e40085ab0eaa204a9a4c3a926514d1e072934590a621b4086534391ae21fe4c4887ea68321641eb486f91ba043442ac85510dd22ee4c488baa67f0fcc1fa859ea67b0e442d592f0a67703540eb8256a673048c3a58532a66f0fc432b807d08614cd6359823ca66716ac3598814a6630a6c996532f81d6172c984532d84460e6c1be52fd82ee16ac0c3498790020cbc3aa83d71022216698588d6909f20041c886b30e3e257c4b08859109e242c4c388150aea4bf2995c32f18fd2f060778bc0a6530a5417c53278b56204a992c631082d4c8e44a87119302227a387c70f0bf21c42990c0eb260903ee07d801701f94c7e4cf931d87ae237e42b88de9173215c45c531b907e24fc2f65315a62a20b298cc96513354c5e1339315933622d64b288b4a627099c4af88b3932a22ca988c11500514c3e2808532a61b1c7c40a8961261726244c3530590064c12984c179075a0f6c0cf930791aa22264ca8888a60b172c0bc86ef077620b40cf9303933a224649e8890a60326544c952ff9326266c42c8853130a244440a92fd8af2135a97dc3af0b9220b497cc3db25ef264c4ca88d4a5eb0eac979c38502ee0f6c06088dd0312221642a8884a5e305dc060818917e304345ebc87f131221aa1efc3df1b6a030c5eb43df8182031c5f843dd87be0d2c1ee52ef8de61c82976c48b097d4bae35283770b3d) (ReplayFast.packedGroup 6 0x1bbca09c4e7109d504605380d8a81f1cf43c2540d878a0c4aa05c11502d9502627380ed0de6457298ac26710064c52a03c8d312a15016163813c83a306ec01b823503a1500e08a8142a80304e416f53ff814e03d29fec0a701b91f3e39e87888f971f2c2fd87ce8407070c32e8202a7f70fbc2d685af08314b0e35892c2a7f3267c468c35d11c22342460c97f11814fde3e487c70622156a9f8c18102f6036a9f7c5030e9125b6478898312d94fae05380f6a7cb07141128028a7c70bb40f853d78036182a9eac3e900d6108a9e8c89912df25744b753c785360df29e1c1c30cb2182a9dfc71110b52fd61b2859e97cf2fd45f3875317c52fd63aa875717e9225e44b93a5930621729cfc71112914e26477898110b5264e4c98995122d0b5e00c82d6a7073d6c1578ee0a6ff146c4c5891b92fe246a3a1c60b10121d0c2cf5353837600dc30a81d4a61b193434751b583764e340ea497d87560f5a3f4c98b0fd22146428897ca3670e1c408440187ce10028d8c037007e42a28d7c98111dd46ae2c5859d098146a61768d70a34f06ec0e84811900220428d2c06f013145d65d98ba902a62e7a8afc801071a20428a2c809228945461f38613089e10028a3c24706f9451639f859ea2870abc30a803b03a544ce30984530cf144be19a88c3913e2604461512d8efe207a071c5d9079e20e206fc0df001e038a894c5b5080e1302892c8070baa1f0c41b511f82f20edc077819ea2230f0c40387a9106d078e1d581e2a1f31dec3b4860a904f200c3c98826a1df0e4435c88149043201c1e185d1106e19541cc85b110421a6c0a344a78ba23ae2251c4a30af2129a876c5a70d624c3275cc807078620e22a4c549271e2232754c5bb1041051e402881f10421cf4315860a82830504008814681430704022863305a2078204fc0a1001a027a67dc06f013d21de028841290872174420c00b1086210221ac07d0869212e40387a9106e16343a4443587e2155c32d843490770f3443a45298c4e1042291c61503a1020e0e183010401001e003805b0106017c8e2430d879220d20fdc84b10ed020e02e8083000e016c8db40858e5e1c3a041c65f0386015c0ff800700b601649e14007820e017402f805900ae001c041914b010a48ba058c5230a52167a041c0070106017402f92348107001c02f805900ae070c75c808322a609d432c81fe8107020c003805f00b23ae40588301062244d48aa87dd2299020e37581c30106015c41d81ff03f619741868c350df220d4625483b8dd6017c00380591d723aa4041827101620c041888cfb0e6e31143778c4b0ba220ea67dc08319f502c6058808318713ae602b80858346021207ec1c30ca607fa042c27301f9001e083805d000e021491d489d834605b416bc01f01ed04ae2d981b6810b001c02e805900ae3ae4042812b05ae449c89287d30fb21f943ef912f223a44b432d873d060a1f32095c7d30aae449489787d90fae449c896873708d64d4a042c00700b2017475c805721da0b5c8938e9d1d3e0fc4041808522ea10d488f85ef0bf218dc32b937f2256124c24e889d225204ac88450ed9d72017402c80070aae44bc892853b1d3a3a7c041808500ae4fa48ba9127223e18ec30993ee9d73001c02e805703464dec07b93d7003e05b42aa854f1e8217742cf4ead85460df224ac5b509850c1e3bc87fa85af0fc42358651086509ae14d8314800f015c0e1865f000e07fa0f1c38707b5001e083849500b209cc75693e3060e0c34755826b06fa02140418c3d04ea4574188915f060244dc32f81c300ae45643ee8c47000e1a2c75c400780b2456489b808122b6120c3fd81e32222001c9c182a721de0454028852d0285078e318805304960b5c0f148c5a75e2312495c9811291211e423892b0add3ae662283f1086a1554377887518951bee0e181fe892b125437d8083010a01649f18301062230f423584652266451c8a287e519f71ff4623491182f64f5224ac65f07e2015c24a843490a70f7c68880c519f512562ab85550cbe070c02b93cd03fe041c041805b00be016413a827110ea3ae40b38c17189605e42e5819b111e214c48884d909a61bbc24a8c4509ea30fa75cc1c300ae0802463c38325f521d6403883a8df709cc9cf442f92ba231a095c735049e1b8a058c2e7020e016c02e805f00b2015c09580b1085e43ec8d3827327b510be173805b00ba016402b842f23524f449d2442f87e20b9c02d805d00b2015c43a91a51dce43d47748465085e17749e685ef0cae196c8d891b512e246bc37d80fd01f206ac00780af21d91bee02e805b00ae4fa48d68083010a096437d87d9235521d602d805900ae197c9d2887321f102c6173810700ba017c02c80571d7202c48a5922f04e64fda058ceb90162017402f805910ea4482876c417034f14042cf40b185ce015c0e181fb1d7204ac059805f00b221d48a1805900be09d413882e70106015c0588173034e3aa40e182e70402310c32e915510761e7c62540b1810a020c12c805900be09d48a982711d52070c17380570bb602c489a83e5068e30f410087d308e219748a7915510761bec62591510dde1cd462240b180b2017c13a915304d60fbc75381c30106021402b914d2366165408e80b1005243b48a78471187946ce02b85db236543b6041808500be01640298051221e)) (q (ReplayFast.packedGroup 6 0x20b2470c45329d1224e4708892910f2384443487191c221c2469c93d120d21964698864909324ec424492d927624b247ac93b11e924164b2890491fb259447e48a992ca22a2436c96510d923ee4bf88fa917b25fc45e48cb9312232a422c989108924064c48900919b265446648bf932a22fa499c95d12ed24564ba891490cf260c433483d930220f22f6c9450bd924c64a185ec8b0324e42c048cf926e1602466c9310b01232e499858086bb233c1ae48ab919a0d72422c8cb06b90886455822080172114005483d907a002a424c849001553ee32b842ca9f301bca4b546180d651823a0c4490e8150be1f8942ea7df20249f741d18c360742a12c5d1284946c601d91b09d532014754511f8b96447a8a1c213228521de1f788768a530fbc294408380f6020a090c17f02411d264048748845b07141164833900e20ca41bc807106d20e6403883883fb070c0fe449187e612420cac17b032907860e081e083bb07040ee41df8382077a209c3ef082510661f784188d4b202c352481f900a207a40ec8051039206e402881a88670fc421942a5838e0a92285c3f50a15076e0e081da835b05f40d64823900a208a993c393264d10561f7841488230fbc20853b980f64ee22abc65b0aad517e03d945e815b0714056548780ee521a892c3c92249038e40380e2907f0fbc41f534f8b764d3a032c06500d64422a7bc4b7082953d62808558a9e71c5438554d388a6534aa66c73d0fa107c631f81bd299a07c2a78d44b270b4e142b954358e2e19caa18c067037a522ca189434a88b114ca2254ef8cb64f32a76c073013153ae03993cca9d300f4a2254e7831a04f4a72c01f01b1538e32b93cc925701c404b489f8c7a227c495941aa90318b4a4054e1851e4cb414854df80de025a998c3c5266151b6153814291df01c4a3848a791a6229a34fc20d0d3d227e0de83e9113e23bc0f8946d0845537602191a4a9b7123426142fb85f60df2a6cc06d012e003c07c54d7a73e19daa6ac3ef0e7a511c38387d0a9a700f4899937d28895346038809ca99f08343ed8095299b4e7c33c53b983860c449dc489d80de22729a6d34d012d080642088f083ff070c10081ff05f64f72a38c1c328e124664c48918a88b0f9c3099444a99700cc04854c9a6860f5249ac3e91269505e12982908a5714aca0b54c7837a097c0f7440387ce100aa48c1bd03e11a7e0de863f292102b634f80aca98b18443ef941aa727070c9c954c3805e024249ac53f0845248e2a28581124625fc49a539386024e4aa60c079275551c632e9470a97f01fc9d354bda6fa506aa03d40710c915362a9854c928f229c2f688d3128d155e1f8807d0aae10caa5dc5b50a6552e63968690a96f0f4c0db495593062552a5ac61d0a321d7a897c20b05da44bc04a54b3834605b2464c99511920d72a58c3e5052151ce3289472a95f044ca56c515007a04b2a55c5170add52a61cd82e2a94f1cf43e354a5850206daa51c6010e195286021809888630fc4328846f0861451e0e193928a731e948a388a68a6b14d42c28538882f0fbc20b549f8be21c32a4ec64f0d1d526e2ca858f0ab152660218096a92f010404b549580820262a49c03d0a2a044c201815911c621e64c08878a77b4ef407a549185d607c2a40c3ef009a5202a47c26d06f90afe16582bf06f902560de809491cb239428a8983125215caa46c6990d79522e0898158a91306340db548784e603f2a42c5fd0bfe00a2a3cc6230ca651e2a2ad45511e9520e00f801101b1520625e8414a8e7189ca39454d8a9a167aa3fc25901f106ae0d580f6815b09b412380ad045951f63d4860a8e83017ca2e430f8e820df2184c309061e0df2a3dc4670d21451e46989789283260c4a085ec90331b7c3718819228d51e6399868e927f070c10048eb927e23aaa3bc65108ce189c3495475814e03e2070c01f01c14f8e0de805d012b19249f140938d361b8a000c09300020252a39c4670d1951c61818200a8df1a6c386546d8a7651ae1738170a7831c949e0546990fe222aa33c22b06f94e969d288e48f4f064c0a247a38f4e179c3d154658066512aa31c1bd0c920bcc0f85461837a192c0f8545f8ca6020aa2ec3e90c8e14f4211545b84ea03f24a8c951114d5166128824506f9515e3e587cd0caa129aa2ac93b1149514e2c784bea8a3094c25e80dca89f19543e886010e2551368d78948a8970f9c30e8513080515863e487070c15157e2af858d0ac14eee03f93baa89314042ae54478e7a18c430554458a2a100a992c3ef2649510e179943a92a3234c4a88674a8830f940db4863a836017c4a78091063724ec431431986320da418d543f8c4a1fcc34951438376450aa1ec783053e1ba2a1dc1bd286950e6008800d02d550de006816ca86b18fc03381f0a8671cf43f787cc885b0fc42165431914621ee4ae887aa85f01e421842e58f621ecc0b742e185ca0d84170539380fe4e4aa16c4710c4e1a326d0c38707020e0c6d041738082025c00b80dc82df05cc00c816ea8570cb43c654298382012c0ed542786460cb4646478d990e0ccc63e4787822a04f2374c78d0be61e1a372c6e90be21b92a12c36706be20e2a11c4f3098f16bc26354219002169c06290ef0d7208f4a0fc98d11632594458541d89ce1384660541b8c7a19e2a0cc21f04cd505e292859ea82b) (q (ReplayFast.packedGroup 6 0x2672469c8d3131d56ee31981dcab73241425255b782921e3c18b55b58c520772ad9c07d27a556c6436888ea7130174224864b01224e2421153878a2a00f49c38402ab5f2e940778b9eab5b18a4ad5c04503bd4d862379360a8f7189ca3d48c5aae20ac4462531180ea4c42ad4c1190051569e32581ee822f045c15246a38d460df29dec1a300ea4ef2a59c075296500060008090ab4b0f3c2ec8836ab47174441b4175834605d2a8ac5192a2909f603b827ca94717eca5155a18096077aacfc8d507b5563631a958cab3b0c6c0475579809e55e2a36c62128d91e9e02487a685b3013c31982d903c1566e4908544ab33013420955978c6a014c20c559591ae0f62351c6a30459564e139828aab23045416781428003001c000558f85a20782ac6c053082d562e9be8400ab1312a42cf558784e651d2ac2c25f29d1560e2328982ab03189c2388982aa030144a804983809a260aabfc4a52afb241446755658c4e5592abdc18d282155e63149577859e078275bc07f1d6d55c61589570aaeb01f49f355738c421002164c651059155c630f81d2aadf1cdc2388690aadb122c352556b8ca21a42ab4c29b062d23164628334aacf191402e810504be023c9df81ee859311aca1741ff859207fc2f781e103be0af412193dd06fa0bfc9ed42c984960b240ed556588ce1052ab1c65f0df555869c4808caabf126461f555d88024df433b555b80ce0baca4855598c660782a9fd53f1295555e2c1855caaab17bc9e6409d808a0272aa9c62903bd23b6476884d03a5554628a8402aa9f0114a6f4337918a0cdaaa6c621234e4e34201554b8c6a07829fcd3f91051552639b8690aa8f18d40ef5545849a077a218c0730861550e49a853f108f211c47942018226028c01a83e9040224d2a57c03d07ce044c00594aeaa8301cc9f3553fa75e074aa9ec045012d54ee1178290aa73007c0a1553784f651d2a36c03f0806074c286946ca9d318fc10781eea8ff017410794c2a8d71c44a3f9461003e51aaa3fc64b00d61c44a3f81eea97b184ca5e94c484fb09f49bc53b5a9d253128fdc3c7062d443e4a5939509c24542032c06500e247ec9da93a7221d4ed6032807123fe4e749da493580d224d2a9ac1b1185954ce3b1860aaa6314fc8ce48ab916222aaa94c29b05b5549e23c8047125553e632e86faa3f7019403891ff2a0a47eaa02c22b0c1547ee9d391faa42715043d2520b8ef21ddc20c51f78a5a10628f9c6a3015302a41165117a6fa19ca889c655280944363bc852e8e4b193431187250d1d43ce311868e80cb019488d50eb836e04ac0ca43ff8a7e466a032c06523fe132ca93809e80cb019426591fe80cb47fc03283ff23ee01cc8f943ffa3fe47f403983fe8ae3125c8a843ff899a482c9d587d90cb6195c9094065813e10dc8ff911708de11d4a9491092226443c88680650c960ffc879853f084623cc9ec84370ae1426628a856e87ff192c03794f929be4264008802b008612640b890eb05ce14541ff88e30e2207cc12c93b50c9a1cb4386946f051e0a2c35183e304ad45ee28a917aaa5347fc2659528aa5f1cb4986552d84a605caa95c6250c9e1fb43475529813e445ca93c46f23f954962d785deaa470f241be5117a22e446aa90d36f0fa1546e2d8881aa22f445ca8d51818c1e1c743395117a3ca027c2348073086e47fc8c09115221a18fc3099497213253149ca894b0ce61c6c88b92058cae4eaa34fc0670d3d460603991ff230247ce26693ab0cae48128c0c09f086e47fc8f98073293201cc266920b2756195c4729180a3e7027c23491f323fd239647288e0a3e701cc8f9551f8b5a14c241ec14d1079546ea8d91feaa3b16bc25f551b899647f2905c4cd2756195c90555198c261f940f851f3899a4eac32b91f2824304cc09055178c221f8433c54c580725312a8ac61d0805544e1af831caa23011ca87c6270829543632787f10d25542e02394ecaa13193c3f694a6aa0f14c42ca84c0aa0b01c49ce5503922a239a33ec8930b0119ee33e85e10cf547ee26684cb23f554062969324a9ff01cc9e9536180e64d82a7ec5d9035953de24693de9e233c3c788859ea6b30f149ac54e9a6fa5352a73d4d50c2600f44a59395080553563098676a99f5154a3054c589324542a23c7ff0e7a1ff2a15c62d082950869da910f099a47eaa02d36f0f8d4fde17387d0a76b132c2649116a73b09d49bcc6590df5002e9ce800aa6c7197c21953618ca210ca40cc62b10314bfe40092fe8ac319542b053498cba4fda99ac65529a9218e2258862a1db2004876533390024d82978c38f25e14bae02494e6a25f18fca67512d80ba44ba877c3912841265640592ea93130e4499a498387de53da4c0c06d012d25fe22394c492ef1934a5c497587de511a4b2c3d32855257608b94048a4706ec2914945900243ba4a1c8052259208641084a6904f1714413493da7524ed249dc5b526c5061e0bb8186833305e40cc419f82f2067a40bc801102d07560dd81d483a706ec0e9418982ee06220c5c177031506160bb818487fb0f9c1fe43ff87ce0ffa202c3e7080924e61909348834305e40d0419d82f206720cdc179033507ce0de81f288470fa421141ef837a07ba414c803105120be401882e9057200c415493790024cca483c80126f1204e4008812902b200440a482d9006) (ReplayFast.packedGroup 6 0x2041b68313029e3c4c7728ec51e0a392428a82eb1925053e2cc858b0a6205ec0be81bb040a3b9c7648f231cee0abc79685151b8a2f8c67f8d39029e02d4a574061adea5bfc022806103f707ec7a88f15040a3cc20fdc1fb0426083478241fb9e12082478f406180820114023802b03f63a2c7758ecd1e9a0034a828f570c72011c7a1802b288a114c47191af10f224d47a39563228e4e9c13982e70a763a84030948a9d170034022808104263b947628e490c263c4c3f28453270e14ec29f93a71e1d07ee1b2837305b63bd476b8f511e2a3a2c08982af1ed6188476b817b0b1616642988fa9295a14540fd8be319fe226c06081d4adff5bd4b7ed6fd1ea25be478a820512563cc2b7ed6f52df25bf4109820912563c7ab7ecf09041a24ac78256fb8b26166404f846d0ab152763f8949cadf30114b2056f78e66188cab556f582f605f4a2056f38caa1c32b20c24f2c815bc62cc858b0a62164c0a4855b1e5a3c9c7918ec92ddf14fc28a8cc8addb1f74423558f8c66563ab75c6292a914c8e99191a6add309fc14556e782fe06040e1807f00515b9613d80faadc716740bd858b0302037c06c804d097d03fe13980feadc3081c0475471a8be194c2c9859900fe51c4b6fc55d27555b762e6819eadb7183c107867681ff06040be807701fd58262d5839310293aae98383d89d0701fcab14e6b87aa22c446d4bbd8b5658221efc3df177938be7358e2f0202040c7284e2f9c5e04147414e6b9c6639ac0838eaa9d4f16742c9858b0b323aac47484c91d4d5b660bd96d782fa06da096c88713222052005c00b02595b2634d865906da0dcc31196c90e4a4f0c3d68316adab188c34856d38a7e4e225eccbd901da34ba5ecc0e918e12f065e08bd8ad6318b402384732d615b460758e6aad9f3dc4b668f572a2a5a647e856cd9e2e3d5cabc8edcad971d8c3a456c98386188c1b985990d361c9430587f30fe21d22b63c6ef11d15a7e1b283732b6a5a7c02782dead8b0d941b986530d1e56d4b4f893f0ee6013c19d82dead8700c40168e74ad83193438556bf8ab205b418b40938c5a024ab5ec6010dcd5aee41b870aad7301443c34093896a024a000c02d00015ade02f8422ad6b18b4b5856b38c761f6433c56b1896a1052b57c05f2d5b084404856ab84160242a42c17f03025212ab0d5610e815aa62fc86e6ad4f14f49c456a5820e0232b51d1b508014e9624e845708013c3620093a5011d39267248053008e38f2724ce49008a3c32180c30128715a8602d948aad3f05fc0c081df038217d4014569d875a0f624a1c5b7073e250a423c53d108e5172b4dc13906815a6616881dcad2f031c0c456958d821b3430556938c5a18ac29756918bae1ee40b3855cad1f0e942df966b272e1d8cb41568d87b2230446c568b90161a842cf568982761de429a568782be0594014568587de0fcc25f56838d961afc30556818ed61df43055315843e03b498a567f8bf617bc3c4567d890611ec32893aaa62b0ee437c9314acf7022408856798c62540420b967781a60652120c5950b1e157211dc241069e08eab3ac38f01820622940d28120e610fc94d40938e4e024ab39c451089e4222b38d28320c61174947566f8b721dc4b35566d8d3a1242b35c3a5103d59a69809616ac5716fcb155209870658ba8f1d02b2412083c8f15667879a59963d885d5106d598e27f88ccacc31c14b2d565f89be5892b2ec5d12cb70f3441c5659a616571ab2bc6f904cd0f5e1eb9655a5ee20aab29c7550eae3812b28c5b1272d4c5e37c9317105d593e32e81fcac9b087c877564b818a439297fc5cd077603ac27392feac930e649cb56478b0a157296ec66d25b959162ab93630629590e1dd85cd10594bfe37792ff2be5590631781de9173099c45c84d6abd7048caf5563f8b4e2052b1ec745022d58deb1b8266ac7718bc0ee56398f6620dab1bc891116d58d60f38260ac671bc441456319166099ab17c21f047958b635c85a7102d58ae1d29396928b169c4a244a5890e1292b14c773103d589e3158092ac4b0ebc37796238b924ddab10c6eb10591b3e0fa940c8d871b3c361860aac3f0ebcaf8c5c52be158761d7882aac371be48b855f38b9257cab0cc38d0eb2204aaefd5df12c1264e27f85670f26147c4c9882aabeb16c41d185d107924e5c41b88390d8e57d2af0c3a32bc1585e2e583bb2be5585619683d6ac271214466561185360b7ab07c58f098558363168416ac174d04409560987ae581e42c8814ac0b16542615603874658062d8881eabff234c24f55fd890e127a0d0c3b30b8e054c3cb81a105f22236460888cabc316c4af055fb8c621052afcc65903f957de4a088f0abeb19540a3491d910e2472af9c6ef105957c63c9882aabdf19b439155ed8a02156aaf5c74b05bd57a60f382f6abcf121c26b55e582460b82af1c7530eaa3732af0c6d3272d4dde9bb882cabbf240425255dda78a135aa90c6552a41576e1dd882b2bb34c0c0cf55d78caa1f1aaeac65b0859574e98c84d0aba31be441655cf8b96054c20e93c903414dd69ba82baab9b20b498c84d6ab97168c3a98812ab9315f425255c38b92570aae3c753264d346635c8d18ab8b1e7c41555c3876a1e54415423f855a08faabed57d093d56f6ade84a0ab834db4adfc64d0d2122e645c8912ab7b24144414925924a)))) (q (q (ReplayFast.packedGroup 6 0x54527aec3912c59261e1c389869c9318c47244f5180a6551a7a6c3992ca13d2e2df966a9e8f11d4a884f4380fe4d8a5fac805096a12a45fa93969e6f0eec44493010b9a3c8c0ce878f02921572798c5a92d2d3cb62d483d926865a5a793c13703293c8e1dd882a9e3f0e4c2d5887f2616061caf593269e2f1714ae24f158f5a1edcb4a4f138ba20f2441b4f118b5e13dc2ef4f0f87060f52784c4110b7a59e277ac5a52ce93ac62d48eb09de704e4777c7790a653a2638280e29d0f3a24743859e8a9315240ce4eeb864e0f7201ac19f2b62043a005c0a3006a002a3b9c77310393b9e1c395ca9dbb16ac0c44ed78786327a769c53d21fd3b36276810c9d8b1b747544eb181860622757c3cd0e0a20d2753c5cb106e20cc1d386eb2bba067a750c7af28f93a761e794fc9d230d6c1d48e9107a93a6e1d4821f07aa0d74748c2e904c112ee25784bb0b3d1e9e01986130c7a0244431885d10b64e548d784030ace5ada1a9c1a9079a03ea1a8c35306a2233a0c9c0310c2a218a070c049032603843d34e8b80ba53a273dc61328ca1f7c88b4e7788da525272fd395275e51b2724c05123ed391630794349c8311d4aa04e3d807e18842014e37841a5462719c93528aa556a6e2c69b0cae1c2a69cc2b503a5324e00693cc97c7535c0f74af985d607c2548c771103d053e7e68049029d23a631088e891db188401f88ec91d300fc47448edaa2a0ad447649db807e18848d348eb803a4f5a474c401271a469a393c4712d690dce5d3812917390c06309840084031194b5a41fd88ca026a07fc69b0cae1c9c386409b896a20fa030c04b013500ae7e68201192603fc4ed806100561bac07f824f2c820034399837706da4decb74406181fe1ccc31180610c9e527434781810fda59040278af880571ccc2c9836d00561a6c32696ba805703fc64986231e6e2a447d78fd5040e082cb20824f19fe3d5cb66802b03ba3dc4b4c82a708aa3f44b67873b0fae23aa07fcc930b3a162c0fd830103fa0dcc07f83f100fe119c23596e728e23d5c1088f17009613045f1437383fa0c0431187330ca61a3c649878f293a1fb469c9641049e0034b4f40ff860207f47c4806103f638cc7d7859d01fe162c2c9859911d210dc64983732d8637120fec653273a09d400e807b2d9207f26e2c0591d223f54080956086e7188c39986530d1e07ec21b80ff0b3a164c2c585992c82093c0278cff001a0774a2d893f067623a47d78f891faa3b747b88f5700b21454b7643018c461ccc329868f03f605fc2c9836d06e616640be83012c82093c0258cff001a077449f8be3067646acb4f846b0fda5afa180c6230e66194c34780ff19260c04a4e8dc500fe451c3dc93aa9b8b16742c9858b0b323712180cf1b0b26194c649859902fa084471b83f100fe4eacb73855d06023d8271bcf9101fe133c75e4e3382f6094c0a780df009a12e423d4dc59b8a084474d84cf1e21371675084cf1e8d34e678b8fd5042252747ab4cff80a65902649c0611ccd2be6030836506e6060416f824f2b6908061008fcc84ab25bc3af4201adea0184649825504022be212ace4504aa3962649c06110f20724b20824f009e00349ce8c930e6a564c67f8e491c66391471b8e5f1cb2395430987e508a64e1c29d84cf274e393267fcfc5042e3d82649c879001a4e7407f8c9290f321e472c8e41041a3912649cc931a7233fc7a582171f3134e67ab82171f7933fe2668eb1042e3a82649ce511c66133472f4be3849e18bc39996c50dc906065f18e3d1c820814722414f82f606040a74a919e6e081c78b49db9e36081c79f4977952225dc72c48eb91d652d243cc87913b52f8e5f1821104163c125f1cf1f040e3c2257ccf51042a3c22100c21704012a465488f31040e3c52548c20f042a3c124edcf51041e3c7a4bbce41041238f243cc21704163cc212ac213042e38f2100ce5904223c520fdc7330ca65b520a7c25301b1026e317825503bd018604d806100de5bd40bf85930b1605f40b696f90bbe5bec9dc81fa80c35bd403080432dfa026e2c9858b10f2027a030c061029e5bd40bf85930b320604100809b08ee11d4237855b12ee070c038802915f2276c2cc858b0a625bd47608ef31dde14541b2837315212be62cc858b0a625bd41b283731da63dfc7b2851515235be45f182db055e2be24edc9db2a0a521c7d784cf1d5d276e0c0817f00e2070c014817d0a7e276c5489505290e03ac7534be3adf2521c03249778b2616642ad96f506da0dcc1898be32de20bac1028977192614fc64a4c938b3a164c2c585992df23c424bbd6f91e25026eb7a814f0402188ca68809b00da01cc6498e9d1e4e25dc2678f369927081431196f912ee3c3c74d84cf1e2d2f8e77382052df23b92100cbe329a2080478f4be39e9a3b3477585930b16166423a846f0a623d0c2ad96ef1e8d08067758067037a3d3476685930b32026c03680731d42156c7a3853f0c962f8cb5894811e9639ec220820097c73d34766858b0b3214c47a18515087637fa0a7d6f50b16166402387330a622f8c0a78eeb1d9a3d0c78f8f4d00ce145464996f72daa1a547a3864f0fa610ec4238f5c9927010473d80471e8616742c5847709823d2c24c8cbc97c71ccc31185930b16194c348887988ee177a0a7c5990b16011c298804106ca0dccb7a804505b6) (ReplayFast.packedGroup 6 0xee407686f90b92138424388b8a83f0e4411e941f102d500614d9400aac30a6cab057e786ba5b22bf2c2dd06fa072410e823886bb22441ae57e385ba18bcb8553178b924c5abf0c99d105d5f7eb78837cafbb5c8411e5717ae2e220abedc3af07b55d9e1d89301117e5d9c46457d9843e08dabebc68b0ffd4ffe9ff800d28215f5642c9326acaf0ee40769656afa716d425f57d18bae059c0d657cf8cb61f22bcac3b7111222cc0cf82670b825e52be6c4e125e1210e4218090ae4b5c94a8857afae4208dabd2c8872f5d40ce06097a4a04340cc810821320795f2e2cb85890a615f2644188b10475562e24e958aaf8f21f4be2c3b911125b229fcc64d27f15f0e27080ed021915263cb84ff0b8e1522ba4c3852e9157362e495ccaf830ecc01a5755900a569407185d90caa5d52b19c3b12c655efe1698194af7b194c34757bb87263ac2bdcc39325f95ede33f87fcaf6b141c3d587670e915d0e1dd85cd2e86590a9afc6a726bd5ece21e9064af630a6c18956ab80de5aaabb9c3932ee55e5e0599796ae7b0e4c2d5973caf5f264440b53f98c9e21d2174c2e927f15eb643f8edcaeeb5dd482255198b7254627fdcff71ff6084c80057ab9d7a399c0808e94aec75d8c86457a98c9e1f22bd3c50b0b3d5e9676e8bd702115e8e2e383bb1e2e054cba157a1876e1bc2bcfd26d2f3b5e64106820b21115e6e161837ca7f30ec4176825b27f15e66915904504224792bcbc8851db95e563758838af2701bc0b8487190e225a2bc8d5f92c9e20d2bc7c1670abd5e36038893eaf1710dc33c46f18de25b249819642af131eccad257878a2e204abc2d56313215e0e289924eaf03052474e577fa872537abbec3cb26595dee3dc8167062d5de61c383af2eef0f6c46a93012ba157ae2dc95eaaeeb40c41049088aecb0a6cb9b933110125d92bb9d2fd264e5bfe09196feaed3048cbb45771a7a21d7abb7c38710255db63e18874aed722c4447576981660612b19c7952c655d9e17b8828aecb0a6c99883c5101653a2bb1c10120a95d86384883aaebf1a9c11e575d89ce5d6eb1f80eb268959ee275967aaeb303ac9785715ae2a3ac2babd4691d615d5699f8146acd70a4cb35575381862fc2ba8c4e702195d3e1b58256ae9b1b44754574b870a3ac2ba4c5a503115d1e375878f2c3157462e495d0ae8b0eb4b1f5743a6060672adbcf232b6e0672ba0c5850b2a1312b9fc1c72e0d5cf640a936b1db95cee2c1960eae73202c113837cae6f0e6c0ec877705b90bc60bc888911660bc446456c98b9a5b22b7dd6fb021d5c0606b9700ae6b235c1ed573383b21ddc1705345a68a223ab98c4e52e5f1074269571d917e22cc0f383272e395cb6059849485ef0d6c12e82f6ae570edc0cf572982fe0a7499657278b560e4cb928186ae1b03ccb865677a4764724175926291a7251446995b4826b04d4b3b559381d20edcac95725a6d64c9ab91d2092e4322c4441571f89ea1b5439c571dabd20d6c130571b8f060b7ab8cc21f2c625442097c12f026a00a2b8bc90509495c569a183daaca316d4b285713a60e0f6aa00c39d28015c46983819eab6b169c35c95b4a93f17bca4f540588125a7a1bbc37106c60ddca02570f81ee09fab86c0f100511d2614f8748ae170b7416f804f03bd5c2600a8096ae0f0a7401457058eee1fdab81c39b265a4d5414f860aaa8f16d420395470a5d58de88f83b72c6d58c6b18887c85e309841788198825b0e442d5812d2a215c062de8194adff1d2c17155cf8f82573ab7ed69f001a011c9d58480adf7215446e56f18916123411656ef845209fab71c58b0b3a5b8c26156e9809a120aa02d355280a0df2aa9c04b2aa55b9e03c847eadb701dc49f56cfa6860f72b66c29f06f95b26074819ead8b054c0cc56c38be617bc3e656bf86fa4d54113860aad77537c18e56b5886a120423c804729bd5abe0268418ad5701b474e569f890611e403993aaad3301c49ed5697aade1c7ab3cc41b08f1098e1ad8262acd7052417c5651880e12fab1fc0eb0b96067ab16d5a52de6038ab0cc5d9079e21d2af5c1390329576e384860a857b0af412b55cf8f7a182aae2c0ed09c2043aadac0c5094b138425254ad8d7252b2ad8c2272ad9569e1d49340ab27171c0cf558789ce1c7aac2c0eb261155ce383956caadf1bac07150ef870e2514877899106ae558e46f83daaac30f1c1be5551844e1a92aa2c04b2a8955360a985c70339551e2ca84beaa330e6c09c80d703295456358963eaa2316acb3a54fd926e16ac9b59674a9d3182ca5781f70629535e1b88256a97b0b0c12b54b584ae088c14754af8f5a1edc30554ad818a08f2a3fc081022151f6133947b916623528fdc29b23f51bfe37f87030c1551c61d995ce97eb16ec5fa47a7887a1e9a73dc45f1cf538ce3258e32a8db18fcb6d545b80ba5aaaa2ac4492d5d514622194bca76b113c9da48e588a6239271bc4531c6d3c263188f089de716e47794e458c72391269cc61f1a714c562e49314a88b1734aed543588be51fa9ebc6272add4e9e02e9584a6c700fcaa651f7807a5542110c04d28a106fe0df8220a22f0e3c7984f238b9a3c8a78bc3b51e2d1dce1cf87729dbb0e4c76e50ff80ee561a73bc0731ced3f5601f95729fa301acad34fbd8c665a627d7c5a32c313dc6328947a9ed71154a324f65807a)) (q (ReplayFast.packedGroup 6 0x63a61d793409e5b0e3c79658e7873e5a0441158e5827e6042b5ec5f32d79218e3f08862853b1054009860a82430a7409055ab8c5e56aab54c5ef2d51638e1d683daad7f0e6cb5f58e190fe445ac6fd299256a112c83856af8c5a104269fc62d2d5d34761b4835f05c5346e68e8d3f1a420ca468d4da9893a36a2bcfc07301395c461d69710aa47201c14d9522af3b30e4623832918754086bcf979d31be082410a9020b1bf408c10791dab1bb6374c6f8209042a40eac6fd029041e4782c6ed20120f6081c91e58db86e20d8c17158d987060e1c5685707873a05ec9aa970706f95e1642c83dca83f17ec2f78782a6830e1cbc2976e9a931ae4a0f4d439dce0e1c9a04d3f86660c9c6a14d1d9a3a35241958d3eabd30ec4af4571b85be1cf4bf6971aadf75bec1ee583fb0a251a4aa6425b876e05e412d47658eca60fac6bd11726865fc298fc3af263e57c2bfec3cf2ff961962db9864af93031c35a97c9222d3cc606386b51e61046e0be811b0359589e7a596272c5563567a8963b2852131ac39c58b30e600aac69c5b721f2207a17ac7572701096e44488bf1192066412d82f4902b4d7440a58a78e96629ac68ceab2c7d4c261c39308b19f1c243e658cd9d164efca1a58cb8c661e1244bc897234d63268b4916d0fca450207ad89901ea182a08dc11b06f91a8e00f82a10d455ffe1e7817b100e0e94bff430b879e5e24b32817082370c2c08d5763aec6450249cc3a912714d36036934cafa3003cbe8585d801e003407b40f591d6008c07a4ffb9ff6085cc2e513ba21644ec10a8ffab18f1b643b7881cb18b56ecb1d881aaffb05f440393552ff9630e2ea965a911b0ecc19182951119046e08d98c18e8a0a92c5fc3b3111962a62e480ed31515f360f3832b04c7098caf457018c561e2a155c1772f9a0aac0c54f2787425c022dcc5b90742034479358bd841241ca0abc3b502ad62ee0748034ad930ee4b6448d1a78a622215cc5d728910aa615c835b307508c61c4823105620aa446858b9a932010c00c8142b16f1ee40b658b5852a4e02c59c399152162ae35998aab1631acc4c358af84a60a32c56c38710291d0e32d8742b1571d5440858a98df2622240bc38d102d629e09182baaa73003ca9c58a5a28a1e2a762c3a31d895d5ebab963eb1470e8c3b1881eb1430c84755589fa60e613ac2ac3a306f94bf6c2a92fc92730c8449c589d8c5e1b7a9c0c38b27026142c4dd4692b256266010801b01e95d561e7880702fa4d54baa9396b12f1ec4a2457558d8e5d52c26c39330996256024813cb1270a8c18a54cd8ffa53343ff5891870a4beac06c5ff0c0a1c2a0adc38507b5055e2e2980c800b056c0028156ae2b0e14b8a586da5fa4c9c091986cb11f0e34a8a4fafb0a24dac7d7588d87b64d0cc28531d8726265c4cf98472639622e3dc87fc952316dc5485889890e138426b538182524e02c43c5270281621631f9490aecf5d9c4c25883875e0cbc1ec588185e63c8ac3fc6d1103561f646a93012be161ee27384d0b0eb222498096dd2c860394c3a486f90de0f72c3cc8d50642619ac3bcea130e316ecc3858758dd609fabafc8af2ebd61ce3539648b0e31b5cbb6c76f103554ce1e4976c9d5316ec754881f0d8a1b5ca99586f8ca2182ac32c77110355f4600680f891570f1cbe842ab855e0aac4558236af9b0e24c32562f81da5f32798d62f2e423cc2c36c74b261d61ae1ab8988b0d361a474e58478726611ac34c27b0519619e1d48f0eb0cb21f444188c911620d6c154823691a323444c88810b0c7087cbca58618c520782c2fc2a30eca4fba134d3452c7d0996134835704c961761089114b0b7606c2ca9128af03221c4c8934aaba30ee4ae8568dab4a038c3c7827b2f020be249cd68d127161663ba87652bb5615e97e91f130ab0ad499358538eea1ffac28c38b0b4a04a40c3584f87520f62c26d7bb26d65452aa6c3b32a99612e2f78784b0931ebc348554b80a6552ac23c87f26164bf41599326911b054c2e382f9111a0672c22c27b0359610e1c397d5afaa0f529c0d381057561060088019012d60fe3ba860aaf4b16ac1c997a51db9556602595588ec3008400980da8ebb0fd41f7852e8bc71d842f1875cb07b0ebcaf9583b870608e2aedc7072bb560e632c870ab06f0e0c11e583587521e542e4965507b960ce9f5807900da11f2c18c00d027d60be16f804f05b95fbe0c697eeb05b17341dd819cadbb0eecb6e413b881e04ec9d8582b8b6a13142ca8536b0534d0c78756ef8bfa1954b778028b04f401483784cb20f160962659140b047109424055e58e965792c10c6290c4a0b82c0fc38725f55f062e580eb09ce5f02c0ec5013037101c9d85819890a1312c0bc1630d9d605632e87ccb027223417a55d9ac860eec2e695d8b0230b6cbf681deb01f18bc370580d8f3e20baa33c80b28cd588e37784e72c45602e28085b5080e14bac04c5f90dc1601e0b1815d005160161d9963ead9b2024b665803873e58a20d3c5b5034d6006a4b8041002e0362bffd3550b7e05ecb1597550d36038abfec5bb1d521b14baa57fb8e9a4c6abfcd6ab013104d62de839d02695fdea4c949703295fd6284859eafe74bdcbf8c38307b55dee1e3977aafdf5fb4ad082daab6f17341dd8889260256dab1cc3c92c715fb616d863305bd5fae1e38314afd3) (q (ReplayFast.packedGroup 6 0x381c6fe8db1231265142da84c50a5e01241228251051e163408c970d023520f63c787ed0fe2183434486290c46189c1eb864f0d0a0cdca768b190f721ecc1568387075e20f46be8b3516720cb4b0a924f24e649bc8f888d50ea21ac435493011faa20a447186ed263520f632787ed0fe21a2431486850c46189c19b83d729da2c643c7906a814b1ecc3dc83d70c9e1fb43f886890c521a143118627066e53b458c878f014a0ab66ea906b1b9d029634487b30f720b9c32787ed0fe218a434286230c4e0cdc1eb94ed16320e1c400878f163a36146f28b43168235441968179075a171c1ee924f24e649bc8f888d511ae1ac40e782ad11123f54422819d033e238c052815110792c768358cb2963337246ef87b30be2183458c8df326da1bbc90a82b125cd2c666f98b1d1632493c939926f23e21d4435886a91faa238c98d86ed0e1649c26efcd771b92377c191926924e649bc8f88de30d621acc15a8deb1bd236948c499450b6a14bc262811901ae6252a76cc9f054e18343c792492942323c3dc87b3053632cc65d973705ba0ebc2e28c55073a20ac3598c07132e4c2cb0454a1864e30f2924d24f24de47c435886b3007e5a8a707cde324d137966f287b90f66383a6f2cde10f623792835c3af0b8a5954c795027a552155c8a391cd05d649026f6c07129410f5e3f687f10c521a1419b906b07ae329cc7d8ded192e0a6c16e836506ce53826f6c32718890f5e68487ed0fe2189c3448685066e49a46f683d71c02378ebc192729a131fc4344862724910f5e313906b2d121fb43f8862905c204e431186890d0a546c8139269249e0e1c170812329da34241eb984f26865ee21ebc3d71bc61ee470454ed8876115492f94ed20a90f5e1eb8cdf0f66325a1ebc78f075e17141eb506b8d0a41ac642525b90fe5ee2835c6890d0a32d43428337194e1fc4344862720d60cb4924d2690c9e418492751858c4e18a490391f5323e11549b09030a0d71a1462250618876115482a94eb24bd409e3428cdc866f188c34287ed323a492466e83370fda188c924991d17710cde3f686890c460cdc92499510112409cc9650418876496c8c2851332a540b691a843b2459409e32787f10be21a2431486850c4e0cdc3f68623249265440449027323a027c9b69055205a1bbc672502da0c240b421d820520d64eec8205027894e1ec404f9026a06f081481c50278e1a57548139955040a09d481b5955a08e10ec8245037a06e10ec81a5953856a376aca8d91d1971409e812843b204d49263f687f10d1218a431383372492027cca6d9233272144c8489217042249ca924d2490c4e1a143f6994cb27364e4831594db29a332aca7d94f2062081482a594faf32418c7a1843b20dd653629a812332922ed466981b50366303c61585ab0726061c43e88892a9a325c3d98cdf32970eecb1f59498a02651e2d6852eb28b16542c3852eb287173caf659418b5a14bcc9fc58d0bbd649ec9392e2b2631a2404f592d813e420a924c3370c4618a434487f1249264c2c95c03f040a64fc925889b0a26063c20252498c9e1fc42f886852492198c3f6860d0d1218a43118627066e64b4c95593f83aa0814158924ab27b647c91a820524bd64de2da852eb25b1acc249809f325a64dc5d186b30112418c8189055212264ee01f8513056246d2c9bc6b318a964b63c79937324264b426d935b197564de140809f326e1154c9cd1f50422493a924d92b066e189c31486890fe2492435886b318ae64ec1409938b2771ac46575939813e1ac45d78089326f418c8189055087608148378e83208964d68ff9283258e64cc01f8513236b46d42025933a3fe4b1c1589262a4930cdc31186290d121fc4c985211a4de48441029248b26364c404f908cb2634844108926eb25f3d0c3dc9146a9e3144ca78592b866e18a434487f1013e648e93492070422420a19bc3d30c4e188c34286290be21fc43f6864f0fa6648cc958336b0630064c18533d81d64cf219bcc45066e1acc619592bb25a06ccc958c44b25b129c140870cb257305c5d09321189564a69c68404866f4b8c937921125220ac401f83372ae1649e9688513252164969e885e2b2471fb4311991d189164862d794530bbd647e8fe843b23e964761cc881cb23716cc0ca59198b5a4c3a15ec39b06e20af23f4c7e92edd645e1c386b32c0e5fc2c3bd8652b4a1b14c3b591587325d3241ac3cd1069644e328842cb2231a0c23c590f8d8a55b2c86c6d70ef6208ac84c3bb2be144ee07795dc9ff73fec89d47a780be1e9a0c9c215032551560189454b18f0e8cc6356c587665b12ab9c22b2ae534e601d8d389d3700c48ff48b7916e3a6a44fc06b113d51ae03a946a932717144c9549387ce524ab22c07d2c8956a61ce812f2e7e0b8a886c38532111d763bc875d2d124434ad48534b2170e9c1be5909a9920622c7bc62731ed641e3188418b20b4dac4a2590380f6502ab95c0e92e55640600b800d01b163d632f860a9a7f12f469f5237842a081c91b505ba4f2416cc7a907ab1ff16542c38532b1fb0e7c41158fb86d20d7c16e58f98b7e208aaf5c39d2bd504862828120aac305f4ab058f7809a105a942c385031149e693c9285087e4a82c7ac43d20cd49e6225845724f163ce1c397dab1e318bc37358ef8c4a18a416e58ed8c4e105ac75d3072fe1) (ReplayFast.packedGroup 6 0x4154720925f08820f5a110c64f08b61bb2064c2e70e225182046c7f100e2023482a80a788ea027a046c0710fe2193c2f391c100b6029c864802d0192023408386ec81931fc493485e72382032492f853f00e21fb4939811b0fa6216c43091af27b2094449a856f2456190c3ad927108e2498c13e9824814f1fc4064925f00e256049319825014e1fc403892690bce4704064925f0a7e016c11094872455088612888f710ca178c20291f0814f1fc4038958124c6013493485e72382032492f853f0fda49cc3e981052282521c053922b0442094493788f111e6185c9d793d9295646240c68405282247c41178031040e469a064c7f100e2193c23380c90a4a56049318105285e4502292c08121925d8c08382c924c503263f880710fda179c8e084670ee65594249805b0236193c29292632b06080416490c924de450401680a3011a217443380c9046a5bac8f845258c9e1fb43f8811b00e2119c3b9956509b6207420b8f611ec6149425888450a551496038811b08ce1fb43f88773082e193cab2881d0a4a16d47b08f63107a12ec422c553085920f608d864f098657549f3848b0f5623aa40ec773082e16d4987842c8ee749cc028805305c246248f882b518fd1d6e2868517082e01448c445e780e21fc42f3925f08ce155a3a8c7b902d5179e3f893b9245601c43f8864f0bce216c8d782510a7601c43f8864f27ae498c26584c9228249c4396827b0e1e1ecc9de45e78bce1bb69eb92628bcf017c265914100ea068c9f590c9005a5a922f1c0312dc110161268f50848b0934aa940718fe2493c93487ed24e601c41228de30fa641549c28f6a80e309143f687f124d2378c92792730236193c3e9807107af498c19bc4772a9101c6038853b26c2497c29f91c126c2497c265889d228101c630e843124be0cdc1eb83fd11c646bc128922b00e2526484c918887af124c24b849924de54b486443378c3a24a49ca83fd2896125c24c803f24de432403091f084a3192c9ea42458fe2493c934864f086e41820e7d28308764a7a08dd931014b189c0e7928b039e420c3f88689014a073c934811b0c521fb4019843f0fa6481c96a88c505ce409a0e7c11b014a0f5c31386230c521a2430687f10fda1f4c0e7824504a242448189055007e144c15899252ae109463f687f10c1a1a24314862707ae029408d8623039e418c122c44908aa47d494a924f0fa600c415881d3118a225444c82e70e2225bc3ad85e724fa155c8a3922d2ab6470a0f6d3d103a5073e0e7908d08aa4a420e7c7d3039e112422a924f24fa4a548fa85570062470c46282e705d6451c91641cf8d661ac4818909120c6144c4ed803f3251046e05286270c521a243f8864f039e046cc9c992308aa10ecca790310f720814bcc906f00fe24fa08dc7ed0c46189c08d81ed25160f9c0e783d70c521834327920725aa4b440dd8205007e0ac435886a90d6649040ea95052f1a225444d92d30f72063c9b0840525521d3c321931a83db073c31386290c9e07b48fa8205245a521ca82978d22924a4c3dc9361099e49f20f6c11b07ae091435986b1039e029431386290d1218343f887ed0c9e113421d993504a21ee4bc6993d325647942ab80731cee0b24a7181ed217e446c8d08067242a00e4175825f0c8a10149a881f284a310ec3069361230a64ec9584245814a189c31186290fe2193c9489211087601c449f92ad0f724d820e7cd090149046e0e7811b066e32aa0e7c7ed0fe21a243148627014a046c0e7994d0bc6383c0f6832d064e0814122804329a240b49204245814a189c3f887ed3042371c3dc8ddd0aca4a2c96a85192321073e3f687f10c52189c05281cf0c1a1f4c12887ed0fe21a24052811b039e1f4c2f186270c521834122991f0dda010ca68993d205a10ec102924e8ddb18a4313991f304214d46ed832d2082493a2f1c6892a810ab601f81d4848b481c94592d524d200fc158824484a364e4c91845520624154848803f065a09162f193d103a907b68fa92170a26481a0e7c3370d0a54ea08dc3370d0a631c14840e183965f22052c3d7066e188c31486890fda029408d8df11aee58ac3b99865318e2074c388d051b9237ac6d28de90252072c06386b522fe038485e411b814a0f5c31386230d121fb408d8d8330ca631cc388d7b1ac207b46bc411b8fda1fc434486290c46189c1eb80a502360cb48f887ed0fe21a24311862707ae029408d832d24d2073c31387f10fda1f4c93994f1249d046e08d8dd330ca631cc388dcd1b3a372c0f6c6b5324d046e3b98cb8814b0f5c19b86270c461a1431486890c1a1fc43f6864f29da2c64052811b1ad249241938dc28237029432787ed0fe21a2431486850c46189c19b83d729da2c641c3860d0f1e07b4196811b249e49cc93791f1075e0f9c3a886b10d5206ecb0a8fd511aa238c980931b0dda20a20f6cd710642493c93791f10d621acc474411b814a0f5c32787ed0fe21a2431486850c46189c19b94ed16321834196924f24e649bc8f883e70ea21ac435481bb1faa238c98d8245245607b408d853b1bc90916b6d91472c9e450492f8275099e49c208dc2070c9641549b0925e814b0f5c32787ed0fe21a2431486850c46189c19b94ed163217dc2fa878f0f721ecc05283c7055a20f46c2832d24d249cc9378f6323e2378c35886b3056a))))) (q (q (q (ReplayFast.packedGroup 6 0x2621b808d03fa20fc5f180091f25091612a859b0b1235dc12284c483fb0234004843703fa56345a042558b3616242608061097d07f604680091682199c0fe957905b20234004843713b6193c33484b704aa1fe434a46698cd2393c7be845b1f01199e0fe84370cce1a5412282548cd319a472984411cad19a622284491f2d09562cd858904aa3d4426087310989199e04680090cca552c5a046658b12165c77742558b36162436a8737098507f60fe808d0012396c7c284491a0907f6004808d03fa393c2238e5683fb112c22f8f80813b0f9416f4009886e0274bcf8008813b45fc04e843708ba117c332866703fa19bc10b820f04aa4eec792425587e2106c405859b06f616442c481c100a63d4431a954b13b620fcac6822f205a1d0c1538657092614346d28f211e7a3ce4ac7948d1e76256439d82548ccf1f4c7b486670faa2c746f98fde8ccf16441f881c10b12202c2cd837b0c6a1d0c7f141fd9ef6276c32b8fb113b618dc0fe8d6119fe3f3a0fec83f09263d44117894b12aa07f434c87170d7907f60fe8cff1f3907f60fe8fac8ccb02741f8841b086e202c2cd837b0b2216240e0860d0cd2183c333902d0e8636947bd836f06ea552cac68e0f05a21de418a8f4f1f6a17ae1768d748013027485e84371cb6392c7a8954b107e563400486690c1e184433286671cba398c36a87791b2d002685e8e5b001236f47294009a30a17ac04e8e4b13b6195c730859107e207042c4880b0b360dec31a87431cca40b472184372b1a143431b954b054e42f472d8807128e254c4ac89551b3a1c444b7894b001219c4106875f1c8e0b4473140098012524433a8795157d46160e0809d1c9618d48168e43037a276c32b8e610b220fc42c4880b0b360dec3a18e650c6e552c153843700a642f472d8dbd1ca607f44a38e5d12b2255c34c842f12621cec731958f1c8e1f6c10682ed066936f622c8e56928f276c32b8e61107e124c7a8822f217a396c0fe8e5d1b3a523204ec3f110160de42cd880906f616441b78589100e0dd40e083e722fe184c22b9185205a1d0c30586370cae027402b807d00f201cc2158e3b063a09fc71a8e431cca3984179825f037a36ec6de81f30dea1e644a3409da2fe115c21b809d1cd1469e6bb8e5ca30b45fc2298457086e55540398e56a2ff3f1c85ec1c10c52378a84cc80b100e195c397870aa0c31c2c7e45041806615c2816c80b10120fc4c7a50279012201c32e87c69fab013cac84f2b9012201cbe74ea3887a3d926f9c809100a37ca74dc7df226539de7ba87df1ed139067c687d51f1d383e30786111f963e8c0fe8f8c9bfb216c18d91af129e094433d853b0fa61f2a6f9c2d1319505d62678eb300ea04540ba4df19012201c3e387c90a760b9c6f242d785ae52ca6f5c7931fc537a665b8c8f0652327a6f2d4cf04a1378e405880907e261ba6efc04b049a4ff26bbc7351aed3776405859b06f616442c48f771ece0fc43a14dcf80ea227a6e6c44b00ba201c4a48711235e07bc21182590a7602147ac84cf28d63a8a6e4c97f1e9d371e016860f2749370e24e84009b4b3cac7928f2903fa3cd26bbc80b100a35da6cec80b100a1c5438b8e5d1aef093cc074d7188ae532a6b0c60f0e2e19d2684c6ef1fb534167d5844b1cad2f8e7bd843f1cd12d065a08e571f0210fc7b44b419682392c2248f66968310ec22a8e4e96733d8c3ed8fe2966b1f643f28f5e963b1f6c3ec8f4e9633195438949db901620240e083ef0c6a182a1fec6170a26125c1fe49298c2618447ba48e9ab1a13ccacb48c38732207a44ec631323122564848887222d1e96309843d28351876289861d0ebd0b0e29e86470f49045e161811690cf18fc33c4845859e50a241ec63f17c5096e1d68381052a0f5412d88d4903b17341dc911f0df22244bf04773873e16c4b14475b8652613a395c3c3106d1bee31091b48ddb00ec30f81d48bc70b44aac45258a4a178c83745538aa657522b7c43709f5088621b811b0fda193c3488221002a0034009856f00a2011c3ad992f0df624fc37694af0e621cac115956d0d4a63fc294475b80e208842b78051008e1fb43f88053001a193c2f393d705c210dc376841b08661ee461b8c393266409c22d9091056240c2376c6ed0eb64aa422292bc8eb7112422d929e8ddb420c83c844120dd179ebcc820b040a40c22b7c221001a193c21b856f279a073e0e7929f24fa1134954456f8236193c21b95488443046c32784370d22023411087370add178e93e8455255115be2b790632106113483c456f8ade116c22a92828adf4a2c22892bc84431f4c32787ed023601c40468221086e1a4420b84150b6a15bc84192d525523adc2ab9241239a082c17587330bc6136c41e8405240e00c4462456f886e193c04682210ade116c2f1c11b082e10542da864f0d2201c43f887ed0fa64f5c399929f258e20f42ab8eb7080a59dc91d8e9b23fe082c462456f8236105c20a85b50c9e1a4403887ed0fa642448378eb70aae411480f806705d64f5cb7b872d107a423c202864520620ac4102833511865242110c5250442110422493d720f108862929083088a0882292c525210610fc94545258876112483141cf839e4a2c21c92bc839f106c22081ce87af122c2614221a7ae4af2046c437013d01c608d87f10c9e49a4038808d0442) (ReplayFast.packedGroup 6 0x6342658e6c885f525c747433585b2023420d8009100a25bc167862f1f9636946ce847c83fb023412a8c3e81436444305408d80123ee4050875d0c7a07f416c82c30fa602343d3913329a6252471c91af008a18f44a9408d83fa18cc40488051f720b64be5878b05a21d7431e80a10836002440585910b2e07047688f45011a156c77880690a7e24d47198ab511e63c94305887b0cba522c1778f76811b07f43198fb905b20704004808d01423b44aa7841b08fe392c02f94c310b646bc70787411eed07f63ae863d01423ee4046841b001220242c48805100e165c0e0852f125207f473b8f750cf225244a691af085e24d477885e10a2e3b44aa7847f1c9636943a096b7054e0b3c7bb853b1e8a383c19a85ef27ed17862cb85890a5e00246ba8d7a83fb3ee42cb85890a5e1d7431e80a1011a106c00487a703fa17846bd847f008a36744a3897f0fbe2524a6991af12a724d4a6f8ec2928f18f477088e111c646bc5bc45e18a2614547318d9d1dc107f63ae80a11f721e9c31e800903fa144c7ad8e630fca553c8998efd129246bc49a41fd8eba3ee42cb85890a5e0284046841b001235ec23f954f083616442cb855b1b2214fc77687e50ffe364a050c08d1f8e02847dc841b10121644403859703fa1f4c3ef87d90586398c7ee820f26923cea161c633128d07f631e80a11f7200240fe8e4b041e3c947118d771ee63dbc7228949235e1d0449a8f7727723bc20fec2c30c7a02347dc841b014211fc40488050bc207f4472c63305b20b44be5878a83fb35dc7dc85970b1214bc31e808d0836028423f8009100e07f47e58e5d0a26083c73d8e071e6a388c3778fc883fb3ee42cb85890a5e0234050841b08fe18f4472895303fa398a4a9c0090b36162440285131c0a254c35986b11b562ddc6fc49539cf639a2472cfb91c4639a400488e51fa639144a593951b8e133c74990ff1d75239631e8e7b0e2a1c5c5a08fda8bc3391c6bb820f12a63c842f08f5b1cf61c5438b8b411eb11786004859b0b1218cc16c95452f963b3c26285e11cf90b0e31e808d1f72106c050847f0012166c2c48217041a1f947258e43234e35dc161863305b25514be58e39098a38c42f0c515093a37e2161ce4b063e106c23f85890b2e14bc73185132a86380c71d93b90ff502867dc808d00120114161863305b2251c05081df0fa6178451d861311ca3b3c1068ecb1aee54141268edb1dbe39cc72280392b1528ee004808d1f72011416182d90c66251c05085e11e8a08344958f2491cb00240468fb9008a0b0c16c8633128e17843e988e48bc31f4c7b68ed90a2a537c77b853f2a8617849c3495b8a7a256cb7642c39f7202342c485970a5e0b0c7b68fc11476553c77b4a3b8a26106c2c88597029214fc2ad8cc885873ee42cb85890a5e0114004863d12520b0c7ba8a3b16f324d4a6f8efc9477002447888f5272a253c8fb8ee11b3a3d6c10687e51e7635dca828fcb1c8a3f4a161ce2705862de471080090c7a3ee449a88f1272a165c2c4852f1b3a28ea710cfb9001218f449a88f5129e165c20d85910292156c3ef880906de201c1ba83130fa21954710820d1eb239146bb8f549c433c94289954296f30b0c7138fb90fbe24a42cb85890a5e01145bc94df1dd208347764b798c7a01147dc80091016201c714954f1c4a367476188e1272a252c3398e450e2a4dcc77d42c39c4e24a47dc85970b1214bc00482c31c42144c28b8f771de23b447ea8b789c43389c1618fb90b2e1624297808d1c4138a6a6f8ef09c431f7ca9e85910836165c2ac806f1dfe14f471042c38b22106c7dc85970ab21f7c31e85890a5e0234004853f126a23cc49982c30a2638863fa8e2085873ddc792873b05e60b0a713c045125538966bb8ef89c471cbc5a04e198cba082c7994e0f8e22202c4048807155a3614305865d0caa3c947b986f91fa11cc62cd85910b12165c6bb87309b7b2024403865d06061f2258ecb1d0ced36966c18d7b0eb235a26cec045059e61040a147319f5a55143984d75aa9e11fa682c315041646a25bccf251e8a01ac8974b77849a13125a0c80b100e60e258ece69157f083c7a04a3b9fbe3dec7518ee292df013cabb49539eaa085c72e475d811a3f1a333cd771f9d09163ea8fde83fb083c79d408d83fa18a41f48589100a165c6bb87370cce4c3434797bd0c6e193c3ae89470a5e023434c824512de254c7bb8fdd1f6a3cf42898f6b037a388c71297fb11c525be30c86171ee9254e34c85910836165c32785590c6e201c7dc83e90a7a1d047148e2b16f223d43c885ec811b165c2c4852f0b22106c2ac8fcb1ede3eb404692e4848b165c2c48629128e14bc0fe8d770e6e4c34347864f0eba18dcbde824507d21a644a98f751ed23c947bb8617037a1d0439d95f692a73ee44a98fde92b3082c9f14953900a201c28986ef1c321ac471349479012201416c97cb0f051d760048f731f623f247eb80330c321d044789395289647dc7e982d91dbd199e12287371aee199c314880b101216240e086830c1623ac011801530c21d7451889470dde254c50f88050d6228ea4aac9eb0d6227424a9c80b100e41824a3c805100e2d945cd8b770d623dbc7d685150a263b6c16c8fca8e63127474346699ef63ee4a328fde8ccf1cdc12284fa83fb39a423b809e811b144c3eb853d1c41)) (q (ReplayFast.packedGroup 6 0x5cc26d848307f642f401c817309b609540048d7901423eec10793bb1e6900e6046803d217a393cad6822f1ece18a40b984db04aa0024405880703820284aa28f871d02186424b803911ce255c16187150e320cd2161c80b101252347c5864d0e5a2d4c305408d87f605cc26d825507fa178404680a11cb902360398401085e0b0c2f1840110163f2432b808d0c2605cc40394c5272a252ca7980090ce618fca828f34880305cc26d84008bc70fc4405880903823dbc7b9862f0cae182a161c17309b6095416180a11edd0b0e004863902e61c6c309808d0ce6252c9ca94c500e6136c12a80a1085d02361f8817309b6095440481c10fa60b0c2f187df0fb23f2c7ee83f9011a196c36145e387e2202c2cd837b0b2216240e08fad1f6618bc3ea87431f6917861fe817309b609540508fba87fb15c42f083f102e6002440588090382396c7308e4b0cae182c3198e630bc619a48c0894b272a0ff472b46699cb618fc721866780fe4e722f1c7df1cad17860b980090d321c642b88e5b1c96183c31c84970bc238c49da94c511c6239c9ca895712961aec8c084cd1c6a178c72182731d05178e72583e7037a083498d8e470e9a19a473145e182e6136c12a8ddf099a38d22b8c0732a7905ce0b983fa893b3d241b783750c9e194c7c78d051e5105ce8bf817307f700f47c94301841e017441e417382e63e9c84c8fda848b1f7c3f28f5a82e73e9c122857102e618e433387171cd212749ca85e10cce183c01e80090382178c10b86771292253c388831b06023dd4319902d1bba256479243018c1e0024019803906020fec7d986330e610fee00480330602124c10b88e128b635c402c83fb1d26377c75d43fb838218cc16c83fa8bc73d147a78f5b11c20b6476745e19f4e199c2b8824502e639a424e80090bc1127631c87170c1e00240e0894b0cee19cca3682171e4240b43198f5b0fbe3d3a122c57102e618e433387170c1e0024122894b12924e543888669093a178c7258e6300723d9471886ab1c71178e33493950cce183c00485e3274e3c9479d80391eca39e476586ab849a21122f1c667272a19a400485e10c1e3cec2f182591d1519a6404880511c9178e7ba8ebb007201e4a3a8e928bc34e543a58668848b199c30780090ce61f4c6f98667001209142f087df1fc636f4797946d1cad17867318fdd28da36f479d42458fa637cc122457182e618e433387170c1e00f40048f671c9e15c42f09395129651b43398f290fa636f46f98e408bc3002401c8e81049a178ca148f8d059e3d9476a4571806618e438b860f00120d9c1ba8f49042e53544a5939500720c047408493049a037cbf7942882e700f40b98f92893b16442cb865f228e01fc9c983032dbd0fee8168eca866b5b047c541fda8964df474d417388da5e7a046c80b100a63c2022c6ab263500f619a880b100e0fec01e864d0e5a1c2a01ecf7b007a125c24c808d04aa02847478ddf09963ad201ec3fb007a0114403817304f61c3a0b9c4cb1d65011601e808d04aa106c00481731bf611f40228981007a05cc1fd880726da5514265849d1cd905ce01e808d04aa0fe438e8fce807b17841fd803d011a095440588070ae23f1c26581731bbe39e410781fd1c6105ce74f8e6d041e05cc71a45e18e2a3f1c24ec80710160fec2b88f7b099653149ca894b093915c613a86590e2512767bd86130c7a002475f81fd1639100612a80a087f713247ed43f990162014c4e40a19016201405041fd808a2602050c62f0dcd00f67bd808d04aa0fa4004880b1012201440381c103fa00f4050861907f218a419a84971af236345588aaf1b1e100430588e30c6e1a0c326864f0d02362c6c487190d523f5c3c8931a87f302840fe803d0246023412a80090b1220142cb83f90c6614dc1fd863d093a3e8c28c8d951b0e1ac4a73449d8ae24df42f043fb9f363f0424b85191b0d0fe6050861903fa00f4046825507d200244058809100a201c0e083fb07f23e6c24b8d8d15622abc6c784011b121aa430588e30e3218dc3888fbf26364f0c32a8f331f861e6ca3043f987f60284046825507f2125c38e8d8887f318f4050861903fa00f4046825507d200244058809100a201c0e0954507f23a1438b849d00723e846c68ab1155e363c47193950d52182c4a5931b0caa1e943c88fa487f702840fe803d011a002438a8fc72a8a0fe630c863d0cee252c9ca857100723a12050c08d1f4e07f4091808d04aa106c004880b10120704be583f90c660b0c3e983fb0eba14546bd8ab301411d764058809100a3eb47d586df0cfe1a2c556860a87f7166c2c885890b2e18f4a6994511f5a018474343f983fa048cbe5808d083600241fc866308f235ec28a85191f650fe60fe81232f96023412a841b0012557c1fc85191af62acc23c83fb1016202440281c100c218bc746860b0d021b7a373c24f0dcd07f62c485971dc60b6429781fc8bc318f438e94d487f33f2c0308e92866b02347d341fd811a07f47d34173849a05ca01cc0391b8507f677181fd092e12641fc833487f718a4aa28e8e87f3013c31495452c823a3a19ac499092e0b6400483350bc235ec1fc83fb013e1d7473e8e931d1a38c43f0805f0f4a253c887959c8ebb0b640308f551f763f2c4318e5c8bc3013c046841b08fa1784c20813e8bc31264027809700da) (q (ReplayFast.packedGroup 6 0x5cc2798b3b1a122d120b9c6030bfa1c2c1f8801d004605cc5c582ff1f263f6c53184cf036203dc75f41739a122e6c0b98b648ebf0fbc1f8874d08fe1d7600e97088e9b073c50c47318b9e156217dcb3f05f6294a308c73107e24cfc2e992c50c224aba398c3f102fa3e7c3088f888df74d7477346e78f161ffa1fac023003a03dc1f983f512aa1b9c5448b6501d65b1a373c6b117362a7424386ef077603acae646bb89e6272a355c5cf0ab51a662d886698b9e177a0d5c01d004606aa333d2790892117c22a927a8ccb17542cf46338876111c82e462f807e1bea30cc45320d1178e1f983f50bc518465a28a8309961324aec46078b5e5a1217dc2ff039f0bec1f88607039e3edc21d8f908c0f0bec1f88fb908763e4a0e7c3f107e60fbc1fa81cf0bc7177424dc5db0b3d0bee1f883ef05f6136c0e7440188ae5eca1fed905222d0fe624e97ba860f16acaff960885ff286418383f9093610040c180150046036c1fe860705fe178a303c5dd25790ff600a81830046286418380db0936181c1fe82ff1116437c30889d11f723edc99f83350ba62d94ca58a888c23030c4d34607802a060c0118a19060e036c1fc84010bc72d2c4eb85e3018613e486c45e393ae61345b545e187e2007400a83ef09f215ce04b847a893b030cade449b88020bee24d85dd05f5126e1f792828807048cbdc430789e60c1a200ca1909b60fc41f7847908061a2c200442f875e0f62200c607101a17d41fc878309b60c1c1f7849b085e27944e8875308024a52217c3f9093600540c1802309b60c1c06d8607101a17d43c183ef085e2d643a9929505fe4b52217c3ef085d126e00a81830046136c18380db07de275c5a5842f81861004866440389b6100c183c5af060d100e51884df143d100624c84972e790ff643f930b2f72146499343f987de0fd42d683f90a620fee3a581232e4d0fe61f783f5328d0cd640385d1267d0c1e1f983ef2d0a1304353830181665cf217fc5130a2a5c9a17dc3ef1ef23dec2ed933e80830104b7442d188ee1cdc34a42cf85fe0bea0f6c5ef0bf21b8a0bac61f007e07b430e40c98202022a046c05b0119028630a8676811b00c4b5640858a6257ec299405f8fc22312022c03f080500e62d888c280130024046402f8a7e3c0a004cfb90072552c02282d105b2276c7a8800911d214343bc8085107e11cc238846509f20fe405080c91d9e3d547a98e471e9200bc02f884702ea3d7a064c50d054e03241678e391c9e39744ad85731cca24b432a894f1c8a3982167c4f9100a085c6cc8d8b1b2e05ce3588fce81933b6472d8f85005e017cb7685731f8624bc32e886528b63cca050c00900723d44aa5804505b20b447dc88e90ef2021441f84f907f21194238847313b605cc4038ecf1eaa3d4c7238f49166a195432e8f591e421c5ca1a820f01410216279951909ee032404282459ec605ce3f28fc6810b20144038d0b1c2e385470883930dde4bec7ed8def05020212022c039008a18d44b785890b2e14cc4744045807223a401c89db0c6e552c15380090a1a0b3c239847108ca01147238f531e9e3d6c7a487df0c22017c0b98f5f0cba3c841078dc9129246bc6e689351dd905d631b86550cba3d647908e45041e3734b698eec808b00e4167846508e211cc1b3954b06ea0b7c099850d13b618dc00480450caa19740ba82450602398c72b8e4f1cc2390c3089543041a133c71d8dcf1c6909163f082448603085c3ff8c4682eb00e44ed865d0caa0d9caa5837505be18dc0048fc11f56396c7c28fbf1e661f8caa1820b188e3bdc3db87b502e909161228fb2808b00e4167846508e2552c18380450b22165c2ac8fc11f563e147e187e30a7a3352022c0392a960b3c2388307080e1194239850d1672011410b8c46808b16442cb85590072276c31b954b054e20148d38e631cca395c727860f0e760fa429e875f1c362dec716804512d50b3e01c954b13b6002404f8301059e3d8c04f80091cd2085c61e43018072026c04f850d13b618dc00490bd0c9a193c32983011c8e3d247aa8f4f1eb23d7c79083e90d321d040de88f11eb6185c39d894086030dd41b7864f0ca60c5419a830118790cd62c885970ab2390c7328e4f1cae0bb429e8de08603194c327849d0416017c79796ed1e790b3e7e08f531f56396c3f18cb7187a386418342c3813e39a212ac3931779076e23494fe82e71ceca2e896d0ebd032633286948143216c0648dfc811b16442c485de80972afc7e3403d9fb613247c9403982e6136c01c808107f642f401e8483277500f61fd90bd1f8e00f401c817309b60954004880b100e1c74307804b1e4a083ca36830112920964388808d093639fcaa28ddf0bde3a949d387131ee502361fd90bd007202040b984db04aa00242418d788097002401c803d02e61c748209395129651b47a0403d87f642f41f8803902e6136c12a8009101620240e0803d08023dbc7dd803309323a3c025808d1f92195c30586331f96028479a863f041e01746ef824d1d6a076c082808f10ba0c6c9ca894f1eca545c76d82cf1ea9028620083fb011a199c7e4408d88023dbc0b983fb217a3eec38d8639007207040468f35205a18cc7e58e7b1f5902362008173007a3dbc24c8e8f07f642f47dd80390066136c12a8009041e559c6ef8eb4807b00e404083fb217a) (ReplayFast.packedGroup 6 0x3f7c16e87f905621cec6e88aff225a05d42248f411ef63e4c313902c831f00540738fe3013e39a47b18fb900123c74108803110162024312818f0c16378c3298f932d4e3d020c7c0e71fc6027c7348f631f72017c04a80091e3a070c7a082ed225a2c1c15784551dc654047bd40e7802a017c7b180091e3a202c404836706ea193c4eb811b0fda08843058fdf05ba0ac457840959ec61f4c04a89d71fc61f747dc405f831e017c04ac2451f71017e04f8e69031e3f1c04a81c301ce3e4c81680091e3a3d8c018821105ce017c7ef86311ef6115c7a1853b03763c0c046886127da3ee20ddc5570ffa32da0c7c0950386039c7c9902d1ec6002478e809f1cd2084401886250c4e3f7c7bd95711136063c7b58fb881cf005404a81c3101620240738fc70ca606ec30540e7883602540048f1d013e39a4404859106de201c1ba859701ce0c5c0c987d32691039e0048f1d013e39a404a83111672064a04ac2e71ec6002478e809f1cd208441b783751e820c54189855701cd01de7b180091e3a027c734821106de0dd404a82e700ee3d04189807d01cf3e4ca3080e7114901de04a8f6300123c7404f8e690422202c404859106de201c03b807f00f607e40fa81ad1f2623ac0dd8fc7089636146b2894d1a3d06ee7b180091e3a027c734821106ce0dd4312862731de3f7c5f182b11ad102567b180091e3a027c73482110b22165c04a807f00f63e4c78181bb1fc6158c17785431ae506ee03f8f931cd2002478e880b1012201c32e88eb0f9202943e981931f8d025600a805700363d8c405859b06f616442c48f41012a3f8c0dd8f9300fa3cac3a18f031f72046c3ff863105d63f1c71b8f7a837702547f18f411ec6002478e809f1cd2084440588070c9606ec4528fd12ab6096478180751d7e097c58c8fda83773d8c0048f1d013e39a4073c31b28aa3ee204acf4100ae3d8c0048f1d013e39a41088095114a23d4073807d03763e4a073cf6300123c7404f8e69042200c47a08057012a229447a831b114621ec1768f03011606ec7c980791d7e039c29d80eb000906ee73487411f71039e7818f4100ae002478e803103760de42c8836f00f23afc0d681051f4e42647ed827f04be2b646958dbb029a039c42449d79012201cbd449d1802a070c4058809088e10ec7e38f7b0ca6189c30544bf8caa202440393690fa214ec211844704423f1a24bc36f06ea1e3c18a91a883f7002478e81fb1ec6084410289d083f700540048f1d101620242c885890b2e027c7348215040e3f1c7a094870386517c32981fb1d7e3c0c305943f0c4e3f7c7bd84970e6e3ee4297896d0a2611547f1855d0a8237fa24bcf7b1f9e166c2c48fa7097e0414228849717d527467348ded1e81272e7bd8fcf00123c741bc859b06ce162474b8257098a08d46d449b5aca6578c6e949ad8a0214ba4d3c1e3260e5b22418c8310f8d264e1b8836305b525b634a864f014a1a424b5c1cb0475256e61d8c47065e30da4aac011286d254e39e9892929b5744981911e928f0ccc1ee475b870a1d6a4a0c7530b46264a497c5431fc524b62e88832885f0e142174929879220e248ec6f322e123961de88e491cf0ce413548e5867255a2462d775040e085492348c382f2200c1dd97e690cb110c22e905690c70f94810485d91a258fa40ac8152c8521661d697f0908f0eac1ed4845ace659c241ec38f1e611f8e33690e28fc34d140cf415b875a056a3d3c3210702627caa647a5853660423afc44b20b11d7618f94008e9b0f3cb3246d39112553235dc20922d918461db98ba8c0f1b44b154603b0a2247428f45fd91ae3c3a2fac21f0bc703bcb1b45e190b25a721f9c3af07e515ce369962a87eb0e940ca42fb872a0bea1f7c75307dd0fce1c0987d31050fc614a83250f2e62fa1f7c3872c150cd62db853085ff4d0c0c342fb85360ce416f41ab85360ce4011c3bd06250076c44890b10f900563a685e1002a008c2d8801d06ca4e5c353802b136900760d582ff004500560d5875f05f611dc01181ab05f613cc00e801505fe4decbd542ff900a178a00ac805002a4fc42f142fb8ebe17f42fa8690839f0eecbae41ab8356181c3af85fd07e2007400a83ef0ae65b520d5c6030bfa008c06d870b0b62073c2ef85d303561d7459d8b451662272c54186ef09be0fd20b9c173099e13248914173a472132c89540db8b62009e2e885de804705cc01182fb039e27ac17f89ac804700540b982fb0046073c3af833507e617442ef85af01b6180c2fa86df0b5a009c1f7861114d62d7c5b984e70186432c86b8515027e42b2308c61105fe2962308c4e725850fce17d8807003a178c9bd85fd0bea1a4400a802308ee13cc06d97aa866b05cc17d81cf17160bfc53142fb82f616cc19a41738c0617f438581cf02e60fcc35d87a5168a2cc417d86ef09be16cc7d086108f4b073c0b9875d87e20fbc3ae847a8d770fcc0e78173003a008c5a98b8b05fe298c0d880f7152a278407584e122c10fce0e781730c0e17d430186e107de16bc1f9825309810fd6075915c82e7180c2fe870b0bea05cc36f84f30d762cec5a2817d0dde3f6c2f141738bba176c26d86030bfa1c2c00e801502e6178c0be817b26f63f3435d93f107ea27845a98a9514c6030cb6843f582fa0fd235dc6bb09e62cec5a29321150505ce30185fd0e16)))) (q (q (ReplayFast.packedGroup 6 0x17c785406b8012084c1068f0680d30c84c27405f8426082479040459016201431186de807f002401f8f0b1e320acc763403fa7060ac415a8ece807b4e7c0f7402f80123c7402f80771f2600bc7e3803d03f63b8c0348f7b0c423ee421d91f711c646bc03a8f4100d60944a2e853b007e01147f1407580be01dc7c9802f1f8e00f47dc81fb1dc6002478e80691ef6188421d91f711c646bc0418e690a2a165c2c4853128be01d44778f03125e37fa041c31f00123c7410387411e823f8c0388dbc80d3005403b8f93005e3f1c01e805f0c4e54347f1864703f63b8c0048f1d101620242c885971f72156429e808300d22cdc479860b10f6194c7a0820700d639a402391a51e060bcca4540839f7200bc7e38627007a07ec03b8f9300be16242cb8449088239a47d38047082e14cc3f982d0807b00bc7e380771f26017c2c88597007a02343f8803f0ab23ee40418449087639a40738f7a811b00f40178fc700ee3e4c0468fb9089211047348fa71e8e13dc34a408d9ef610ec7dc40839e063f8c1b7837513a23d0418e82f31ae5011640488070c9e1f1a01ec02f1f8e01dc7c9805f100e011429d803f007a3d048138d851bd6360201fc7f11fc614f47dc403d802a00bc7e3803d1fb61934022853b00ee3e4c02f80091e3a202c4048805100e2aac6c18d85287e182c7ef860d0c4e3dec01f88a128c20b9c3cf87d11fc500f60178fc700ee201c3758d85007a1bbc7d387371afd01160178fc700ee3e4c02f8d7d008a3f6c321806911ee229c03a8f4100d607bc40386f91b0901d62c8859728be156a034c25108463d04034945f1e05011600a8d7d005e3f1c03b8f9300be002478e880b1012164440285970c9a2aac6c1943f0c163f7c30686271ef623b4771803f11e209447a0945f1bda158c0528dbc807f00fc9ca93af008a1d640e9402f80ee3e4c2c885971f72111c0178fe30ab214f40418d7c805f017c0048f1d005e082410a8f4111de39a2017c0951fb601dc7c98fb9088e017c40380751b7a3d046f885ef011a1f2c1738305005e3792046c0771f2602547ed8fb9088e002478e863d0b22165c29d855b04a233ec04680311cd101d6223863d00123c7430a87d30fde19e47ef894b12924ebc8d78d39126a133c7718f031d7e04541828075113e05c47a0853b11de5adc734409580ee3e4c7dc84470c7a017c0048f1d101216444038597012a3d0432c80a126920c0c47787ef0fa239a47ef853b042a5adca26897e81430054404880b00ee3e4c7dc80951e824f0c32c81c3088e198c2c885971fc6156429e87d91c161fd43b286311bfe3dec28a8ee303f635f204ac44700123c7430a820900d602547f196b3289a517204ac06b00123c7410484470c7a185432a8df10fa6219c0f8894905ce46bc25f408d80123c74405880511e223d49d7894f0a46028411787150e2e1b847e7408380123c7410a82c280ef002478e8083011a3f1c1048076811b020c0fd8ee3011a3f8c02f80091e3a0d9c2c4880506ea165c328943f1fbe0b8c15a80951ef614dc28c8ddb15ee378c3118fcf1f721cec30f87d70c3a37644b98685109a375c35982ac812b005477180091e3a3f7c15a837506ce0b8c40588090b12165c313860b1f7214cc28b8af68107020c7dc409185e6282a041c08d1fc616441b783750b2e020c7bd80911e0615742a08f431e820c741798de108a611547e393611cd10246041808d1fc60244aba8fc68123002478e8f7b0c4200fc02f8809100a18ec3ec845303fa534c8998fdf1dc6252c1698115272a397c02280490a1a5c044e54083811a020c32f86511f8e02440ba845f012905d604680830cbe1944048807d1e8205d404ac0e71cd102467f18fc70fb23d042c8836f06ea165c781855d063a15041798de72862063c3fa4083811a3f8c0048f1d0b22165c0488fc70c2a0254b5989490e22020c781855d28863d0c7a04083811a024404a805f00fa039c734817501063d020bac0091e3a3f8c7e386152d66252c9d7803103a60a9c4a7831b12921c4431d805f00ba50d4a488ee305ce54040288787276e1fd40d7834481cf011c8d24095811a3f8c0488fc70fb218ec02f85910b2e117c22c8e691f4e01cca7196b1285e10cc7ed8fcf1d7e15746b0939312923d04388825f00c607ba048c80b1012189c47593cc811b024461e80910aae3c0c02f831f011a3f1c0388dbd1e82019c40388090cb61f1c29d89d705ce3ee40fd94770d263b8c7bd860d292502460468fc71f72196ca77880b101201cc4758e690c4e11547bd408d8cb60234a758e68811b155c781805f1f72002478e8031042a016c22f809110b61c4404687d31b7a3cac7a082e7310902367dc85571e06002478e803108be085402d80910636253c30a886700ef4eec7a0405f80123c747b1809f1cd2084403b805f012a039c7e3861502ea064c7c985571f723c0c22f805b011a2be418d8f41129e080c33c863904ea3f6a0c9c00903263c720bac0091e3a039c7e3805f012a027c73481752776064c7c9417581ce3f8c0ba87f71f8e3d8c0048f1d013e39a41088f4112b2125c4508457275e3dec8a1818faa023b8a0bac0e71f8e017c04a809f1cd2002478e81931f26451c04a8f6300123c7473482110bd63d02073c05f012a3d8c0048f1d013e39a4108836706ea3ee40738fe3031e) (q (ReplayFast.packedGroup 6 0x63cc46a8889260260b441581490f1e0c64505832105e648aa578c3ad0cf2282c19098d095b3235456bc8892c7d2afe50381c115b228fc2e886792cc22afc1d483ab15ad2b661c698f311ae21fc9858ac1b08e615a55fc38d0ba219e455f887f11ae0f541908a0a957f5eec7888a1a956b065c0db40238386071c0114873962e4c8458747518b5a173c28087510bbe21cc2984ab3a6422c9a558c5ff003613e49e647518b9e006c01295ed0ea21872439c5ff003621ca555d81b031a44a254ec74b057529ae1d683af153d295600d80211d1203e2523c3cd0e191c9e2d685de8783062c5038a371f5e27ca0c5c18b14b259bc1d285b1002600940a181b1032a03744fb80b3074e268cbae8a2c81bb004c01095e12e9a03720c5ca070026009409e818b078227cc51087610252065c402801b0042268cc28887d111203dc39380eb0746278484a4727838a071c075963f1d32642a1e0c5b10ee214cc1e0993e8317062c4f9450f948e031452a418b8316268a1e0ca9d14d5062e0128013027a281c2fb876103160c7c1e08aab083227dc28780c31435143e0e08a07004a004c09e8727063e0f040bb85b1100a18240e385d303662a0c5108a0b02521694c2886792ef639c485790a910fa28fc2858a270a1e167c2e29612955f13cc2ef418b8ec20e2c2fb8013155629ac20c89f71442286c2d08129018642bc0c590a9036621fc2898a1111ae4e041aa83d494d716c42fb80130ee214cc53585350b1a1054556c4f90bbd2aae3b085b10bfe004c00d8ec513ee174c2ef84f301324f3454e89e10bee004c20b81c3038227fc50a8a210252428c85290af1fca42ac8d881cb0aca4e2254ed8650ee212d429a47618026008406c8ec50ec129ae30285f7152261941d186e2948b16c478884f70da2583a393ce6f055e39d21e8d63f13d90f062d898650ee214d43ff85330e4e64fa12dca6304b6281a12ec1c303824084522425b94d600940098a63027a27ac0e089f304ba28441d4825b26aa20147678f0b146e0ad4c21425b84ba28444f98a6b004a004c531813d00360f0451f83cf079a05ac4fb8a0307a228845488a3710022a54513815304b52a562ea989687a3070c094983f230645dc51382f30f62461a1e0c25d142227cc14a8a6b03860f0450183cb13ee0f4451b8a9114424e043a5960087a317341d4838b263a252cc40922a8783209412e825907a206944f98a6b004a004c531813d153a28dc4f98a6b004a004c531813d15222884094918884bb27cc1c5829514d6009400d8a95074e0f041df83c302d628fc4fb85cd1406070c4d1989911865cac0748891223a43dc4ce825d05e620ba54ec803071605dc14a81c30382462491591f123820ad41799767264d2a564f58a899ec64d52541ca0706422842535ca6b064627ea535ca63140d27ae009802502f6298c09e8a6b140e009400d817d13d605ac7b081c303822a0c1578ee505d63c12541cec905d63b02535ca0b13d70db40be81c3003600940e389ea94c7004c01281c703820b7416d8779027d29660bd8805074a4d52529c5ff038618240e3831306320f243e34a3b959e2b043aa8ad0946328cc5038755146d287e27b84c694335c441ee49eb862662dc18a49e59546030452249e193e603044ff49db8d7e276c41c85830b1e4e5c1b186a493b70d7c1b593970b0e1a92186c2ed0619275e3df886093a30c84c5a49cb89be579a4bfc651298125ce319905692b30294064864d08f1253e0a983250f2e0ecc99445498ace15224a5ceab03391b3e14d86ce926b16b420393a30b2a14c2497c5a90186443247bc8010b46232a47ac3ad2e265caa00ec01d1d6123ce2e184e5083a1362115c22b321d23c635c88e291df078c983911e91db1efc3dd80a491d757c497b842e91c70e1cb0383da8e57174439542ff870a0bfc217489f90fe4c2cc36489b8246496a433c5332d7214ba430c5d5106508062d885cf0bbe61943b89919135a57b40288200909b21fc98597b92672204a410c889223d1fb62e885b1106e051c41c47dda276447a301c5a50252180a3d9c031040e017499194908ecb193c3a280a48e8700cc228805d1e191d062fc833b053617ec2f782b08dff3d44ad584c68dbf5b3cb3a46c38746628cc6393970d8e02920a3c655272e1a6c0a346798f663c4a32cc07927a5032634d86570149016602c802d0191192e34587f48c8f0e1cc71400b833e5ee40058edc8c87102c06984c08c3b173ca7a460d809a34fc20c8631104502ae34e80ab0921005600a93108c170054c3b429d802a0a722f5c0152b51165e00a96be8b130054c734563802a5cfa2b0c0152e0d14de00a98d2825f00540974523802a1d9225fc015300d125e00a8ea888470054aed437b802a61621bbc0152e190c4600a9702860700541bb42ef802a5d92176c0152b9d0b9e00a8ea08587005478a42b3802a1b0a158c01529d10ab600a86fe84a30054a574245802a5a1a110c0152d1d080e00a968283fb0054b4a41fb802a5a020f8c015276506ee00a95f4835f00542b04193802a4f920c7c01521f105d600a8820828f00540a340a5802a182a014c015005102869e685f9092102563999416811b17543d888328107020c8b284cb2545020e26484cd229901de19d826a80930124abd4075808e104a035d4f9062e4f6a02fc00900d6) (ReplayFast.packedGroup 6 0x173c1c2801b0b5a14043bc930f113e157409193b711ae0bfc3a6984f162d0b2e4f9800b146e0b2c1d783ad04aa292a529c3a9075e29ac0b38b16949727dcad28a3e85970c7c1c281c703820f64bea88d70e9621fc98597b9024664644f58ae705c60b2c52595c71465292e1c283d911aa4c045338b3114a5291e3a58a64935b591c2ef4255863e002c4f9838504aa00fc19d87b10fde14645898b97075226b497d8b86935b002c2e789f30026009478889ad15f604fc57345198b560c7c2e783850bee004c0128a471e2226b420c813f15ce292c1d782ff2faa299c28c85172515299e5a383fd1595292e5b083fd15a5291e18f85ab141628fc1d48a47159909565258a37001627cc2fb8013004a182412a8a558f0a04f4c8c89ea84ab0c7c1c281c7038209543e182cb158229f41ec97d511ae1d2c43f840305c50b2e18f839b145a24dc4ff42558b560c7c51f83af159a0e6c16582cd04aa64645b399171595292e525831f07ba23549808a53947e1724b0e4a4b863e002c1e98013004a1f0c598834514aa26b409f8ae71496268a4d6c6050bfe17dc30485ad135a294c3344a558b9e3c4430285ff0bee18243c182d30b5a1404334853114a713e414e42558b4a0e140e097d507b244346a1825511ae21fcbdc81230a2e2b9c9038235159d289e43f8a66939b16ac1c283db11364d024d0c5a525e5252e39a8256903b26bc4f6881d137520be06080c3158d0c2e5708a8501d227320a8d89b2a2105361cd83fa80170c2c4f98a370b5620bc0058ac1146605341978a07073627fc0a881b9945a53f44d14151963a280c97a89a2829b28dc18589f3105e002c56085ab029a28c41cd89ff0dbe268a0a6d785264d002e012801b02da0e140dc8a331342289c4fb83ad0b8e294c52a969d1a86252c15388d511ae05340a8888910fe002a529ca33063e0ca45298a0a94ab16ac1c28a55132228c44094a55870a237cb4e89f6948f0e6c52a4937af0a24da4f5ca4713d65c9a573c1c7038252a252ac9ff322e28b2185c3d3036e20bc18585d12c72006c0128a5502e23a72185c82f079e18241e9803f100e17dc2ff81c702fa165c071801b004a0c2cc344ad1864e3aaa475c6eb0bc520be51b8a3f11d600fc417831f13e607042d598e931e6226e3a588d711360b82439d83d2ba22b9a1fdc1c703820b741fd82da905f23ac01f89f30bfe070c30481c710e61e3c3e8833b14c60d7c189882f172e16ac01f8a6307362b4c36f89ec905f009400d816d007e298c1cd89f3038227645bf85c515a207044f9803f13b20ebc531839b06be070c00981c500422c3406c90c11e1e068c46a909b260220bc375825f04fe2ba2586c0c113cd27661d783850b562762439c8eb007e27cc439839b146e00fc51f8acd875e2b32439c8eb007e21cc4f98a27161a28dc1d783850b560f6446a93011e2e2b0c97989c0961b2e5c58b8ad313da0ea4c14951095f72b447968b5a959b0e140e381c10b565f54b7f82fe93b35f54af282fe90e7070c19d887291d727cc5868a330c1217fc3e381c311d60c7c439c873063123ae51f83af13b223ac5bf49d9947e0ebc1c281c7038216ac58897d505fe1d2c3aa812315f60b8c1cd8acd0dbe2762588c3af11d52c364f98385038e07045868b97162e2e4c59b83a90eb65f5446b874b0eaa21fc58097b902460b8c1cd8ad32a2227b2586c3af167210bc46a9301162257c4ae18b0c967328cc1948b13161a1e4c8354b37962e0ca45c94b1196fa3c5c5884b3594661e545054b318ba23c4258ec5d12cc12c661048e42960f0e1cad388128fd3168c3a985670fd12bf620e90d28bc30e1c19785e1120d2b060be8ac08a93054c2a44af990fa445a57bc9ed137625344d74af38b7661fa53ec3ad075229f2533d7b914cb048cc8c4a5b81820612525c5f70c12071c0e0878305c60e744ff96cf14b63bd45258a6514ce0ea46a14a5b94b654445b84ad9873a646a560c807079e4d524f5c9eb14412a5e4fb8a3f2d92280a1fac5bf07e92a0e5418a0a94f72a5c3aa8a7a95672acc57940238292008a559c75516a9291e5238af70ea62bfa54fc44f2ab9291e3aa875916d9285657e8b830eaa2e1a4f1c9e313ce1d544df49eb940e04a44f948738386006c01281c702da5fac0b8482b8c0a17fc41b8a4710650f46542951515250f061e88a9e8317070c0e2801b0042603407b827f078a21cc53e403f934600fc18f882b03160e1c1e08af12d3a2bc41d68ad88783281c0c5882b007e0c7c0098025030604f41e08a210b5a0e1c2ff801b03820f7446b887f2616227c76e97bb25fa289c0598a1b126a28549e6841d23f9062e0c58a36905700fc1f28a108ea30c841ee406994fe2acc597403f807e01a4503818b002600944d18a37142204f41c68183265e2bc212dcad907b501a60098025036a04f201fc069036606d4503818b0bee006c012860907c60f844f59355007e1e2c3a8816d0046096c5054069831628dc503838d1056284457c819715e228b403492fb147d01a61c681c10cf22b040348a0a95f328441c681c115f22bc454992fb153e19e45608a7d00d3235c0344af98036008407b81c115f203ac4d14ac1a61621fc1c68ac095f3450487882af22352afe0759750905728444d18a07157e20ac578c9f7036227ca415c38d03860eb45788a3f0b9a))) (q (ReplayFast.packedGroup 6 0x26bc47789ba8e271c4c5278ac48e270a3406e8a4f165a2b6cb268b1f16621c4a527c0dd31b21bc49978acc8de3004c00d80210de206cc4e28ac515b606c452780d9018203e407690a095a7025c7344acf8362002a566c6f114fd2b2e18a83130f8605b2563c7552681299653289ae9587172c55cc0eb26112a261f083e315112ac646a987514e11c4e59786050bfe006c0108adb0e2603e4076961a87df0ccc1f74a858736548a4c3c32f070e261c8af835526e929de07481e7226129b604b818093c717dc304878513c64b8a533c1c503820e8412b4a65a23e26ea52fc399092d20ceafc964f1065158e0eb856292df18d44b74a5988ca50ba52ad7693035294e08d98529497174c0db4a3f89e65f4a519c3a531f105c6008800d02e128b632686292971190e1d8971c8b7b16f4321454987661522513c17d2ef918ce22486328803113c2004a218b5a19a23b2c1c70ec9239e1de88e68ddb16ecc8644b3856a1bb2181c36b060502ae25980aa94371b24ad849ff801238fa46ec0091e3908c611a823085570e3c15542e984be0ba2178c3b105e122de46e88b693ef0ec4be649f38cba5bba1a6c34d1d210ac61e282b08d4705fc35149eb871262aa49cc38112712796194983493c3170cb9849d9872252b249bc0c52cf50bbe19d82ee85ef0ec417b43b987724c5a0ffc00903fd0de61d1975486070de4181489f8baa20ec11588ec91371754476883690e70e949a786dd01ae3c9c16c94b4905f0f0cb32482b8a0a14c226bc0eb09ad1f260e281c7100e0f0c1be4743900a615206ec0dd134518861e6837c87b318843a1414587b2051456d42af86423cb211bc0ed01d629da0d4c38903960cb411b83571e5904fe1c58eb081bb04fc52c81a9055e578406e83c50de30f4c14440dd827e0e94157974d2bc203740d483d311361bc43b0cb1d05111bc62ff86090f9228fc59a89ff1436031487442af835204fc52c889b055e0f2c1e283cd113e0f7446a9301147e27dc59a8f22855f04fc0d882af03520f4c09f83a514b2226c2d898990de20f24b15889f140627dc0749141068a62bcbdf46f1827e29641d38365945a28fc50186f113ed0abe7a5813e835304fc0da8a10828b0edc53f413f8352226c0a28b2b149e04fc59387610bfe17dc3478aa9052219b47628b1f0186438a0a2c13f113620142ff85f7038a006c0e3802103660e641f283e106fa61cc3478ab914e203dc07598c8827f1d844028013038a006c0e3813f03660e647a6828531321cd41f080971c5e0df209fd5e10ec204fc52282af0352226c2fb8013004a18245278b2b15de0d943c48145164604a43ab90b086cb20ac1b281a90ec204fc5228b1f2bc22b14577889b16560abc2d888050c0a17fc3048021092220bc55884f90bb61cbc58d859f284a140459787c7164a1e4c57e482f89c207048ff81cb155120ae0d48a4f0ec2291458f95e1158a445c44189050b520abc2d893970d4e129209fd5e1035216c40e381c1073e250c9cb974d0d4e0abc09f82db07ca2b145278b1f0a1f16a4b8b9116827f004c012813e855f20bc28741a9855e226c3b081a92bc20f4c0e2887313ca20ac8644873855e070c009801b038221cc91591f1040e025c82a487391360f4c0e2882b900a06dc1a4882b068d0abe44d889f0352578444d83d30ec220140e281b7055e20ae1cf95608a330ebc1d58aec860b13b4ba9974a83531d8444d8805296e0c1441581a906fe0e8c1cf83db055e235446d90c92602258c4ff89d9018257cc52f41a982fa0f4c00981c50036071c560837d301a27cc1e583c70352146449b889f2ec613cc04c482ba96e05f440281c5038e0c7c1ee88d5260220ac560837d079621cc51f482b87a6226c1cf8348860b52dc2e9817d0ec20f4c44d8805074e0ebc9aa83a3073e0abc1ee88db12c628fc18289d8855f0094009813d038227844f590bf21660abc57f4305868a20ac071830530d127ae1978a0693b3070486491f113fe030411a8a5f14da139cb4b49cd878a0c7249bc937070a0f6c46a930110e62e34a048aec926f2c9ca048ada8a330f2c1e3851891371dcc01f4519870a0f6c46a88d7260221fcba58ae1169e2d54584963316c10f6656d89c5164e29fc3788b2e8597070c1cb83e11e823cfc9aa42558386070443141b9838e07041cd82da829b0c9c1ec400b801627cc12a81b9146e053416581c3038e070428c89d907f6226c1af83150f8628fa44dc1c113b2226c5618b1707fa24dc5848b31161d226e1c283a9309e226cbea45198a32227e5198329141514660e181c703820fec1af97b1062a1f0c52989cc859728dc0dc800b13e617dc00980250c1229520a6ca370372002c4f985f7002600943048a55146e09540a689f2837300fc12a8a630736002c4f98a3713fe173c1fe8a1b1e2206e212ac00b13e609543c782cb007e0cec51b8a0b075200fc19d831f070a004c012889f2faa04fc3a585188597002c4f985f70026009430482cb0f0a04f4c8c89eb146d0b2e4f9800b063e0e141658a3713ee28cc1d6969d1a865f5446b8a210e96289a165c9f3063e28dc2d589a30dbe27fc1cd8acd158228fa12ac255001627cc51b82cb007e0cec18f83850026009444f813f0a321d2c16697d51fc23f8c1d393548a3300fc0e381c105c60d7cb32803f0676146244fc03f0b56) (q (ReplayFast.packedGroup 6 0x8e35880228bd757cc27393668bcf46e48df853d23750cde63f8c07025232c215ac64f066e046c16841d3856a074a2c4c73b0fae484a0e9d77103a51586315869d0149002e0058a5e8a6f002c44d45238016227a186c00b0619032600580c88a33002c47644bf801625620a3c00b028d125e00586c28847002c3f643fb80161d0200ac00b00290f86005860a87a3002c6f143c1801617aa1bdc00b0b110dde0058536825f002c097436f8016148a1b2c00b097d0c5600584968623002c4f9430f8016108a185c00b06f50bbe005837685db002c17742e980160bb2173c00b05cd0b0e00582c28567002c15942b180160ac2156c00b055909460058250848b002c122422180160882101c00b040507f600581fc83f7002c0fd41f1801607c20ddc00b03750b2e0059334835f002c0d7425d801625d20c7c00b031d05d60058174814b002c0524029801600a2033c06728c50956187881e846f014cac741d5890e27820e3c6f90be907162e793aa8387072c88541c1a3c6070492182072109070610a8209207d06e646f98f2831747b48288207244d06061968f2c828b031cb91911681bb59c442292c108ae41e2048c5e7245647c4103905480d30814923403fa4da48ac10491f08063490490382072105009635c80238b4e238a00dcff3046a4232009c8c52eea4794107920e8017268c00980dd0016004c00d80dd159d006e0098025070e006c53583db11aa22240c1963f15e100862e78f108027008c00982851421006e0118013038a070c38283cd04fe006c0108e8901ed009606e8a368027008c06e86050bee070c009801b0382009401883e507c61f2414080970dc206047e68abb15461acc55b40318046597413d86eb079a201c06e823701ba17fc2fb81c3038200c459389c5165a29fc27380eb109e293c88d9131158a0e6c01f8aa90d1e1aea018c6050bee004c0e2801b0042002c1fd85610dc200fc0348031012228da07ac0eb01b3172c50c40318bee18243c289dd1526285401840918bee18243c286b325c645bc4f180eb14f501a62fb86090f0a26dc51d8a73006303ac8b9402581ba03640128b2f172e2b3c535838707b6235444483c0804b037406c802301ea05140c5803100d20f2c012406983823c6c30285ff0bee18241fd8311001600fc3c28a07165a2cac3aa9216804b036401183c500d2070c0e091e50026006c012809702d61bc481891a123e2083c1a3920f0fe2024490c418b81ba036455d8aa9303e2ada018c0d9004603d40a281c30026006c0e381c1031600c491585e729be5264a0681b9150500c6011822f0bfe17dc0e180130036071c0e08097118a411434786910fe6527401887d3007e0cec21b8ae72496490492682a7144e4edc30f81d5236e22642a093ec8317008c07a85ff0bee070c009801b03820814103820904aa0f2c1e2825d012e231434787f3293a00fc5739093276e407c179818b138109762ff85f7003649b482a868f293206e401f4255840e036401180f5028a004c00d80970c0a17fc2fb81c303822314733868f062200fa0a2c02301ba070c009801b06de23747a08145040e2b4a0a2c1c3038a2aec55498f3159e2ac207ac0d9052101a603489c481b3008c06e85ff0bee004c00d83e507c60a040da809701b21a3c12a825d13662aec55194fd156d008e2ff85f70026006c1748023062a0f941f181b50366025c06c868f04aa26cc5528abd156e5e845384023828a0ba401180dd06160d9416580f515b50d960a281c30026006c0e08b0507ca0f8c3e48a6d154d03d60a2802301ba0b2c11b80dd00460ba40a2830b0596271430285ff0bee182407a8a7f01d22c9c30285ff0e1a2472165c01b004a0f941f181b30f920b2c0b58f6105d63c02185ca3700162b3c53e83d3070e0f6c46b930b06ca15d42d385a307c20c2ca8c8a8b13a623d4572430b870e0f44185930887c318242fb86050bfe03d401f8a830f0a0d14518913f10220c2c35380d714cd0d961c383db11ae4c2c00588e326821a9c3a58a67031a035c573803f142a5454559431585d20a3a0a2c2e9028a0f94147414581ba05140d98237959e28420a2c1c3003600940e3814507922b2a0a2c2e9046e06d40a28af70a320d9211bc6050bfe0ba430485f701ea03740e181c7001605141f083e3062a293c3c7823710391bc61938a0a85d3008c14382e914210fee0bd83a126a90ba61748807004603741fd817b07422b049aa83a707921bc41c383db11aa2224532802305d20fec1d08ac1100e05ec9aa83c90c1217dc30285ff01ea060c50189fb03862bc453b8a0a8de318242fb86050bfe03d40e189e715d22aec54c8a7716250fee06e800a85d3008c14380dd05d22cbc5768b970a32078c46b930b00160fec5b085a72682238c3a586a714ce06345738b01120e00fc5c942e980460a1c50880dd146e037417498f311aa22245678a9687f7035c36a8a6685d303744f39779137508c62d68aac81b3298c01f402381ba18142ff85f70386182437880f50e260f941f083e3149e2b344f389b7135e26ec400839102f20edc06c87c915124d544f68f4105d2097c4e080232e85036640089b700260704010817b1e363d8406c89a91d2a0fec11889be959b1bc430485f70c0a17fc07a871307c20f8c11b8a4f9d7a3afc9aa47138de2037438989e7138a) (ReplayFast.packedGroup 6 0xfac4d449b7837213a2462c1b9142d0d661a9819709260d621a9c8c511da0d4a274c4e909da27224d9c3e907d6137c2e489bf2be50d4e0dc83e707d62a04274835313522a6a1a9c1b9150213a44628a430e2a124c1f483a5136213ec44f8aa10846128c1a9962b14f25024076946f0cae452a462c8c5134924961f383eb1249268e077819e86b30d640dc8a1d134629a44d98a6f01b61c5427d49b38e2a27024d1ca39136e26cc2e589a2936f1c540dc84fb01b526ce4018a40935f1dcc58149a38b520e141d6817907da0fac4d744a3879a108a1acc1b906b225d44008387075a05e41f683eb0b9626ba1acc3e707d62a045438a4309d224920dcc9b7037213e41ac89bb09b627742798b51093a06c45304359936e06e427c84f309b626ec1e983e707d60d644e789a313de128c4f489a9870e169c4f044a387ce16c41bc81b1137226ac06386b50b52128c48488872509268e2e489d286b306e427989b71376227c1ac89a91366268c0d88a6e934716c44db81b909e60f9c1f481b106f2292406f80c5134526ce0d88a56935316c44dd89b7037213e427984db07ce0fa40c1849d13520de456480df0182268e86a846521990d664dd889f136e05f40dc84f909e60fb41f5835916ba2d8c4008387100e27cc52b81770b5653f456489a30e9a19e45a68b0b0b860ea44d7d5630b01268e4d98a0315ea268c0f1875b135d268e2d5817710020fb41f588d511ae233443f930b0b865ee49938b4d02461d2cc8c89a294074d2c197978493e706c44db4359937626dc0dc84db093a280c1c385a713e506e61ac81b913f1227e1d7889e940f174c2ef4a03836229a20dcc5d3037228062d885de93530e144d4849d16c64bec5a841b9837228e24d9cb57170a2316276849c8c07292c2ef45c18eae180a0dcc9a5100226ec0dc89b302ee16ac46283af25e628042e097151439170634589bb075e0d641f683eb1e2217042e988cb14ea265cb10971e940326ecc0f8a2e918b26944d988c513762874270849c918b16bc46249fb85365dea44fd5f32632227a4f9c3e707d613b44f0c6b12bfe54520dcc1b9136726dc476c1b113e906e60dc8a2111d926be585933115c506e64dd89a503720d644fc8a35148205f44038a231dce1d4c7d789912e4a282450088df03c61d6c4d948ed936e26ec3898a35135e23b451147138ba61c9a180c4070e261d2caa399450d4e0c0489441b986b227e40d889f50b5617244dd817703710bfe1d7838705fe291cbea49bb942606cc4dbc35913f1227e2e483e907d61bbcc3d489982ee237233ec1b3036a290a1acc1790cfa227c4f089c713e6136c27984f9136e05d459085cb113203ac56e819f079a0d6421189bb074a29424f9c67d113e036c52049c7938e05d44f749e18cfa0fa41f589b701b6136c27989e101d6273c2e58899137a0f34b2e84230dd60e941d184d1135626e4c70890c93cf0e9421149e1875a067a24ec3e707d65d2c2d4849c833f0fa41f585cb2792067a4dbc89f148126ce50293311419227e4db85cd07d20fac44f84db09e6273c07589b2913f26dc50e89e1134a19f476285cd07760fa41f58a0101d658fc445888f10fe4e4477a84d313ea139c1d2889e93c319f42d885df0b1e16344f389e1144527b6c80967c93cf26dc50e49e3ae9a0e940db49e19d8a250cc0d92eb2251277627c89de936f26dc4d249d387d20fac4e389df135227164df983c938317341f483eb14c2137cb0b89bf8dde574a4ddc3e707da0fac2d480c3119a21f447f974b094213b459449b781d61734b6e888f27220fa41f584e109a526ce269891311265b7246ec3ed07d616a4061957e8cfb28e433e83ad070e5c4c33e83ad2c7e269233ec67d142606d44d289f50b96168c400817907da0fac47b88cd111621f4b95967511b9233e2d78aae8cfb288c2d6867d0b96233c462467d87761734509880102f20fb41f5867c919f13cc27c88ce8cfb06d44fa89a50b5619f4b1f49af9452159c51148cf919e26a64d48b5109ce273a4d4c4e109be277a467ca1d100205e41f383ed07d6169c46688ff093e1ac459481b5119d268e1c398ad13461d4c5a486b116d1268e5c2951516ad233e46789758b56169c52b48cf900205e41f683eb119e4e444b2c3e907d6134426986eb01d6129c4ef86ef13dd25663589608924b1ac418348ed87ce0fb43a985a326fe3b9a46eca05050228020dcc80107da0fac0dc8580918b009c52047418e822494c84489fae9a28ba44dc3c9084522662e580ef07d20fac26d84d31226224c88f484f8bae57b2422c395278d207617987b290230bbc0d647ed8536568417147cf92ca256a3e4c3b12c691e161f583ed11951d062bb85750f261512389c5b52e4e4c9c091898f2f2e541a382c68b09ea120a085c487033e222c447890110da4e44250810b087e134a378c72126ca590a370c329064a31f2350cc87064232a214ed8fb2f61024e2d880db0dc20a74a15800f0d42207c1d1809328491a862e888072cda02c214ec5b10ba2201c9cb881b06be50943bd87690162568c32a86a105391b862d886c30dc25db420846e18b621b0c9cb881b06be0e7c31887cf2b451b0e25a96ae8d77087cbf4469d8a8214f48dc460ba4820bcc8e646098c12413410391ea8c13081410590288c0b013cc3045ff844609fa2fbc36926ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147428d81230e9628a450482fb06a10d661ac8a4087d30d6407f83e90b9a171c5c043e986b20c1c0d980ff151e17145504359860e06d41ac4351900605dc1f4879f1419024e0498a1306a206d4520835983660d644fc43e987da0fa4476435982ea28e407f8a29100205e4395878f0ba206e41f683e907d6171c50b89f50b5616043c28893124255342a28a0d2c7226ea1a8c09314260d441838359146a288cc5981b903660fe42d58b3d153627a41dd891887f305dc4fc880307da0fac2e688cb111627cc4d24359860e11840dc81b307f227e41f481770e820d62230c0ff14510fe62b48a1686b3200c1f683e907d617143c9892286a306d44fa40ff81fe0c1e0498a1281ff06d42ee80ff036611841fc830714de19f43d989aa860f06cc1f383eb0b520d4418386b90e2626e44d889ef05020eec1ac43518b5205dc0d983ed07d60d444f789e913be26c44018f4d2bc217343538a0b13710d462d481b307ce0fb41f580c30942242448288871d620d4424f8a9b0b9a2e621fcd12507f1127e0ba849e88c306cc07f85dd037227d40bb85a9124a13a42308b3d150205d47a68b430d4e200c2e6889889d3124c1f383ed07d627a427489b11e9a200c2e686a72af911862d481b307ce0fb41f580c30942240c484890511f6221c758813f06a2118441785e50a5e1a9c2e68f4d153511860d989f90b9a11845c88175172911861f383e90cd611844628a39128628222f2c3eb0b520f9c06184a11212221c09f882f0bca14be4d78b9881ff17740dc80ff0bba06e4297449f9e9a1a9c24f88030b92226433e87b3877626a224fc3e707d629bc5c785a92bc2127c44a8ad48bcb200c0bb85c911b90fe60dc83f901fe14be26e89c887f305d4249852f07f22e244ef871314c10fe60ba84930a5e2c741fc89e9153627741db8aea87f30f9c1f585e514860fe44d845e58bca270c1d983588bcb1c4c2f28a4c8e270f9c1f583f88c170bcca1845e9891602922f2c3b3135117762e78a1d2a4a06e401785cf07ce17a42f283e90bba1c4c7db92a92516227c9dd84b7095212d492090df0b3e153496885010a9e4b5cac6860b240e08d43d947138b9e3c440d981b90e2623e44d989f9105e26945179321148123e659988c516de2da44ea8a8d105e4c845ba471389b6173c78881b5036627d44fc89a5145e172c99089651352290448683b302ea44941a98b1489d3024c0dc89cf1356271c274892513d114be4ba8a690b522d7224ed3f90d190d4e985887f2f72291c99340938372285c04988f90ba628741a98f11145d0d4e38988f906a623143e989bf0a0216b40498a1d0ba605f40dc83e7093a19ac520802f079e167c24585010b5a177c29b84a90a5e1894947435386a628bc1a987130fa619ac4e04353938a269404981b9143a13dc1a9808913f9271627289a491f323e44fc49c187ce0fa496792a928e64a2a47cc8f9134926f63c7892c9347173ca244913875a567a462c56b14451f363b182ac893b138c24e47138f9a231448984f71e22174c4d281b90e2623e450b491989ca2772389c1b907d22a0454784e5253e4af4aea95b30e25244e0498a1c91f313944e048c581261f342e78f111439219e3b88866913f0f9c1f4891886a70f9c1f48352913700bc2cf47cd934a28bc27387cd138227e23e6c1b10f9a283451a889f2f1229023e6c4e707d20fac1d4889f148227d451a874d070a28a407185c30dd61344ab18912893b17241f483eb13890bfe2d582fe86a741c494c950b24fd067e21693d30bde003420a4093812628bc1a9819f0ba2598447c88c513f2127450245a1942e288c2b28a28893b13744d14359934626f20cfc1b9033e2d0c1ac849d15420eb426e89a913490d660cf81b913a606c444d419f8b420d64510849d037226941f4819f09d64af494f89e12baa56cc5478713a59215048e4449d8e2616821acc4db06b206c44fa849d13490d661ac87cc9417031cabf4919a1064a2ca8592a886b3136c1ac81b9123226944f0c3af1351246648c8a430e6a58aa4e9c4db13a627ba44dc89b16850d661a989e114820d6446a98f314710d664018a0b07da0fac1ac89b09417169c4f449e186a606e44f0819e93e7652c4fc419f96862a041d780eb09c2067a4f0c35309d6274c1d789a913f127764d48a9a93a72a844e0c3ad135126fe51489bb8ad228d244dc9ef113629ba4dbc41308220034aaa45a186a62904511880307d60fb44fc81790b421734465888b329626924d9ca170ad628d248cc919150126a6075819e9233226c4d848f987560eb453c48ed8f0a566a44dc4eb093902ae2d9817b0b9e3d2cb15862b0d7e14644968701040607ec8a280ab092254e41fa47cd812628ba1acc1790b9a23321a9c9a506a612744764353837203fe2758a168127024c1a983ad1365024e4db89a9147226ec4db835902f6124c1e983a5137e03fc5208f4b11361dfc1a281b907ce024c5068a090642493a07fc3e707da0fa41f580ff172a2dd433585a10ad6118447c89011232127c28d86a70e9628ca07fc3a5100a16cc0bd81b907ce0fa47a5889b09463c24b15927d250603fc496865b0e7a1f342b0854c937f0d641d281b907ce0fa4b378f4b0ec658ac784862b24fa0324520892d011a57524ddc9b713520d641a983ad03722d0c59e83a50946268c56f49a987ce) (ReplayFast.packedGroup 6 0x24c66c8ec52642231c69240b984ca0e9404984a31d8a0a32049ccd3194a2ecc05c809319b20ebc4e14093997e09942e88825017232945d9814b0126128cb2d839f07461bac18283dd0f6733541978c82860b13b446b88db10fe258cba589b319ed052e6698265194a02e40a5877313ae0abe97d8cd8829732fc1328bb3194a02e40a585b1139e19e43b989d7060a30346418c95055e316a182c3570752340c6d1974b2e42271a0a5c77313ae052c4e592fb1a2e37040768304829732fc0a58bd9060a33f433e8cec829716c41bc8c0d18e220f462d40b9994a2ecc13283a52c561a9c14784a30172387405fc4e72c4902e66528265074a0a3c251962b0d4e597c66c40939766329405c87b32e2a345c65287b3176613b413285b113820a34b8a83a30376297467e8ced272e340c07486a70652024a05ccca504ca16c45d9828d06f22124b8a8d16812728641ee857511aa236c44c888910da258c05c80bf0332052c04948d181d6172cca586ef11a1277ebb596c893bb0b9c41a49db90fe5d2a4ecc0d10051275e1c283811a01275607195a530e227224e9c3832b09273ec63849731460c3c3d7883493974bec70e49c98f520c3a2e2c5050b89271e06286b50479271637994188db31b6436380a493873034b8a8cbe938336fc70d83511a2926fe32e87d09377294c17349b986121d14c0a485781d6215a4d9c6b50e3d024e08787232bde001c3358092856b1fe43ff82b512d926c63539740935f13dcb9d49aba65e35624d4c7212e8e1f9a4d2d8a1223d224e07684e1126121261d788928bdb21242f641bf909206fa4bad7ad11152596121824b06f9255ebe397ba924b249406280c319ed24966d980c11a19215e9788857157d217637580eb0b96217246ec4e101d62372132c26519ad248e434886b2f2a21fc1a78eb08def027c810426597661c4c1328cd90dee1d2461446f7875e1bdc62d97f111ae21fc4ab46f7924a08bc0d88c0d0b560ebc51298f311c64d0446a861726021bda132cbb3070e0994491932f1851248e58e8cd312ca316ca7e892292cb05f440381b1181a25941d48c950cf24cc466a8a03190525964928cbf163a334c273838707b6236c4b18b1d19a623e40718cb30dd61c843378c4284cb2ecc1328c7092af54444914265924a32fc1328b3119a5099607681e311b6258c43688d511661bcc27382650e42043c1078c42924b249461483ad21de316c4ab8c7100460a0c6694749875a0e1c1ed874911a9255e49288ef185124c606188e6924b249466c83af03625c546064925924a31c40d88b1d181a6134669492586a2248e0d88c0c924305ec1ce95eb05360df4059821d1311210e0758d548def1724af9882d2c3a1bd437b948d0e76210a48cc8091d590786b1f8cec822f0f3440382231e4e035c1d0817b022e095c2f996cd009e078208bc17b0742035c793837d022e095a48bc3af075a35623c2c3ad0f092436a8880ed2c611af635e884392ae24322f2c5e5082d024e0498842921b024c49845ed812617b2424c093109121060498840921308941b2482182561fde27c80268f670eb41d58d2e8e272ecc65287130f6606d458e81b3181a3364614994b111621fca8887f68f67334c0d98c29036a30341408c5b01825444441886d157d1c4e652871318e22ecc0d98c29076e06d4606963f111621fca8887b28e272ecc6528c7119a624242d7890d19aa06cc614871319b2174425386eb10422abc659482189de19ac390882112bd24366698909176631c40d98c290e2633641e185d10e5658e447c8c951966310cbc8809f03ce0224337896d207924266388bb3036a30342d58cbf0d6213b448481b3185124260618898920b53940b648178b461d6440b49038d6213b4876871f069e0d2c98948fb843e276247cc5af09e6009a15eca27057a5cca476c4f30601239e5f88edc90e321c408848dda68a5b72466c6d501ae5cea462c4790cb65a7a44fc62309392266074810d10d221ac44489012b925caa382c4070e09225615082ee91270eac6e0484f8756087ca3e8f0e904762a498c95d08fef0a0462d47b3850e316a3c2c3a91a811d26444994a8e830a6c78f45d78672175a389cc712f42334a317c32b03ce488c9fc868f0c4618943138629244a48a490d91db0d621d543a9862e8e1b2394c8188e68df31ebc496467d8b9619f235fc3a3084519f637980ef223e4f144e5460d890e447c07786f92bb91796008850a8bbb0ebc1c197768baf0e5414d8f1f0b6d1716098981a8b6f222c4cb8f23305a1e3c0a488e48b43102cb3e44e98cb613a215cc519057116060a380c90ab114be31884108a3b0e14bed418f8b6e063c40d451b8ef20bea274d3ab086a01e474e44a186de1fdc342985f0149127e173883688c31ed43d580a487f316dc40f881b06c21b5c36282e9061a4fbc18743ed8a0e1d221f5c295064a0bd21f4c6fd13b50f9e36c882286b314042ec855c86a30eacb8a42458bae09140d640d38a3214dc43083cd0cae1c32066c0cd01a600a207cce9d109e01e405782ef01f10c1eb158f4b0d7e063c38089d68573091415c41b98e02023207fc3a50b7e18341fa80511c9210643168a3281270c1c0da809306a227d2049c0930a1a03fc0dc85a086a30d6404985a502ee0fa418380ff07ce0fb41f588030b022334443891730a2)) (q (ReplayFast.packedGroup 6 0xea40114a9b8706635c1ab8a92953357bc60b437b98c22ff462798b306f52a5e62e9117181d299628396ca86f7614462c4229878a4f1a0fdc80502f60e941e2829b06fa08a4a3385bf03ee07d41bd81fb14ca04bc36587ec93b327640144a958d6a3462549d117018e5f7211fc3910d72200488b80c710fa220cbd288c9116208fa547c0c10396428a306c60d18312a36a7e8d109517447c60e4a898d621ad46304a6387ca024251bcc79223e30c251aca3514c50f6610383d8938328dc34a42d585aa27024e5c39b13951f3e1e987ce908b0ef44224a3f880e28fa418c655106128561c08a14950f11a4a854a8380da525a1fdc3c507f522de1c188b69503184c54f44bf8d3612fa430c861011929fe1cf81fb103d29f62ea8c2f198a33843d88a1290c306e437e886094f70ccc61a4a79abd6307253bc2e30d4e535a53ac3ab182a331c7968c6294e72ffc538c3fd18ed29be1d597f094db313488b8bfe94d70314be1497d870625f2534cc750652319a533d7b50eee0292532c12f07e90d660b387c306b1298e5ef80ef178d29860778bda94bf011c20c4a5d8cfa2e7a40ec64910391b66402962b0b7e1b6252bc5b5081a14c2528c0ed01d634c236cc2550db114de1e18536949f0fac6654a4383ee290a332c8070cc90cd628083348b07160ca294a4d8baa54ca524c48108f6189c9864a47ae8264da521c7c5063102662808a4714860262523c047008614c2521c06f00e657b2520d439234928ee0758c1a9473194c3484a3581d603b469a4a338cce3ffc3198ffc944728c42ae406988f201a42404609a3fe18248258207243d182610890368a2b18245198a23146a08148048515206928d68128515200d28ce108820b23c245ec8ee4609946628d43048207208e14548054a35a44228d48c14a33946645f251bc7b502361a4251ac515243528ce8f5851523cd01a60239906807f00fc034820d04264792034c069241d28c6aba8558945f1b240b44a298be617ec3484a25aad6157a0bfc17f27c11b9ea2386e69447182481d448f844e00a4247802901964f7a50ecc7318f2306c4688c6c942f0c9caf44a15871a0e2c683486186de2182509c48701de3a9a508d3211841283607580ed1a59282e23c8047090128262ea966082d30e6c99d416182d205840c94a058cb6193c24049fd8266606a41ec781107927ee280855900fa5122430c7b10fea1a2c43049f98b760dea4fac7532681211e46b884693e70c3c29149ef8f860c624f4c5012d21218628085d50f622a5443093370ab1210e3da88428dc32f9c370413f998e322c09f8c148dc31b845f949e1b18218824ecc17f2fe90f9e1d1876f07cd064e0c980cf00510dce1b98bb093ab5634b0682568c43201c11186208d4327543508c8c93af5bcc41c49d58d4232641978c7a93a70f3c2ea95330f8622ac0b3827d84fa271a4e7c33b13f527362c295568dc32fdc3ac8be48d431b8435049cb86e252f24e3c29b06391b2636d86c90149064e0c9802883e312340f842db85c61fbc16d451f8ea6147a4e1c7f505a61ff24e0c0092f351d7e94084010ebe49da4d9cc9d0642322a344c6830d120292408c3cb102126ae283855c924b02842cf4917a0f2458408090d890935a2c50d48438a020dbc230883d881a64da0c9c19329ed1ece007814307e91ea614188728197032c4ec4761aa5611fa2f2c07900510d561748eae855f00640068142829706d4049c2650126052c4f182650126052c2d884f7140d052e3b082af1766099404995e1029624943d4891706aa17943d98d5331d658fa3d9d5e1124a5c5446e8cec8f5337d46a388dd1bed1d862e980930296329413285b10ec2177a3c2c5a92e2d1d865d982652bc213e465f8c5b181a5d2c441886d196624dc62142af81260994af0876083c316a4b17414b84ca024caf08bb3029606c415781e08bcb36cc46e8d2483c3245c0f0835489af07dc4e643559c3a35646db80c509c25d6a17ac0eb0fc10abe13280932c561cd406d41e1997e316c614815b818a23720a5c26501260e94af08bb31bea369c06281b11a8e03ac2e584e111ba1f841d384231bed024e0498cd281730cbc77a82f510fe0d54aca4093994a024c1328bb30172052c0ad8ec50bca0e1497d89aa82b7052c05c8ca51766024c13285d11d8a07842f2828d055e596c38484e712861bac383815b031e4d7c46d42af9766329405c814b0126099476281e10bca174414684a32cb60e7c375815b11aa235c444890b10fe0abc77a96751aaa15e42ba84e709ad0abe69283ad055d056e1ee815b1a760cbc6ab45e599ee33b424fc5cb13a5078676285d10ee661c433c89d709ce1e140f087a907aa1794548986506be1b1424f47a98f0a1ea4060975d1a760c846a047a99b3e0c846d145e591aa235c46d888910fe21b415780c11dea210c08642afac7e34920f0c78519ee07846808d03111261e20a5cca50172052c6068385055d0f862798305880e11ea0a5cbb304ca0c142738ca5012602e40a597fd073e1eccad280e30caa1bac2d8837907ba0a3446d870712c64e840c7430584ca024c05c814b2ffa0e7c2d88379194a2ecc60687b307ba235c43f8c5b1dea33220a5d5a501c619542d883790ba605f4c3888f907c227543d482e728de122cb4585e50a16520c9c540b9994a2ecc13281b10172) (q (ReplayFast.packedGroup 6 0x2eac61d85a9018657bc24395de90bb21641ee88db12c61c8c42e8789054e0b0416390c923e2493c934918926a64e34470485d8a1a250c1a491f1249e49a49b18e3d0cda4e1242cd65f0f1b338c369c33318951ac6241865108f519f66348a7b18e918be1a482490933256c3e7878d066232a2190cbad193e0d4460342bd94d231a2124d24f21921264931413980460e8c251828e825b09244c94023804604e415e862f1982315c3598baf025a0c82317c023057a1b94317813885f306d40d98ba505f2306a172c2e5018a030c5fe462f8c5e31741fe81b5181d18be35881b501be439417280c5309a2ff2172cb9d018e2e8a15ec139057a0b942dfc1b318490c860da8c0885cb06d45d78cc105ca331c14097a118d90b966048197175e0e5c11783c30ba21cac1408c6d187e0f941908cc30cf220bc1728c91106632fc0f38153236d0c8663685ab0642449465f9593111621fc98597b9264e241c091874b2c223202190ccc1187e19b43e98c6d192220cc31742bd857a04e40da8bb5181e5eec43e8889064215ce0d98c2a86430a0488f8c7285f32ffc63a97bb0cf220bc43e8c670da631c215ec13905f20a0409c81b506420af45ff97a117390c861908c1517fe2e7425380e90dd6240a190d84d0cfa2e9217cc3d3036624f4c268b9e857b2564b348984827304e46728cdd198a2ee40d988d1185d04e666e8cc5177206d460985a9027231845449675071e2a4c43e835703662224b1f8c2e827333145dc81b518260f0c1408c7702720a4e0d98c2e827303a406189231d99008e01188070272331466e8cab052619e46708bb9057a30bc17c8c6115122a6c19042f985f231dc1aac351064306c460942f982fa06c49988c1319125d2c19796ce857b33745dc8cc5075a0af463080c52eb90af65dc8cc519ba19e46708807075a5c54609817b0cfa172c0758c7714324cc41978c88852732ac64d83a9198a2ee4b8a8c13158a2ee464d83a915ae2af209cc3550272008a0ebc3ab11e106663aa832f308504e61c3813919822ebc0eb867919860be463681e30756235446b88892616572c65e8199184a0a4c33c8cc30362302455682bc833303a4ac98199197e05243e189a285f304e40eb867919860f246608baf100e0be462b94fd18121b2c1d68859322e62c446b85a3190222bc4908cbc85f319e46618807158630940be81b12662302415eca031901075e09c8cc1175e0a3c2b98c2503ae0a4e62b94fd036230220ebc573184a0f3c1c38c9107520f6c46b930b10fe235445f85d1100e088c0d88c090b56061c0c4960901661a9c15e8cc30652572c5638cbd19020d4c1cd8a272e5232fc12b82930f2e075c55782f8857b048c1d4880701c6569438382e7057a320414a83212d1915ce1c38c910752096a288c17b0742188209cc8070a222ed48778c5d0ae6325c1e4867919b604e4615889902fa06c49988c0f190a5e04ba54139a1de31742d38387075a1784642829b0b7e4cb4639835111ea4d044fa8c0f0b8e1d2c66581393232334a2dfc17b0b7d15ce2b9885d185522666398351110b06c4607485d875206c42dfd715181d15ce1d4857311de31ca2b9c85d2cb914461c39515131e264444288df03c614442b988990b7e306c5d2974b149b06c45ff4899870e54544c7888511322e7c5d1911703622e7244cc3872a2a263c442974b21de2ff4407c1b1183116fe33c8511070e54544c888df0b7e2edc4a38ba08b7f088c1c395151322237c4c78885100e5d2c1ee87cf150a0e6cab0817b17f115ce2b983872a2a263c44286b10b4e06c447183a917525d2c6014573953e307a288c6b10b4e0eb44714355804632846538355194e328435885a7175613b42b98c530a2206c433c8c21195216fc63480e91132240c05986eb149a0994ac9888b2616623c4078c7d0ea657ac65145bf874213b40bd86b1100e088c1148c7d311e26344b195ef187515ce4698ca08a23060c49e8ca7175632341d9851111126012288c17909da1ac42d3880111fe2614c47880f18fa172c243963f094a57f444580b3119657ac2888ca2804715cc2df8cad198e337c6728023075a2aee0d88c308b7f15cc2df8abb15822b160d88c2e95834c845dc4abd91aa3bac6244abb8b7e15cc0c18abb127a4c845d54abbb03e16fa365c1b11849187e0d88b9e8b7f15cc5da85bf036230aa2dfccdd0e92329a2b9c573198e305466f8ce5309a2eea2b9c5730b7e33146558c13075e5c545dc45bfb03e0d5465045739982329c60783af2e2a2ed2210c7412e690fa60a489a286ab2eacc268c04840758ac36585730b7e0fa41d2817b100e0f2421083550405074e30f81d288430fa453f85ef0e020c3220fc41f084217b2556c29b04fa0e6c556474186761d023d9c8b328311a8e983897c845b1ae41c88a92825f04bc0ca4203861a1c043518377040624648f987b3045924261cd817d078e0cec14d9611305e0b74b9c973705aa09444844157912226740ab4ab78ef21ffa1aac3e906aa1b2c9cb4ab387365582558c3392a512abe0a488108487090c4c94aada61621fcbb9427d900e0e6cab0822507920a6c0be973903b2075c17483652c3209f474e4aa986e20d8c16f4909921247ea15bc381039660ec1ad82b6954f05fc0a14aa58dde5d0a551c0c321b1234e5d588d319552a864a18c58953f) (ReplayFast.packedGroup 6 0x1f8465484eb0a923b5c1188ca28423084463b8c4d04420af60db80e30e5e036a110d7ff040602ac60d8c6702960eb4aa687a71112319446a8773057a3c3a108c3ab0422038c37587010dfa06c439781a1043e08843a6809301b609a45dc422184420b4c5dc81e118250b9e5eb8a6a85a716c453f42218756088453580ed0f6621a2134c48701da13842e188b884432e745db8ba7065e3cb2108c21104d20b4c6308221036d0b4e10883ab036e0b1e13487d30b661fdc1108bb9185e32e406280e909d61f8453e85c7029509a638086f8842308446308c1918be06dc10180ab18a2052c3d385491542313a108c1b707560b1c10884db09f20b4c04980ab17720314074826881570c1c05542d383da223c444886d272223544be82d3040629ac5dc42d38b8e37a424380ef2e5d0b1e1c183ab185e2e7c61682032c56031460f86a7065239ac90442118b66009a0f6d54d2b262ea41018bb883af177466340e1818623bc60c40c7818e5ebc88b40c38b4e075a05fc5a9018e0aac796402385360b8a000c023000202fc14081b501c233046078c7302ea337c2d48f4d0d4e06cc6158bb52d92030c445890109490776b6485be81c302fc140817501c231b46638baf2f4216fa070c0bf050205d438780bf050205d40d980fb01c22874076891c81c329745d240bf817e31746608f4d0d4e2ed406281b5181e1e1454b40bf83da62cc3b980391e9a18ac0ee81b50282037c05f8c571812320465e8c3f175e04a454740bf9e9a00e431581ed036a037c3b981dd316605d44068211017e305464580e118950846172814117fa2e8c1bd8c4f18b230cc2768883025221b4851811107ca084485340bf836a0b947a686a7058e02fc9d442c78d4e0b1c05fc5a9222e02fc44142c791a22e720f6cf4d03da00e431581b501be0b1c5d78c5719863024060868f0fc630fa163c17503660b1c6318c1911a22e8a163cf4d03661a9c1e982c7127a30b45cf911709da220c4b18a98858f00e47a6862b0dc61a6c0ba81b501be137c1638c15177616a4bac42c785ca1bbc873400180020a420d0cbfd06a22e8a06cc14911b64d1c74e40bf890e137cadc4001804602fc0008ca7188a31cc1d580d90ee6580c3b88c8519960cb41c083d511aa235c444887f30a2303c0d881a1176a30acb648cde81b3336c6228ca718e6330416380d9176a337c4a381b111aa5f1461542c7988a329c66d833318e60eac607838507aa235c43f974b176909c60448cba83775b244479391315106860d88c2b176a0e8c2d893970d8e0f9c66085d105ce507450940d9976a336c1d185b10ba206ec7a597ff192e4e5c3158c2b0d8e03a41948cc1283a447c509888f1112146445a88d519a60d340d04001817e008c06c87732c061dc40008cbd194231b464083ab04aa30240d88baf184a09c4bd08cc684e306c4612877319020e041d581bb134a324212ac3813119036605f8023000231b412a8baf01b2331cbd086ca81b32ebc6508cc303765ffc6488c25065203a406c4255994230241c2825525f6331a12acca1075630241c283db11aa22242d88379223e3092124c1b1183502fe01183a3094602fc6608ca719be31145da83af04aa1dcc642832d07020f5446a88d7111221fcba58249181d09566228ca70746128c66f83af1982336c4a3971511aa303c444824983625d1461540bf80460e8c25185b1272e00043538ca1198e02fc5d7413994222eaa098cca918225c545db40ff995a30541a88bba81231054007800d0141000601185b10272000404898a307464e5c36381310d122a4407f84970ee61a9c129824f07ea62e423f865f00260c4462583af187504c61d18091152203fc2d89397013e1a9c27d825505f9024614781b1044605ec1d185b1272e1a9c40f880508ca094c1fa8e4902620244317822905a6092468d885917564c846564091874616c49cb825307ea093c111817b0d4e207c3158805012259fc1a486d90d1e0e9c138803f0621024616982c7265a4f741d3831101220b4401f43119742588c6254131874616c440f83f51c9206c40bd93970d8e20144a183770b72149c09883490c5e176c2cf8491002e02bc04b84710296502c29283c503ee0c4418c45258d421f2c93492750a824702238c4250ec2526a232c3a30b624e5c353881f04a60fd434a809f1c9213ec06e82fd993e597c65d40118de61bbc63c40018002008c008828e80ab416c3338972802306dc2e9817d0b62628c24b83a315221dcc9cb86c7103e18ac402822307961d0c129824f00aa104420c800f0022180c24882a508ca167c128978f0a1501560db8a910ee605042d89397103e18ac30183cb0ba613ec344805508da6104152825103ee1ff433082fd308901561e5805508fe195c32d865f0ffa09fc44a834084ab0374b7b8524848f328c0948c7c80030a3c0118139036e05f41d185b1272e1b1c40f88050796206412382550c06093c129822f2d621a9c4b8843708e2000442c8c0519522eac61d80c30fc5000686491f120aa49b401b8615042a225c000425585820d22123c023074616c49cb8139036e05f440283cb103e1b1c40c82530d4e091c31782c10492216426f8c0515462eaa123c023074616c49cb8139048e06dc0be88050796095440f86c71032093c12986a70c5608bc26d802309f610dc42e8c051952)))) (q (q (ReplayFast.packedGroup 6 0x3ec27085cb2e8a184444488d507aa009c6258089042e32ec345915a8187079c89140ab81d20eb4af08ce51892174433c80ab01865d12070c1971776174433c95af175203844108bac81c3121c26e8210817f578405f83af018a038433e8c1b174a24bc52640e181c2578406285a710460e1c1d78bb7173e2e840d88333173a27d498f8bb105fe024a070d5e1015a03164a68c770e922e9205fd5e1018a02fc63a8c1b186a2e940d8894717fe276c46b40bfabc20314056812901c202fc2d383ab13ea078c1a880ff1816236c5fd85d1046221b419080892b8903862d383ab2a6a2b1c4fa81e311b621b40d88c171862307461385d1046257ac0708c2282530eac5dd8bb7173e187c5d095a501c62e744a3878f0dd6066446a88d7174e22cc45f8aad13ee2ea2062c3ad018a31e463b8c750cfa30d45d285d10b4e17846a189472e2a319463788db17fe08c4af5886d18d60386059967a818b23bc06240c7864e3262062c3ad177233946708c4901d21744199911f0187223c44488b511aa0f541a787c904ce326c3758928817f0d4460840ad97720d5461740ab98920c9c64d406985d23c4a012c00101562c740128ca118ae2ebc66383af187e01a40568c09017e33142d592f2817f315c5d78c090182037c61f8ca10b621dcc0948c81195e027c19681cb028a02243538feb1fce3ef440d40ad99422c7466383af015a3314c7988d511121b2c65083af2c7e2eba056c3830ee658ac64086a7065a05141ea80b311ae0fd445788bb02460ada034c025187e328462b8baf19860ccc4a388d710fe01a460480df0182544477a8cc5197a250c1a490c880d332846618c3f163a331c4a388d5075e22245d781b12c7e3092012c02518a6234c2d880251756314c0348c05222e220c4368c3b126e04a464f4069804a314c5d580c5163a32b40d888dd1841009605f802518c22c7463183af018e2e8a012c0bf015a2c7401280c3018a04c41d790ef189203846098f2d222e060418f83271106322464d886d139e0a6c1fd8937302e32e427c868b156e5f5c9d58068826303141c18ce51896305435c91172f4a2a4c441874b06ae21b47968937063e5f5c65d40c3817e2c7401280c5018643bc09840c3963a3394ada88ff11125d1455d402597762ee41d78024817f02b42d880bf1746030c1728bfd02525d2c62a888309d621b408880891865030e3b98c4f07022c7463183af174606c460c8c33065a634205fc0ad0b62030c09f812905ca037c1d78773029602fc6008c3718fe445c5eb8936825313e430140bf875e200c3b985b102b61a9c40d98652b76050405f81cb217d02fe5fd8c41017e04a411990a282b705142878bfa82971dcc5ce8ba703022e8209fc773036258ac7a586a70e960ebc09f814b018a30740a28c168297056c09fc3af07062e9c09f83d5065a2e8209fc38311ae22bc45d8ba1065a072c15440c3815a1dcc58e8bbb191603140618c15027e220c45881a91895030e0628773163a322c0d8962b18621a9c1d68145189502b658e80ad0186318c5d18c61075e031e0638ba30e92203a061c0ad163a030c0d0814a83772e741fe8bb882970ebc0a598d721de304a0d0c3af2fe2235c985894517720314098c1b101c3237461740c3977643bc67240ad963a030c0568c6317460ebc07080c7ae2a2ff2056c0c30b62031c0988ab5075e20140d08c2d1822311c0be8f2d0f9e0c9c1cf8c99272e08a405688aa83430b9406f83af100a635c0db8e9517f60f2c19990c9068e0d24455829b073e523a0a5c3af31ae2e72098c0c301c358ac2e785b10e6a177a063c5b1163a2eec06280c7163a0e0c0d88c31075a1e34c6840c3963a024c0618c6318be0ebcaf8899f11be251c61940c38126030c07083af029604c2070c09301860ebc0d880e1185a052ebf995f081c3024cb1586a701861ca4070414592d60cb445785fc81c30ebcbd197f111aa235c4449301115e60b4b6e95f11e4605240728bb7188e32643c780c512d64d640fd8c86818716c458e8bbb018a030c063cc15222e220c458838318961e347968357306e031c35381cb03c1030e0628b1d036230c41d685c709c20bd2055c0010186315c6508c6d0156075a061c0ab018631a46268c79075e0384c6b8bfe81c32e940628c7911ba0922061c0ab018632b45d586bb18a5030e05580e10442030c6318ba3134e203a070c0e10342038417280ab043e06ec0a580ab0b6205143b986bb05ce04fa0a2c6bb182a338c53a8145065e1a9c0f0d399191506ee10f83ab17722e745dd85b10b52051479688030d4e0aac9cb839f174d03860d880ab01c2318c60c81bb17450386055821f01c20784bf48c3083c3031410f814b2c561a9c90488ad11125b2451b414bafd23392070c0ab1776071c5cf40ab81c2328462b8c6d175e0eac10f80ab0296309407181b10dd62434604414b90020e0c10f80e902962354537414b85e25e541e48c908157328462b8cc5057a3314bff820301563094648814b03da1e9c4448c8111aa1dcc4be8329198503860f080e118d231348778ba481c307840708c532c9a2eaa070c1e101c208860d086b9028a59345ce40e183c206c40704211942651c43d8809283c308446298c69175608840f08c0484432eac0628cab0ba25ffc10183a501563084646842302960edc07485c7058e) (ReplayFast.packedGroup 6 0xc86280813a862b054c61c43118be617bc3e8430d825256ba183c6b310290bfeab680a485fb07f497642f98762307a17bc33b311506e6bda87b10372023437e8a67014a1a143fa42f18cda1e5c19587ea80d701ac0d542e7873e5d32172c5fb30950a963a382a485a713a49029618858f1a9c0b442b78f2e0ada15ec68728090ae676e9609016626c215bc8bf11660cac4fb82f70f910aae2cd97de85532424149cf17191909c61438ba284d3185c35e4263881e103415c4249844a53da11fc333189108f63d6985e8477083c884423382a6604cb62422d852a079caa68153302508ae2d5991684531a9cb964221898e125420685e884230d84a894203840608441068217207d0846921820b2109080e935904f041e48920fdd07331be111c83241ed80a210520f5d07d2596083c91f41e980fa05b20f0c655014904f6006813c83bb087c3c983b883af006400698e483ab07541fc86c50dae1da4187830c83ab55cc1fc818f0ef61c2418641bb891a00a20d4c1a90d8a1b5c4f985190ed60fb20d4c5bb31fa55cc4fc877d0e12148a0d0c3cd30e2068418a836103520c3c11580a483531d8c42541a18bf21c244ee41998d46447a0c0c1e903d617b20abc55f139a03249cb414b8a320fb20a2c4ff0ace1702094c0ed1475042e5fc8153180504261c9839117f903fe27f851e81c30ebc37d95f0804b170cb31401d873e108a000c001003a0a1c01240c5a8d25caa012c01d00020a1407f8025036a0314070810902b6052c10f83d3036624f41168c2e821303840d98c190216306a070c3bb0212038463b8bff174a0e4cbab40e18b9a03845fe8ba312ae3182070c157177203845ce410985ca20343b98f4d0d4e042461a8c4d14da3194b90896a82130eec2e682e502120decbe38ba2818b051409486790189009601280ff98ae31b410f8baf036a302407f8cc70302222c0ee4181871e030443f88af2a2208f4662814d8d4e3d3207fc21f094e1bac2f185be804b00940da80ff029a056e0d98c18829b03fc1e9814d0296042e7a686a707a6087c085893c829b24f4538838f043e2a4c35c8292829706cc60d40ff832e173407f85cd02b6052c7a686a7030229b443e8889029906061dd85cd05ca04220a5c5cd032e03fc1dd85cd0296056e0dd8a7302af5cac445887f115e445c47d8c1282970b944028f4d0d4e04245368bff186a220c1c7987311622a4c4b5821d108a3192084c21f029603a4b95888b111e21fc457886d116a445c11d810904c2081c5fd414b843e2e74085c38f152503fe626810b0c19009601280c5818a06d40a2812905ca0f0c0a580ff1dba21f4444911f029b319cc028ba482972ff45ff8b9d2c9a304a012c025018904a66318c79182a3394070c38f0d720382085c4e1174503161e981b3036a24f460c8c1b028a0e3c10f8c2f0d722a4a012c3bd036a0b940628145004a03fc76e88831162042c6318c7911f62eea085c1b505ca3b7443e8889224a09942e3810b223e3132085c807036a0b9476e88871322220c4588393077a1ae47ae874b02160a6c19c97e31f9a5f92085c1b505ca3b7443e8889021604a207fcc6101fe2be20a2c1751e9a318c63c8c150d4e0e3c070c21f152503160da82e5077a0f4c1bf8399072a03842d4818910fa221c444899101fe031489287130b8e042c62681291eb9042eb95810b174504a617c875518c9042e0bc8197076e087c11f8a8a81ff2ee46728c7718c203a4c3140e185ca2ff45ff8c111802304c10f87550b4e3522062c17918c631e4645821f076e08fa012cbfd17fe305410f88eb094d0076000802505060072061c0c3064e4fca061cc39065a31ea05fc1572a99007600080252bc200746508c6d198a2ebc07680bf184a030c66180c52ef2331a062d5e1198a0e1c63695a50cf21e3c6488c3f015b190c46a80ac8187174c6368baf01da32840f188d511ae4c04485930b2ba23b9c6638cbd01c606c411886eb181232bc1a988f3012502fe63695e111de3312056c3ab029900760008025003a578465580ad18422eac2708c6901da06c44988c04815b31a4056894d195902b65d58c6901d20edc0bc81972bc232ac2d388010ba203ec24384e10b9658fc3ee8a131116223c375887f11964e4441c97bb09fa134c1af836b0792301420d80ad09f2327c20e810b012602ccc8d894b009e20fc2ad91a50e6e28ca056cc8d18d230ecb2780c281570e4c426401d8002009400e83af015602b460d8ba52e2a2932056c01d10465784bbc8bb881575784062401d817e5784055801d18f231dc60d8c35174a19e40d8838718ce2ffc1d48128803b02ac05f95e1015a0e1c070801d01fd04fe0d88c14803b0e1c0d8801d1126305200ec3ab0cf21d34ad280e301261e3c37580ed0b8609a4c44801d06b6243c5fd8c031182285a094d74b064e532207fc0e10756305c61885d10cf203ec0768c1f1066138419381e707aa448c46a872f137a190a070c3ab17762e7c5d086792b4a038c5d4878f0dd60c9c0f383d511aa22cc45f8262815702fcaf083ad015631e463b8c35174a19e41c38c6715a25d12055c3ad017e038407480ab070e03fc26d84f9090e172cba287dd0c22223c44486eb272223541ea8129026309c462541298cf2023404981d52942323a07fc197036e02fc07080ab070e03a41d681970b66)) (q (ReplayFast.packedGroup 6 0x1f245d683af0f425c5469b8dcb0f9b174c788478d8afe1f3465b8d7f070e0fcc2bf83af0666251c1f7931f0f1a235a3e6c7c90afe3214210c39b070e0ebc21047c98f8a0e042e6cbad0afe32d461182830b9a23d463547c58ba615fc65a83fb9e2200021f9c00107e61f1465b82ff0afe35342bf8bed2e8a222446a83fa8f8b15fc1578cb487e706c4000857f07e6578465a43f38f8a1f2427b8a2107e51f262bf8cb48f8b301c2e98f110afe0ebc5f68dad134238022bfc3af0f8a301c28e857f11a91f1600087c50f924c840d88ec5118e348a3e4cec5118e2f523e2cbad303e06c49908d4e87e70abc65b800119660b9c1f98c7e8f7f31fc3aa8cb88f671efc96f87b325d11efe3df87d50fbe4b5a3dfd2e10fae4b3a3d9c7d925a91e9e24980008f430e1412d478d9c1238041a98e128f0b06d419b476f8ef21aea3b1ca9d007101362088417009a3c422c2c585327d1cbe2e789ac8da3410c2a0901887eb2814b7e42ffb22a278a157c3f5055e000417f84f70e7112e60758bc086c7427484b853f213d0bfe33f8685055e2bccba6876306c60bfa157c2af15e60002157c2af0e523d34af0828887eb1b4400042af8ede1f320b5c72f0119055e2d98027036205ec33c85d1100e1dcc7a5966f2c561d8c27d84ab0972167c1fa8119055e142c0b581568efb0004598825907a60a3a3bdccb5045632e23b5cec500011d86444974517a91d4620a889d0825060e0c183372f72374a3a4c1b1180d1c2620480008df7025c04f807308f10976992863104ba02c424584148d3f1a7c106895080d70a6c1de806a84fb1d2c091827c8a370e5455844038806146a35bd85126d6205a183c5ab060d0e4603c920486ef321c666875919c103663a880d9127107361c881cd0d6e08e20fdc1fb0df60ddc38490668b5316a43a48d988ebf19b419887e68e9320342d48d930eb235b2322c645298d1d1e9fa87f48e8726d48cc4735a11a1c5c84747139b6a2a3470f463d8c7218f431f92328e1b0e6c9a088e30e9629da358c68f0d621a5237cccdf18e6253461546e38dc61c3a36cc6d90df11c1636d8704847708ec8009127040e445211dc23b1ff208247fb423b842a08ea384c6fb088641ea382c40928451c068ff9237317a40e237dc1fb06ee1164220906886ef117422d837683f707ecc6f845f08924a6a37cc5dd309224b2371d49f0db31774adf40d3ad16034a011c39b00451b2e171829b068d1b1e061942718f91a7634e925c8d7b32ac63e875919450d7e1af974e8d7325548d244018d721d7c20088648d771fe44b687fe8ac7158c24343ef8b460fba35cc75f0d72114421c90688d734174222927a8d4b16ac40a42018ee616c42808200844f17441b58223044e275cad146a3885a575432b892c84fb201c13e98db15651426280850902851a8651080390ed214042e785b12c9220142cf84ab0ac21f1430e842509f519f643c88448ccf61444e883eb10fa22243338cd3307e15ca333cca719b620bc66f83b5036658fc615466585923a742ab807d29c65862321ccbb0cf232da319c4f3140108064338200873f0ef419e839505361c341cf95688c5f06d49ff461f89ce4b120e7c0c1039d18662f798088c2f250c642460d99ea1acc689460399f22a5468745f999ba2ed464b8c2b181e25d4c0245edb22a00020dfc1bf119111d623a8047082d12ce28b84b3279615b21f4c38f14b506761dd85cd06a6265c4458f23033a1e3c1f443fd87fa20ea2f5c5eb0bda17e410491bd0a7e49522fecef71f5614fc7c245f9a43a14fc8d145eda4ca082491045eba3d654c48f4406d80da5b9a2f4c0f106c9178e3df97608bc3202440580a48b8317042e245dd91f2000224bc5b1092d17161e695a28b832724b2e45bfa7f250b22dcc4b72b3116a62d48d950eaa35aa2d4c7530eae35ba2d3d55101490d76082902282f305e41c68801052a0d74b6245818e1e50221dcc21f077115fe98095f28a4f0f2c1b281f726b2225418e4525b03a629cc054523a64230ba28fd3211831143e64583dd065b0cb462544ed85021ea2275c28519bd1386453949089bf304cc288cce82ab1e840aa85ec89432f140768d3281df03ac07743fd87fa17da238c1fd09ea130a0f8d8dd0a82405c8cf820f2335033634584f50e0a101c2e2847900e6033489481f130b50c2e36082c32f6e1282077c0ef17b905b6383830b13761fe2037c06f02d90da636b86c50a31055eb32836908e20d7c3d8808d02ae27343b7881e89bb336c0a28cca845b0c8c11642339832072c60b422d876e08b20f3c1e70465134e27495a4894b15fc26843c38b560f0a119c3b3046503fe2d180fe87fb409c1fe44958eaa261a243c00912c9052e2f9814a88e31eac53242a5823e0a92124c0cf049111962c0939681730e1405c44238b4627d21fec3711371074e37785ea807700ec0e943df90a60f7a1fdc9471afd0fe632d94c0857b17bc15e43ed9e2e4bdc3a8430386061a92026c04d2e750f9e39e98ce8557167415543c3872621fc9859787030d0ec6b548738874f0f140fa89c6874714144fe439f92aa604202ad05b00aa199c319861886f7312c1938c9c86f34af48e4853f253d0dde22292a086b71614b02435599565ee46024293852632b2131c50102fa16d4332848b04c50d468b492a909964af21a6c07d05a5) (q (ReplayFast.packedGroup 6 0xc72163c6b101bb0374241809a853f002441f958d0952069a121c41d013508a623596ea83f72f4c5e68bd1179603845e740c7af3a07ec0638ca883f70ccc1958c8c835f12040fd809a831301f4902418388fa100404d416580aa026a057c0af0bc904be1ce812e817f16d42d5839310fe4c2c05581892c121654114409d8b9e14045108bf50669026e0b28c9f0366026c6118c7f013a32ec0ba872b0f1e02fc65b8643105e323c132888d187902fe611809b18fe0b1c6038183013a32ec0ba8cb9175a544462a8287196a1cac3c787bf2696262c428875f187902765d682c7180e060cc288cb100024c8465a991509ee32e476e95110166315436a973b0e4d026e04d8183013a0b1c603800119622eb47628ef518a9027604d8c23013a0b1c603818319622eb477a8c55050231acbd0828719690276611809b013a0cfc3e982c7180e060c65c8edd01665ee4091839502ee000465d8cb1175a190c2d785d10e5620bc88887af1dea323c1328c55048655342e384ff0d9205a44ea888b303223da04ec2c7180e060c65c97b902460e5404e8c8f05360ce42eb971b0e5632ea04eccb7058e301c65c8cb1175a6014b2c888a8137250c65c809b18460ce414d839503060b1c60397b90806048c65b82fb0a365fb43b685d7184632ec253830f145a5b9425c98c881370b1c60381830136048cbdc89431971026e6118c8f076616b41ca809d035e32ec4a182652a9a02fc44886eb133a0a7c3bc833f0ffe14cc29a87f905be0b845548001023616143b2809b2ad90a7e65d95f1196d06be04e8c23058e301cc8c877f1972067465d409d8b5a174439584a7053e0274c8c8a210a021eec04c87810a6214640d7898301f65a2cbd58bc11d790a7e39585d10ef20cfc3938a530ffe000427b86d8813b1cac1ca94570eda0a7c04e437f81f65eaa0c1c465030605d41bf887d11120fac6ea994b17c10fae0c185b102ea21f4980887f300632dc65d8f230b6e1e546474183830606cc611887d11120fcc43e8889175a0dfc63f83eb19664494c028c8e87d7129c4038bad2a9a564c6478c6b06722c7413a826f0d2a30f404f867c830721f444481b3184610bc4178679030609921bfc87d11120dfc1f58465032e32ccaa68c8f0cf20fca232c1b318450fae1bf8cb707d632e40ba8cbb10fa4c040d98c23321232ca1f5c88713220b1c9a58c0686ff173c1638c070716221c4c88881117a21f4444837f191e0a542328cb7064a0fac0008521057632c4091934b144214049d88bf5197114863a5875500722fbc0d998051a9d1196417887d111210be0d983f3984632ecca58bac86ff173c16382a706fe0cf43dc87f90ffa189400085af0bbe17b42ca8599310e1404c528f4d00163b14b1d84b50ca6027c658851518790dfe0d98c23054e0dfc892887d19760b1c0a08785196e0fcc374874287e70ef47a680390c561e2415183e52b6d0dfe65b8501144216b489281b30b9e0dfc4438991058e301c27d83f31a9a35449a586ef1a9e00e41cc86ed0d421da42328fd887e7173c43e8f3719750dfe1638c07110e26441bf83f30a4217342e78501085e17b619e87b914461ff22e6c3f3101a21f444482650366308c5d6959318d62c74ca58cba8a430fcc153888112361e142bf82c7180e16ac0008cb1196613dc3ac86b709fe1a9c29083f7324115fe0108000885f4d2c65b43f38bda32e21bfc37f07e60abc65c43f386fe323c14a82c7180e0e2c1538881117a32dc19283eb07e61e143b18e0487e732dc1bf8c8f10fa22fc000991509ee06cc5108d4f129e38321bfc7a7101a323c43e888903660dfc6a5980517d50dfe444802104ca5534611433793be5f62163c1b5193e05961f98165197509161d58a6f28f627120b2c77d02c907663b5828c83772cc4000416582ca31aa0b6c49f176905965d68165093e05b20d0c9e7036d060eaa68c8e82cb0fcc65d8c23163a05b40b286790342323c1d481b10ef6301a0b2ccb70e922c7465a818302da2eb4a7e8cb882bf05f42e88807034e057c0b283210375060e58e816d079a17440d8801d107220dc37586550e0e4cac1ee88d711b621fc4b18cb5175a301c1c180c1030a0cdc0c786a72b0d05b65d6816d07e607646d88d23030636bc251837f265d060e0c18d2283b32eb40b6842f18460f3435f8ac31971060e323876111a905b60be81b1180e3154017842f02da060c9988c7e8307301c217816d191e076465b83a906521d6c46b930b11aa22fc1e586bf005e174c1e982c70126178c0c197290afe0bbc1228249000115fe017857e830721fc6e98353030515fe1118c7f0002289c14f8a2e858f00bc111879718fe134c65c8001058e5822269c3cb2e52289cb35881083b3323c0b683cb0b820ea435f8b1d070a0f6c46b887f07a632e463f80011dba0e6c0ec86db016652d20b6c2a707961afc1f983d319723ebc5018cb1196e190c071834102d910be1f98cba83430684000442189a64aa21f9c7c518462eb424f8c5508420fcc65c4421870e108460381b10b9910862108c8f0afe5284217457f80020f4c2108c8f11aa4c0478b80930b9e15fc7888cb488430ebc1e9878d0f420e6c14d8421196e1f2446a88d7260221fc98595f11dba5ee4b049327012602cc09186a70e960d4c17180012b1a287a3e4c9471879108621087a18f1a) (ReplayFast.packedGroup 6 0x16bc15584c305361b043668069294e5c2a094cc8918ca30040a88c4e821702a40009915036a13dc0d98287050a03ec0b7826502160f942e390fd21ee04a405981071fea1bfc032969921ea08146248c3320662fea094d097300264049ed81288217054c0858c9b18ce0544628412983363fd487a888b07ca21fc87b820b18923b745fd40fd92aa640448240a9815203a60d98285025102a60da80b7000213dc0d985af322a0a1c14280e9094e0f8c37587290dfa5b8c60c80a9185e307460d8bf92a460be4b8c40a9ade202a426140e9800213dc2d7991501d219a413240e9800206cc14280b7322a0a1c29d80e901fa34f46af8d331a520ee43c7879f073e351207ec0b703660a140ad818101fa33a20c0c15b050a0a1c0009915036603a429d8395067e070cc8081cb00d606020e5c16f12aa502c3d241c3850a0a1c0009915036603a40ad853b02f2060607e8ce719e20d2c675415b850e056a0bcc395000213dc0d985af050e0a141de829b073e0aac16184c281d303a460c80fd19ce4c5467840fdaa2221f460d8c311166087cb2b40bd9ea25474030c061273502de1f281b3050a03ec0e18001322a15fc13280bd02f202dc143828501fa06040e58c5e8303359c6b18151036a33ca07ec285050e00040e199150afe09940bc80fd186630d40a881b517f503f60e180eb0662450205ec1c3016e000414384f7054e63540d99915050a077405e8a210dd20ddc07d84b9223102f60ee800109ee0a1c15398d523fe070c05b81b3050a06d405e8065039a06042d09901076612e42538ff70b463fec10580fd221102f60d980bc83bb070c0bc80010366645414382850afe06d413284f7054e63540ee8331186a30cc0a88bfa83cf16bc33441c382f20e3405b8001050e13dc15398d50366645414281b507ca08cc11687550386079c8f78a210dd108b66988d270b6233ba0f3c285050e00040d983e5046613dc15398d50386077607d81cda3fe01941ae910a83870cc460b41818206041c7fb4179816e000414384f7054e63540d99915050a03ec07783e5189231846708331038503a66998d291ab607746af40b7850a0a1c0009915036602dc0748c2f036a31246308c9b18ee304c0e58389018219e419b8ce481d300040d98021016e64541428265185e31241168c76816f06cc1c6818103ce02dc0da81cc816f06040f3821f0002008405b991504ca03a40a88179036a300a0f3c0010366008427b80b702de0604c8a8265050e0a9cc6a828503ce30d463381cb0646054c1f2919c83cf06cc1428c1a816f06cc14280b7183602dc0da867903020a140f385ab2cea21f4444994b18f1079e1428bfe816f06040009915004209940f38151043e06d433c89f117f630540e580b683cf06040da838d0366073660b8bf9039616c20c0c001322a008413281b3050e0a140c0833d036a2ff46268c192b26222c43f98511dba31640598f11061626ba0c0c287050a31340009915004209940d98287183230cc0c0832318a106060748c51052a079a05ec28501f502de07483b7071a0cdc46196dd017a02dc14c82971116223c45788b5039a08e413086ad030116d604484e50c2116c606097d92e4254422d1cd631ace071c6cd43b3850e6404142937907661bac2d182fb300208ec6b18d670bea34822d1c287050a18ba2d0c1b3050a03ec14281b305f642822cbc24322ad15f6279912883c31cf40f0456fa19e435c29f90b6886f42e4868853f21b502162d6808482af173c0ab95ec811f10dc047456b886e19ca2b4c4370ced13c621b84f088c710dc33d409b88c6026a22ac45501351596337809a88af115c04d445388a6026a044c0890135021e043809a89cb139404d44e389c6026a2aac56b013513be277809a88a3114404d444f889e026a22dc45b013514c62b4809a8a43159404d444b8896026a224c4490135111e223809a888b111404d44438886026a220c441013510fe21f809a887b10f404d443b8876026a21cc4390135117e22f809a88bb117404d445988b2026a28cc67101351366335809a81ff159c07f419582f6065226ac63f0d3d01ae19c806a87671cb43714179876605e215ec4f5057912e60758a60894302343514201acde0802114c6510451018e031864488d711ac332414b8c02052a23ac62708e9120e2ea85e2890316c4c7e40ab8b5602aa23ec00d0b410db62f085968187030c3638c3a837353fcc8980dc82d7189c0f6413d803204f20abc5ad0b9e268c28099190cb614c49e6800d04b9034e049817504c902363d8882f0baa06e4046966706da16cc2ef816b166223e406994a3293e055c3c5874681df03bc250416b88fa17541b685b302d6177a23ec47d0bba026a23ec5d506da16cc2b785de86db1d3441781b681a759941b69667011a17543d888610b5a1874280949f01a51136226809a88ef13642be84d488cb51242808a30885f63bcb8241b98372599c417828e883b024cb24826488071eac4d5440188ee1a521f9c223072e0efc1be43eb8d6a592a1c9c14d18bd0d2e3cf83b8829b1bbc2e48c2d176e0eec07584e7282a4ddc0a68ce081ff250407f87530b460d2c48d898b10250cd6479809a865757ac0db42d58a9e155425d4195873a0b540ca41c58cbe01fc0e242fb94a229845e1405581361a34216805485bf16642ca854d0a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x8e0d9828f000217647884011802206cc1484011963a06cc14440078046001c0058ce4800f09c4618813f018a32b45dd829919be001c645815d01ca09c461880010b5e3ebc66880f111aa235c46d890b10fe4c2cc2380bf0156258c26d84f30a0a0ae4b7d840f05de0042078c0c5195a143c003c0c5195a001c1388c31036230541c280230ee633940be80f118c60bb41cd8c790e82211a078c0230ee633940038271186206c460a85ab067605740728bbb2e4a4bc4a7e874b19be5f5c272402399c603146568c4b0046318c0788ce5177609c4618894711ae21fca88813e8047338c06280f119ca001c5dd8271186232b400081b1182a280c6458c4b0666251c46b88db10fe4c2c45497b91dba4c9c773812301661d2c6688023126a07240448519043503c60628cad177600040788271186206c460a815d01ca3b1463180c104a221ba078cbbb04e230c42e9800109ce0862003c2711862000400387cd19bd001e1388c31027e2eec0ae8271186204c427380c5195a03cc0788259193a0ea40728a3d02ee0e140b18ce5100208ac2d588e707b6318c47180b3017602d446a88d711b61aa443f886d2f72043c09180070326322c14a8125037d064e1e5817d0ac61c320b1c0c5195a0e1464e83a902c60f544d983290ee6338a0b1cbbb02ba139c072800111b621b408680c11d8a318a098cc9d02ba03945dd80c5195a31e40b1813119be13bc0c98c1503ca318c0f188d511b6242c4368963021e00465dd84ef18f20574072801125de112c23b41e3818a32b400081e31d8a33920f2c17701824bc4086857b10aa22da0c9c271157504c664e80c5195a0aac0628cad1776064c6728387193a058c1d4815d01ca0f5446d886d09ca04c40874193800213dc0b1815d17760314af082af05ce181c1198c632fa20d1460a80c109ca5044863416384e230c42e980011e22337c00084f300221c3c5dd861f19bd057615980c5195a0a6466f82dd19ca000415884f303ca2eec1388c310ba605f41e381ad0362058c0ae8c1529fa318c0c980d508164e8c142859b26620b0a16ec001056209c461885d30c650ac60f280c5195a0ac4161c32d19150ac601782711862174c15882b3115633640d681e5063e0a6cb228243058633940058ce30a624aa2161c2b304e230c40d88c15018a2eec14c8cdf02fa53f46319331051d0ace0628cad06f60792158c29919be09c461883cb18f22eec008870f01da45c2155c32718950a661388c31052f174c1fd41e584e230c42e9800103ca08667888cde83cb2eec0628cad00020a6426d84f303ca04c4b7d41e5818a32b45dd800105320f7446b8271186206c460a85d3052e0f2c0d6814909e6235448f887f05560304631822311b622a438a81011896027c2b2821921120794ae0827e855703146568271186206c460a838500023b74942818519ca15d42bb85a50246002c6688ce3013a336412185310a8d0a661388c310ba654940004297818a32b438a8271186206c460a838518f20eac1ea88d511b6242c436828518f22eec38a800109b613cc008870f01da11dc8b28449021d0a1663c8cdf0b022eea138c27118c6031465680011d8a33942e58ab9177509c60628cad093e2eea128c0c50da632b2119c0c5195a000415782e719c60cbc64540c5800209c463181b318620314672991504a2337a062c233036630c42e58c7904e2318c0da8c150b562eec0629674846709c463181b318622eec11984ea84e30a040d98c310b9631e4000828719be1c3c5dd80fb1896502427985b484c313649604251977608ce0da8c15071e139c07580c111ce5d7455f8ce506ae21acbaf8f4c839f231c5d1400b80021dcc1578ec5001632146278261036605d40da8c1d19162e9c0e78c008017000476282af05220004762800b18660abc62281b302ea06d45d08c171896073c5fd400b8ee600042dd8ec5318a61c415782611e9a002cc5981b302ea06d43628141046613cc25a94b1013e09443298515176233446138c0b1996073c62c42518bf61ff437b82510f6a26fa119c69904c20abc0008ec505160efc01c874b001617ec7a686c502ea62cc3b985bb318a61c41f2827104660a143fe89bf007d0a162fd86890ca6027c271860884e317ec15887b703ee0dc415087fd06321934a59827e84c3000476282af052108e604497c0846706d464b8ccb176a199c607422d8992132c89e421f8566169a105cf270001075e0eb915883f307e410585410a864532105ced321f507e68aa91670a7e44120eec0d7036d075e8a5853f21f907367f684591fdd072e831843b20dd071e844845320c5070e8419089088e41ba0d5d6c326e1066e2e283e72cb902be2d685012bda02bc2cf4181944216142e784bb2d5d05e6039949682b7173c0d341538b0a1aaa0a8c4f5000104a6a0385688217019c179853881d30634c1840b78bce02dc929854324cd02de29f869c80d7209437786f880d301a41fd85d10ba62eec0358b9e808313e4b28857d080e1ccc02080a98df60372035c06b00d20a140e38ba480d709c4034c0e9000213dc2d786690002645413281b5015202dc27b81b3050e0a1408583bd02520a6c1ca8339055601a40e580bd01fa075c28d82dd0a5a4e6a034c1b5050e0a140359901050a01ac0d581f911ca0ce41ca83bd00020a1c0bc829b09ee) (ReplayFast.packedGroup 6 0x504c99980eb17f10156359822f02121bbc02a84e725fe4ccc5fc4055973e1a945ce4027803a008c02a85c30366026c0038027001602fa04dc17501362ee2013c01d0046015401381b3000e1bbc0a68793104e26644cd885112c602fc01c8f4d0e961a9cac3809d017223945d3875f174102e61cc8039000216bc0a3950925ba2e8204ec7cb22ea4762011c1b3003a06d404e80230a3e2e8a04ec1b3003a06d400080070022129c39580d3004619545d18c1918be139c07596e522c213cc1218531085a4aa204dc4e7036a05d42538c13185e1bac0608856804f0074013805581a62ecc00381b3264230a2013c055000213cc0da85af003a06cc4aa814905ae008c07e809b173e2a9401380068137007400084f309ce537c48b40558486015429881b32b66007427181b505ae008c04d86ef0726002c04e8b9f173a2e8c5dc838f060d027600e915701d62fe460c94fd185d026e0da8007002205d46168ce118222edc99e8c5e80d74c845db4055848656cc954401d80aa329c000809b0ba60274003801100d60f3c66d8ec52b4620e44f3801d18ba1e3c3758c0f190a2ed4060832f0172332c06280d9192e075463980ed109d031626d80da813b000404e8cdd1d8a027466e8bb5018a325c02a8ca7075e026c62e97f113ca235446b8cdb03624c0443f8c0f1e2e3bd46698201199502765da8055194e031464b809b1456000424981b1181e03cc2e483af11aa235c980887f26165874416879b0c821bd404e40f380aa63cc65340c5813622140798cdb00aa329c1d78385018a334c97c961e818b2ed406280f319b6172402a8ca7075e026c0be8a2b0002124c0b3812511aa235c980930b2c3a20b4ae8878f0c821e4437a8c73134602746658cdd30a23bd44028c8526623172092c0550a3a329a062c0f319b60154653887f018903ce02a8ca7075e026c07989cf13d206c46428ccb04aa303a079c09b0b92015465383af145600042498cd3001633745da98f320d6235446b879d0f324c0443f930b105a1bd4442809da64e5824a8882688137026c62e8c2b00aa05b4653409b8ed630ac04d809d00aa329c66e8387176a652c4448912813b01546538001000e00440358cdb1d8a31748928c970652066463983cd0906630c2e287070352279c1b4818f190a293c607409b98560154669809b000e00440358cdb013a325c2a483f10c2e332a04ec00100aa01ac7628c5d0ba20f2449489e7003a1bac6078c850bea13740ea8c72813720946158055194e000437c8bb5036e652c24f888918ba23543d498f319b9015602a81b5181e06cc6158bb50046652c62e888b018221fc4578edd1dea337466580391e9a1dfc3538c8512d6311202ac1b3036a303c003817519ba129c3758001176a174404d8cd300463174a88887d121601544678334813702740da8c0f104a06cc04d8bb5006a30ac0918c5d01e60fa204dc09b199602740da8c0f0b4a2ed40d98c2b00463174b3a80f390fa222402a96dc813b001c89281b3176a05d40da8c0f004603cc62e409b8b9e00042d7981d0a02646452b93b1024a027400380110136129c29b876d0bbe2ed404c830f03665a2c25b837e824b000428093b1303a173c2d7802f0bbe12a425b859f12225b5a04ec001013a06d46078cdd033a15ca079c0c10bf1026ec8c8001303a173c04d861d13f64f3404e82e4813714040008a5732320274a07406b99ba329c04d806b1855026e66e8ca7075a0e1c12d8bb480d720940088cdb100e05f40d88bb5181e280c642806b19961d4c211972507520eac62e8c97266231ca035c8250022336c0d88c0f140632145da806b192e026c062c8d7128e311204dc5ab10fe4c2ca8897b92ede09f462e406b904a004466d81b1181e16ac5da838700020ea4194984f160e238c88688d711b61d2c35380b310fe0d4c47e97b901a6048c49a982b09ca14c412183f7188a022404d4023806a174400088cf294a00d40db84a70e561954412946f004500d600085af00d600d427980c5080e177c2c299413036163c2c885930afa2aac06a948912ba0fca062c125000200d4279806b000e3b142d7817b1e4e0e840da80f30bbe163c2e785bd018a04c611183c526622a9a062c265018a30acbd18c96824b529403540f389e616bc078c5910bbd00d6035828101e2039400380011d8a17240628c4518562ed404483bb09ca00d2078c06b050200040038ec5018a027c02a8c45200a02245da40c5817e607c09c406b800e01ac38780fb061a45c205fc5231771015661580eb1769008e00080070ba2549400080070022008c05f81b71e261f0489280d30ba224a427b8227018a12dc140949f013e0152062c39700220a0412b80fb061a0f9451698c9176e30b46238c750b8616d205fcf130f7a0f2476285d1100e05ec79383a101ae549427b8227150a095c0bf98cb009e050c52384a90a55008e00380010ba216bc01180bf0bbe000427b828e817f008c0088007094e0f9414386952dca0c34c648bb7185a326466d8239188d008e00380bf000100460038011004502fe08b94a48047008c2e285c10236000447c84a1011a034c121809f0155008e000808d01a623e407d830d0942165a008c0070046038c13d8023000223e433c808d1d3a05c4bfc85c50b82046c07194fb00223b141328243015741bc955845f2551)) (q (ReplayFast.packedGroup 6 0x366967845d2579034e069928b257a114484140d381a64a0c22d906281a7113422a907880ef1ee403b40b9811a0d0a02ac4ed0001011e04d88250022000402381b3036201542798407060230146088b9d1802139c3aa832f07ba235446b88db11b2242c985896310a2241c8af89a90af215d438b86632cf2134202ac825002206cc0d880470e2a00042d785d9100e05f402a80930a02069c04c848d04c665249d8869705ca04f49e680aa80ab209400887150a76015434a80ad813e02aa023c001015a06c42d7809b0bb20f3c403817d0172167c281804709e6101c51f857d06022e7427380d301ba11e4b5582d281a702cc353866327f21c8c364896732022154a3f967c808f02e400080ad104a004438a81b3036216bc04d85d9079e201c0be84e300aa011c0558663113e12742f8840d0f02131429a80b302465694071962d03561bac99881090e4225844b4887f115e237cbdc835517fa61ac1ed40478b5e5aaca4a97f9008e131449d87812b4a038c34d81e08157070c055844908964b3a05cc001104a004438a80b8818b4a0c83c843f253d02e62ca813b0b2a20f424680ad0b5e17641e780c5069a0d9405c813310560e8c25497f9093a06ba05cc34d0bb20f3cbc980b9091612b425584a9148e066cb1640c58916176409088112c5902e60d78305093902b62ec880702fa069c0af8321024203e204dc00101362cc400e409b977202b464488250022338438a84e7013602e426c80c5199e1ba42aa8757104a00442ec83cf259a4ae423585bf254a4a2421f840120fd0316412801119c2026c05c84d9015a32242ec880702fa000428081a703620d642468c131936098c1c58295064a65249d8874b05ca048c09e93cd0576156445d878f12f61f9a05cc0ad191220940088ce1000206c40d98a1519560cbc1ee88d710fe22ec26f852506b20a5464d409b977202b4644882500223384000802319ae32ac1c0832f0362026c1ee8c1309e602e446b814510fe333cb2884070b2a2954a1140ad818a008c65588250022338411f8001018a335c056802319562cc4412801119c200745dc809b09e6139c0d88c1318c203041ee86df10de236c2d280e510da333c74e8111080e0d34040847a818b02b463081b1182620940088ce1100e05f400089d319362ee40d98cab0652619c46b887f1dea0fa466781230a02057cc0d8156815b20940088ce1018a274c64d8001036632ac0d88c130bb2038c0568bb90dd600743ad88db12c6233c27784d90e4102b606295a50f1e2ee44e98c9b0362304c0d98a09195631dc1c280ed015a3122062c8250022338466b80d30f2e008c65583a918920ccc0d88c130bb2201c0be800117723bac46a88d9117e214406c8c77044603142698531017205a206cc0ed056d034e412801119c2008c6558c490666201c0be8c9b26622acc63b821d07562ee41ee88d501da22ccab78266818b20940088ce1100e2c74998801d18920bc464d40b9804632ac1c28825002233840be80010d4e02e466785a5028a32240628ef5030e318409186d5003a139c06983dd11b6258caf78c4881a720940088ce1063e0ca40968a851935031643f88d7128e312205cc6a70b8600042d78023195620940088ce10bb205f44038b31003a139c062859f0afa02e427e80b310fa220c43f891f10da258c46b810d0e461c7c1ee84cf0fca1f6c2a240c580022cc420384f30b5e20940088595328a5a4c06285fb21e65a7a062c5d9079e158425f93f9118a586205cc4070d4e13cc1c285af0bb205f4403859f0afa140c0598185024614d431584bf2c3213a446283050cc602044388722813714c4121842080ab13a4a7d9618804f20940088023184230b45cf8027003a026c26c84ef00aa1bac610872112d2237c4a38c1680ab0154b2e830c8137015407280231842209400885d100020c341e6809b0752307c0db817b017230641d0822301ae14443828919061e0ff205cc023104a00446168c21004e007402a830d079a0684617809b0752307c0db86b30172263446d8ee713d646cc1ee8c27183a1d2c3ae40b980463084013801d00aa0c341e681a1185e1acc4128011185a2e7c04d83571162258c4c481031531026e5cf80231842009c00e8825002230b402a830d079a068461784e7070e0f6c46d8963018a02e202ac0231842009c4128011003a30b402a809b183607646178c210756000427981b70846309c20382451832035c7939519098e048c60e86a70929026e0118c21004e00745cf84e700463084013801d013620940088c2d018b19b460b409b8002008c02a83cd034230bc5cf8c21104a004461680930172026c4b488df12ce21545cf8c210ace309c0db810d07ba02cc1978a788173000401183cd034230bc6108027003a174439087230dd61a9c359883b183206dc04ed57301ae045c38282e8813713cc4b08967261621547738c27256a45644bf810f01020c1202ac023173e3084013882500220074616809309b213bc04d965d0dd60154390409b973e008c0498c1b09de4bbc379805592be242c19a40278ba22e7c4128011185a000427b8b1d18360bfc07d83ab185e108c1868c2722c208c4272402380d2007401181b3036a00042d7802700aa001c2e8809b09b6177a04dc027004600740da81b300aa001c25386eb01364ccc5ce409b89ce) (q (ReplayFast.packedGroup 6 0x198c00b905f1cba41f422c90750076422ca809013001e16bc25480ed27764b9481f80e50a76173c14f859f0382153c305901c801f18c42978415001e00340cf80a100d900ee83e845920ea39747e6803b25ca010e2a980ed0cb6575402193cd001a1d42076c5af095204ea01dd07d08b241d472e86631f9a1cec01d85af09524eec81f80e50a76173c14f859f0382153c048901c81cb1074ad98541203900ee83e87df1cba198c7e6883f205626dc28693bb038200ec809819f0b9e010a048c7d50309005e00b80ec8087039443b401788ba117c33192b7002e3d0c0f58f43247e56ccaea819f0cb2472c97284b722c6019c07990dc802f117c22e92b71f5a3f342e7829f2406085402185ad0a02167c25480170121010e4db93bb247e16e486e85cf0a763eb47e685af0952167c2a6854f25ca472c17980671146229443d831b2d4201648c7916300a2010ca1740ed8cc603b20eac45908b6421a07ec0fd0e15072e1a489c7068d04461a48111068d07260e492bd2106111495441c98392116c224929e839341bc2209078838f056c32c41858e76042a07ec92d0b8a528a042d1c30872472203ac075030a4f9a03ac075033e00bc28085cf0b5a03f42cf8017082a07b4006808480eb14a42088075082617bc64981ae8133173c2d68098837f0c340fc41ab813e03120d4c5af0982163c2ef41a18f26001a0cec2232b02194c32686c331da5634007800d06be5c3a0cdc64f0e6e066c0ce92bb253a112404f9076833b066c327819d254e111404f9080833b066c327844108b6027c836419b80d2193c39b85850e62024c39985ef013e031402685ad0bbe174c0cd853d253e116c837419ba5524af42a18445239a1ae48414199a48645ac12f92d8831f0294156830282c7172c0b1417f8d2a27040228a2482cb210445081f2829f161c2ef413788a64aaa098c43d08764b3a07cc447251d032e86f90c90fca438a042c5ad010a03f400789248163138c2728bb4815f053c8d5408d8a02547a03dc7010476040c0828fef1fce08247f4406d8b9e02c2027c5310a324a82022c62502361fe2021c5ef082d0056105807b009e00540da83a1036205eca058043069201148a380c300d90116022807b002a0e84111817b06124e7441a8130808b06c44038114808716cc1d0807b2fee013c00a81b500860d041d0822302f60b3c0fb81b129121784004817b04460f141d089190506095c36480450c5a18ac05740438362013c03d940b0b660e84bfb8015036a088c0bd808d01860f1448c81f700860c240bf80cb04e604dc07c8256826f125c0b280a5091e04dcb8087f882cb188c31587fa80870dd42f08317023600bc3848042811b06c4027807b28160e840da8093002a088c0bd94bf016e197449f83091e923d3c29f8eec80f700541d081b102f607d41058283031e00d2036c09302ca01b405b404f84160054027800d00fe01ec28486aa809f06c400a85cf009e4e7441d8114809f197449f87c30229010ea5f8160802b06c4141803500020a0c0468043002a0e840bd88070ba2188408b82a50db612ec02782c6811b06640468130833300540da81b101260a0c008801d03325e8c9908ba88333307460f83ed1841063e2e2806dac7a188202ac06d27d5010e02a8015036a0e840d885b302f6063c021809305060d04c2097f700e6030c05b89e10682024c05b80bf8f1e0074003813920d602fa0c9c0732409010e00a818f074216cc2e7820b008614242ad80732fed063e0d8977e82cb024c0b787cb016d005600a820a82c311fc0b240af8fea1edc0574015802a19e4098c1b1022b0a0c01a40f98c0a0b643ff40f7a73e5e2a068c5eb042608148d640afa79e10cc0b2409d93fe2c6472d404f8b6605ec255849a802b05ec11183c5074224640d88015001e0034068804f0086014412b80010db603dc13f87250192060c279813c802b06d41a4800102f60e8414180d7002a09ec05783c503620274ad18034813b035c141817b04460f141d08919036a195441886c90f8e52d404e86052a96027c07c8164815f0a0c2d9817b0b9e1424b458161148627bc385401586920f14111827f130202bc08a9403002a52cc246815b0afa00ba057c3c506320c4c1ba82a1026202bc1fc83e10d2a02aa057c5cf015d061e8e0853f24bd0616006950e82db090c04941558b86107c2a381550a89058e27282f4824304840b1928b08ae4b3a0b1c45f08aa4a3a090c1c7210503f607e81211f32117c728412188b6116472c40fd82423952062c0fd0189057e8e285412565057637792ae82af589c37240e1985e30b461380e1184103fe6178c2d01fe309a0a6c6d50001051ec1e86ef26cd051625480510a5663b2099c64d0d2a1a44ae0811b0265050e8488455252904f609e813f8396112422a927c827b420c945843f2551042e324810a821b0bcc086413b8a9a5752099c92d0b8a527a072c1ed0a56005e2f780e5002e4f32096c96d08c90496365834882433e5422e8fa8821f043c82a9263088a117492f947724d9044668e89c6821f4154927845124c504363d1864909c225e2084d19f2036081c8d640fd81fa10e4222906281fb41bc228927c81f353ecaea887481e74efc02c40ed81da4a1c22f928c81db115c22a92ca81cb17c4206849081c7180c5fe86b50c19036e1c2838317f9) (ReplayFast.packedGroup 6 0x17bc1b3815b0b3e105c16f9021068205a41cd8223296a5f440d9830d0475002601584a9001223a431a80532a96077c50d80a50cb607042e7815b13f652120e0c0230cb2053c9dd828f01ca0f2c25b832a805716bc01581c10c6a5514b9d85de83832a1c0cfd3bb0025060633495d480572a1c9dd8cff0e021a9c015948131ba116422d8e5b03ae060432c95d5033e07045d9418188b62a1c22c8e5b0301075e16a95b283ab18b406441b99e223dc202fc05f0bf9031623d80c480ef0e5419f83bd05361ee417b8077085e28e20d6c5af0bc24eac052801909165e9a0d5c5fb275502462a08090833318ac0f04109b1ba04242a09087248a081c906415f82be4aa20bfc021029e06e40d5416f836605ba0a8c4fb029f13dc000407581ba01d40d7414db22604f2089c695022504c604f814d026204cc15a813d29620f949fa93bb059208a4b7b822304fe0d7c1e581dc829b04843f9817f026f55d409e4131813e0482095d51d03561944c89957500d903be0958668819b126437485a924e5020e266913480f71324267913680af310c18a8c16806f245c08181051fe500862ee80690042054439385d3036e03340004021800200dc34582af02a2008478882bd0b1e174c0db88cd0b7a015c32587fd06761e2c2fd82a305120f1403d81af12565aea03dc1c5275601f418e4065878a16cc0bd84c30e720644137891880af1eb43db8171051100f609585de806f00dc5dd803d006e05442d982af036219a41328ba92f462e7a01ec00100423c440118a4a806f15fc09b80ef04b21a2c157815104ca053418888c5029e3c44203840b0ba601a41418f51039a01ec23480971256019402b8131054e00f4b9d80370e5206b40ea81990206453c041910083ab08240b99121020648ba0d6c43704124314861853f216900f60db839d291234fc16d87390e8a0ab201bcf110d161f4c0a887152e761ca401b856f06c610dc231863d12921c440f784cb218500de01b803d03321854a9f846282630abc0d686e6807b040c098808322a6453c01e912080f7054434580ef029a23140a7840b039a0a0c7a88f110ba601a40db82590fa61c540d78a05297e4eaca6694330fa2015c0d68745073a0b8ca44973b0e5201ec0ea81d7020e040c8018ff9200200f631c803d08c5075e0a8891683ab428448b8105099a3fc20e6c3f9130206ba0a7c14f0d160544077814d118a0c442c282af05060734a6694330bc21f44b7e96bd27f6106439c85df0a6609e41378593057d073638183b0829f1a2c0a880ef029a23141578283035a5f5ca6682cb0761053634581510c961ff40a68631029e5bf49fd85df0b1e073490581ac839b053c32586310d161ff40b88767035b01a41a0417183fa063a0a7c68b0ffa192c15781510e060a0c03487392d520d0478884bd059a270c2e990ea829b1a2c157815101ba11e4b4f807303261ce414194972d523c442c793a2826f03bc3458151029a05c40b785d31e221c9c09b864b320e02a209bc311026e23120a6c68b02a25ad40a885850d161ff43258731084a053c06e977f02a219a42c5814c829f05442c28731084a192c34587fd0cd2162c5108021320e50e40a6c1b307960d0453382cd0582519a09bc17102de4fec50340ef829a03bc205800081df054409b864b029a18c49fd85df0ba603bc03481b7051201a431893fb0bbe23349058340829b1a2c0a88479029e195c0348739029a0a220a7c68b02a211e406e8073026e192c07793ab00d25bd4334872f02560a241a081a52f6a1ddc160836c826f15fc34581510622231409b85d31e221c9c52f83f5083104dea2781510d1601a4462831101de1fbc2c2812b036e177c09b8a052dfa053cb8f8288829f1064b4d8532826f16141448341119a3bcc52f40ef8d160abc3e981510e2a1ff4a23878f026e19a42ef8265299a513c4df85d3140a196c034873902de03ecb7c806501de075c098814f0106453c890861509a9020e29f8082829f44e429f9134826343ec264910281df04c407741378b5e0002098c1ad146903e607c92a9026e49f207cc13101f1005e39986850cfe005c2c7814e8383116c0ea84590a82406a0cfc701033e08ea0dec5af098506b68358a0c81f303e4945419f820604140e6414f8cfe1cdc0a7801683334ad494d853f238d05ae31d8675273e019a0b2c5d303590576121815c828b472422791d0827719349e04085810a4712096cbcd17a21d645e4411ba01e4044223900c822703742798120821f122c24680a5085600a2079c5cf0259039614885ff051d028e04f82e10932043a007c00f211a4ab422492d08143004434a40878bb600ee0a2816a802f1cb40c7821f0511003e007908d08aa4b42007c001001e00ec00b93bb2522028492181bd00ba039404381c10406563411b896f080a64648c990e1085a56cc32c94fb2baa18dc8e7916b03324b94179811301460592072d3bb248616bc7e692cb08b64afc25480ed25ca0394ad9841d0a82473a072c6491f9a14ec2e7859f0a9e473c1798067114621ec49996a10b12464ca8092da81434a44000800f00763f34c8993e7001a63b40ad84a9144101b62e784030916090408d80a480773eec7b7862707a1005e007905f210a189c32880171926105200bc5af0c4e39747e6991327ce173c006841702b612a42ef400f9f9a)))) (q (q (ReplayFast.packedGroup 6 0x12c00a81af02c212d425b8291014a12a426d8bb5005e1594074804f02b63e0c2248fa8809f2ed45d585650126090c0278bb7028e0042074ce5920d2056c0b640a582c206bc47494b50736029404481c2814b05045da83730aca046c8c6844923150056025801f014a0a3c148951900290296025801f0052006414782910446005406b839b026a275409e404b803e00a400c814f035e012c0cd80a481c3187439898f706b503460a781c8814b053c0d780c50c4e005c349404b805200640a781af0d0203143138109096205c4052801f0e5a012a067c14f036e52241ce88cd0fd9012e50d8288803f008c088801f0052006401185cf1e2225b42af81b30292012c00e8089014202565528b9e8097008c2e7801f1e2200a4099801d01421bbc847401f8052006400f403f807e0d1c1a484f30b5e5b6414783c5053603c4a70403f805200fc1478291012a033c205840901a221e402540d1851e0f14148952f0d1e0394327831904d617a400a81b68097408402593312a95033e014801909e6031204ac4f30052006413a81f71436029420480c4807f00fc27980290032292201fc291018e13cc0148019007e41249289259003a1c6c38c925524ae093ca3c91e9040e487201fc291051e007401f80c71eae13cc930802900320f8411684e704e609dc5d58bb717622ea40c583a901d2093c24383ef2a960b142408bb8807f13cc26480c724c500a604a803f01a20384c20806f0052536404f81bb0042006406795d7037d0386049991504c9033e068802900d206dc14480d10c0e00fc04f80cf00d2024c00c809d141624ac23c8407057a00a40dd802114360294330878f061a001ca2280e081ab01a44668288819f027405380ce81a300fc0148023051d033e01086810d0e03b205fc2e1093100fe2e7803e805302742d786690051017e04e80a700be4e6a014c029012b174c01fc8cf013d00a604f809d0052029c01f805f00c3033c9cd405f812a648201fc0a7013e0a0406780d48053034404f809d003211e4505892b00520a047a8803e80530064068984100de027404f8479141624ac07f8097081216bc04982910052017c111954b2df2551412586cf0172130c0db859d10e63c9c0ca8117139602fc03040ff850601a47a880290125034604f88cf0ba2174c08a809f119e163c04e83e50ba606dc2de80970b0a2aac2d78669308201bc04985d1063e0a4405e8021057a181c1a3834902e2507c1d3839d024a1e3c06840d5a74606d4c0040d18246001c07f944501d62eac5db8bb90fd22ec204ec4f3013d018613c93dd0cc100a62f58029042608348f083ff23bd00a601480d1040a48f429f9230805348048fc853f233d007e0d784f30155006600c80d50812027400f810f00c213cc01480b9150e0a4446781c510c500a600c84250046006406a809d003e043c54380610cbe10a4205865b0cae047401486dd052100a627985af0051047600c84290cbe196c32b80d508162a1c04e801f021e018427985af023a00a6a6d802902560a44810804b06be0a3c0db85272e520d02095c291074252d208ec0d5150e006404e801f021e018432f9021009610a420594850cb6101c2d78619023a06c41d0991b025604bcb8087f5069104ae11282492a720afc13b80fa823b006408cc1b70ba6233a088c4f303cd043e32884672746508c245868921e5007e04e801909e6007c23381a8803f027400c80d508120424212865f003d04262d780a5091611c200fc019004201a406a8a8700c240841a4834712ee101c204809d148a1e0c20584f30b5e007cb9d94db035a196c21483c1036e0f1c1b281ca803f0064010806901aa2a1c0309021068e0d2414d804b12ee101c204809d148a1e0c20584af03fa196c2148109003e142c25d85d303d2072c26b836b01f64f7a084d0210692012c4bb80290782042452584ba82130d1c08e81190422049206ac019013a4e8c067c58f119d02760bc801902120354067809d09e60a2406e8409097a0ab439c4109813a0a4406ac17900c2006446781c514c5033e04e801909e616bc218846701aa033a076c5af014a0bf434740d5836a19a44f640cf8032119c328809d09e616bc06780a525da1b0414840cf8d0e0a4204ec01909e6033c04e86510d92648204ec179019e006427980dc8097012c04e40cf950e018400c84670b5e13cc06a80cf081212c407694bf2042035c08485d328810426467801881db173cc1184270bc2276205cc5af014a1b241eb4061803202e427985af0ca2119c31480a50916018497640b981720062074c24f049a508a05cc57109e60374204840b2a8a5904b9d88ce814757543fe4019813e00240908009322619442e7802b0c5200640a780538d2a053c098402b9e221a4200cc00927ce003400c99132aea4eec2d796f72a3a131c095810f0d2a18940349949030203a408880a280130024c8985cf0371002654380090cae0754015819f0c6a5634aa282208057538c00694fb0b9e2a1c9dd802b11d20a7c43c958f12de6462015c4b7213212a40a794e300fa0034a7d8a87277625dc81080ed02b652c41f28417296a4db41cd82110171002654393bb0b5e00ac25a800931ba014caea95b3083a042422f86d1041207c48174053a7762a1c4bb9021096e12d4254814f0b5e173ca58835f07ca0394a5a836114b2) (q (ReplayFast.packedGroup 6 0xec002800d2582116c844400d88be116483c40058392034c01d80d92105000e017802d000604840028fb721064b3c22592a9001a4b5c0a884a9096a12dc9dd800f21be49041078067114222949d7831b03a201649039169038e23a2006d08308964aa47db800c800b000c002801b0386117c22492aa80370024090800d805e010a004ce6708be3f12002c003024200b401485410062173c2af855d2892141c47486c30b72003c002852f264a002400693bb29c6006c84490450e6a183c3ec816a8037117c90790e3248e186c11a881c800b00a42a081210f66001400d4029a126117c970401b8052117c8489031202a006c2594029a5be483c8719195046a12ca002c87700124eec002845f248e061496f4005a112424404890448007000c20d814f000a00cc018802912da4b5a019c663029e136c34a855f0f1e00449ad801c800b000c20d814f005a14fc00280318046024a001c14f000600140118033012500164e0855e8007000c00693e88007000c9549913005a053c328804b0a76053c00289c125ad001696a814f0d2a1f4c39d93bb2482042c114803080070014001813d029e194401c804b8c4a1a4201cc455029a173c0a7813d0d2a100c29d8e670fa61944017802d0286144c2b689270e2213ec9dd85af00da0054822854d00ce424a002c14f0d2a63b431393fb2a1e12d40a7802d000a650c20e803392da057a002d50f0c4e4fecc7684b509525604331814f09b600bc1648eb7322612842e784650a02056c42180710f7205f4bd58f3f132a0bac5da86eb17d21bc45df4003829e13ec0a7813d0d2a1f4c1649149005a418c02d86511ef200bc2d793bb322648b429d85cf00da15342019297002a043403382f31146229443d831b02b2001402c80030776058c045402d9e063c0401691c9029e0004279803323a200e48e2865127d21a542189913001a407c2e7806d034e473422a98ed238500e601691c9000213cc01c901f0892473201cc02d239202740004033a39a00b48e4800109e6114c223845f23864714543901e805b000401991c3005a00e402591c5088a029c80f404b807200b401991c309b600ee9f39913001a2884c764039805a00cc8e191d108ba110c80f950b238900b601991c30222233c2e9802d203e076c8e284cb220e1324b7291d4805b124c08880332386101c46785d3009e012c8e885d10b1e102c2d784db010206bca5f8039236e017401d90bb098600b4047885b10be1c4448a8e8b09e21bcc38a8dc523a900ee31f80810066470c8e68d3f0076474c8bc860f0e3a04a4a1a404b89b6014c8ea8055203e012c0d740558066470c0ed91c52dca0152029c4cd220e00cc8e180fb04e609648db8053203e076c26491c480a747448e684db0102041cc6681af217600ec8bc404f8066470c23391c5009e00cc8e1840708ea407c46785d300a60414b72910680a700cc8e188cf0ba204ec0888467238a47342d7841d0a7a4764a84951b23ae136cb9d8409080e014c9b7870f2226548400a87f1080a04b413a829c80a7174c2e880210f961b8401180ce8067014c01983f709b611440428431203d014e029901f00020444249803307ee136c46780c5324211f40e2897f236e441c08283d92c824682029c00100660fdc26d846f119e64848e285d10276013e26491d480670004029804f0065014e26d814507ee0182027d1d10e36475438e91d30e2a136c0a2825300a604440279901240a54dc8e280558996441a027d1d10e3a474c38a871b23aa094c02984db028a04441fb804f0c325a7a027c4db0362474438e91d30e2a1c6c8ea825300a61a6c36b8f4b033260cc88384cb238a195c07e80c88067013c0198a83220e132c0bc91c48067136c0a291d1203e0004019849322a2540c278404f89b605148e883f70002124c0888055203e060c0198105220e0e448ea8639150252fc027405589b60514000811123a2184c1fb91cd119e11e4462969f0ba607140c991d90c6e17ec02a91b723aa1f6400a910700c64e7c2b5405382ae037a027c20f236d012e0828391220d00ee01d818d0cc603748e6901f239211740008111080e12f4c188141275a474c90289c323b21c7439c87d919b500fe46780008077407c01d845f239900ee279800080733c0410a8217041e46848e091b700fe07fa014c5430a7a473200fc029003e111c2258e5480533ea472c84491f05007e7bf845f1c990066049803904c9005600f804b002a00fc0148019002a13cc0d780c50c4e012c00f86830522013c0db80290032005427981af003e031431386830b5e012c14880b900761a2450d870f07c205f42e983cb1092014c334809280a706bc344880b0a76142c08f9458809f035c05c403b91f20056025801f009e198c34a8015176a2eac00880b1028d0056025804f005225b400f80190112038400a80a50032012c014804f12da007c0448695001603843988599002a157c30e85cf0a7600bc3e980530c4e23a401d98ed0d220a3c1488223045e06740b481670f16030c1a0905320464134259900a81c3024c121906e80a7012c029804e802b012c0278133002a007c01480192daa194c4b6855f036e068c0d280e4814b0384062404f8096013c2b2801c809f013c04480190052007c0258015035e058425a84b7052202942548e5b01d1013e00c8029003e) (ReplayFast.packedGroup 6 0x5c0008011003a4bec1c3838501b63b146094017803a002c0d9802d079e007c35f8016803f00040168043100e007c1c28177001606cc023809b199a200402885ab1f5e317c6438031012600cc1ed88e311aa235c353802510fe1214ba480b3037900ce005817d07560ea463a9331193100c60058faf190e16ac4e98c9907524d043a5814b007d00b600581b1036600ea00fc00b03623042005c00b07a6007c0db4029801e00b200fc00100520074005801f074a00c40198d5d1d8a128c69382fb048a34c2019d2fb307a231c1a7899b1a4e22d427680531a6100c600f83a50002002c1e980331d8a128c0184033800e00a4035801c803f00a40058033003e3382019c029185900be23980e680530004030801d001600a41e9803d00b600bc0bd805f013e00cc25b84b5010e58ac7938ad91b424bec0084061a96e002a02fc009015a155c3fe401f9586007a006c00d113500160028112807b003401e405d801a280202dc00d119d0166006863280af074c00f4055a642007a029d657003d0146a7e801e809f02d400f404d8176007a025c0c1003d0126273801e808b007c844916d0202438a020d26900e2497c29e9274803b001400e400b800a007400581b5008204e40084041801606d4654400b836e01040058c2c8083007c0209321000d01060068005003e002c0ba8eb90082011427380eb0092010c1ef80df0dca439438983eb01c661346dc404984f64582022c00500820a2a021c00509e61a540164041800a003475c800b00020a04a51803f802a311a01dcca918226244003401f80020034467801e806f001404c8112806b0034a92401f803e00d4016c02d015900d6002801f104a0282018c005051900b6014843500fa538c496402bb0ca1dc410084b50a6a008401494dd027d00a600688cf0005007e0028029176a007c003802d00562e7cc1e9305133e0c3446f84ed0c8e2ee2016c01f000a073c5da402b805252dc00f4029803e06c45ce8005070a2ed497d80068033000c0a4801880430024c8980a2803f007c5d58021224a008a010c0230366001c0888005176a00a45cf401f80422eac003801f0222008a00fc005001a002c34a81b30e56201c2d785df0046000c21a8a410aa2058400f95888053000c0a48aa480432eac0028bb5036600840a480948043008c00dc1110005006600280b1048612942a54017800a0a42007c0050d29002e006800b007e0022005c0130006004c006800f001605bc04c81b328721c9c0a781b50d761dbc07987750f0e1ff4230808d0aae1ed4405801f04b9004e006803e801f00340058001119e06cc0019439148200e4c7693250ffd002e00680230f721ff43fc80450002002c4678f1100ee17b4232873f0f1500362e78023000a17442e9803505210016034800d000a0464000400d800a00640a7809f036e174c1e5800d001e03140cd8627029e1a4c01587270075003eaba93e700f20592006c005036e053c04f85d31e2201d2002c001036216cc0a780490b1a163c2e78005004200240bf809f001a005c3fe8181035d00360108009029e17cc2fd8601288e1ccc261804d2912013a002c0190506053c024858f017a173c0d88005001a071400d8013308201bc007401b829e012400681c5000a173c2c7801b0c0e00640d8802929f61ca40c482bd005a0ab403280568053053c00c87390bee00dc0148030806f053c0498019163a01f44aa94df2b6659f402084bd006e07ea014c019063e5034063400d800a01242e78093029e006c0d881af308201bc0d7800d06f1001602485cf00320a0c0a7858f017a16442c6801b0c0e06c42d9817b0e5a017c39980050986160c55582bd0d0252240c89477031e609c0148051078a0a8c9ee8053040e010c02589528053053c1a380c70051014e0b9923480a350848ff404b863e00c2021c12505c2033201bc043006e245c0839004809306c40a7803c803706c40a7803d0362006c0a7973b27d601e42e782d701260064141858f017a160c2c896e504da55b41398277269a181c0bd81af0c4e01240c8837d0eca012c068404f86de52ea025c021080e072ca1e80bf016d006e0d8934d30ba181c0a787331e22173c05481cd035e196403c94c10042101c00d941f0f66311a021c037214100ee00485290a5e1ffa00cc297000201a40db814f01aa3c42004c019001200ec07c80e7000500ee00480190155002600495b30005002604f80190076010c2e785af0bbe00bc00181210a9e12a42cf80091f6d010e27d807480331fcc04f80431452012c27d8133002a013c0798019322631140ae8010809f010c514804b09f6005404f87f30266000caba813d31da0144622801118821bbc8cb92d30a2e4b9a025c09f0009010e04f803b829e001201cc121006704dc00140298052494403d9260805308b40419258801b003c1a8802d001e054c0018479006600a4006803907ca024c29f92350002233c2e98031041247f420296f92e7500c661d8ba101ea305a006c003005a1f94018853f246a0834006860f0c2a4ab4b7c91fc8073054c0c380308067003c01692cf22da4aac29f8bb30126099400081031e9a12f48714029801e549c001400f8006003c0888000803706ac00a400f8046000c23680730002233c08c858f0b7a025a006c63f05d603dca1d4003813e000c002c1c901a6))) (q (ReplayFast.packedGroup 4 0x6cc000801d00460124006859d0032309c002981d080e13cc51f86a7015d0016004800b0002007401184d9001e026400284b71f31003600a81b3001a309c00cc0090002007401181110aaa006400b400d8002016c00580230a0200042d78099000a12c4006401580360054000401b800e015400e40198016003a00bc00909b24b3a00ac00b00b600a2008c0090016010c00784e304c1002e3e98009801606cc00b8ca90016005c0048001022200040d9801b02ce017c3318011003a32341da80568013005c0058197127a007c00581b30126002402e800109e6090c01580212551002600f801d001606cc00b8cab0366024c02880010022011c62986ef003231f40048997052608f400a8c3a801323b4004930b308e4c9c3a5802100821ffa00cc01111da170c0d9817d0ef224240128c8d1332266c3cf938f2722006200fc0010016005c0cb893d001606cc04980170362007c6518cab0ee6016412381410a42464200fc01d001606cc049801702fa007c76e97b9009a013c12385ab00a220040bb85c3141e314c651839b09fe049c012899713324c2c3a088cb07864e3cb049327191a1224357874f02a9009600888252ba20a4c1768c68803f0074028880d001606cc049801710fa221c9808991264e1d2c0088c5305521af200bc00b0362) (q (ReplayFast.packedGroup 3 0x1c006802f001e14c42aa8093006e004a007c00b006a13cc006801d05a2005a006c00d0016002401a84f30006068c00e84d9007212dc0078044801b0054005800d0002009c02181e6801b002400c84db0002007400384f300190066002801901de024a00cc00903420062006c4d90019006600a80051842006400e86ef000d006600c8015000e006cbf898f3000230647628c2e8033006400dc3af000d006646a93011052001a009c147194500360028015003a051c61040058002016c005800f013e0024006801d09b20014022400d836600540058009002603ec0da8bf9000a0f941408c19001e012c0654005802a) (ReplayFast.packedGroup 0 0x80090016001401a84f309b60074008800309b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36342 : (runProg 6 (evenMask 217) (s36342,get4 s36342 0) p36342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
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
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h64 h72 h76 h80 h84 h88 h103 h108 h112 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3115 29) 45),Z6742,(R u1 Z3 1)⟩,⟨(R Z986 u84 84),(R (R Z4063 u12 12) u76 76),(R Z7546 u108 108),(R Z986 u84 84)⟩,⟨Z1735,(R (R Z4908 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z5770,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z141,Z3454,(R Z6867 u108 108),Z141⟩,⟨(R u88 Z1229 88),Z4215,Z7742,(R u88 Z1229 88)⟩,⟨(R Z1869 u108 108),(R (R Z4982 u12 12) u76 76),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2660,Z6068,Z2660,Z2660⟩⟩,⟨⟨Z354,Z3672,Z7062,Z354⟩,⟨Z1394,Z4466,Z1394,Z1394⟩,⟨(R u109 Z2110 109),Z5121,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2818,(R (R Z6290 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3866,Z7211,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z4691,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),(R Z5379 u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2992,(R Z6576 u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3208 u128 128),Z6793,(R u65 Z29 65)⟩,⟨Z1065,(R (R Z4094 u12 12) u76 76),(R Z7581 u108 108),Z1065⟩,⟨(R u39 Z1783 39),(R (R Z4926 u12 12) u76 76),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2532 49),Z5840,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3500,(R (R Z6900 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),Z4251,(R Z7776 u108 108),(R u93 Z1292 93)⟩,⟨Z1946,(R (R Z5003 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6126,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z3718,Z7098,Z455⟩,⟨Z1414,Z4519,Z1414,Z1414⟩,⟨Z2161,(R Z5205 u84 84),Z2161,Z2161⟩,⟨(R (R Z2865 u24 24) u64 64),Z6408,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z750,(R (R Z3899 u12 12) u76 76),(R (R Z7319 u64 64) u128 128),Z750⟩,⟨(R u93 Z1534 93),(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),Z5441,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3019,Z6616,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,Z6814,(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),(R (R Z4119 u12 12) u76 76),(R (R (R Z7617 u64 64) u108 108) u128 128),(R Z1121 u24 24)⟩,⟨Z1823,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1823,Z1823⟩,⟨(R u49 Z2586 49),Z5978,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z261,Z3575,Z6960,Z261⟩,⟨Z1337,Z4318,(R (R Z7807 u64 64) u128 128),Z1337⟩,⟨Z1972,(R (R Z5025 u12 12) u76 76),Z1972,Z1972⟩,⟨Z2763,Z6170,Z2763,Z2763⟩⟩,⟨⟨(R Z508 u76 76),Z3767,(R (R Z7127 u64 64) u128 128),(R Z508 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4585,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2199,Z5252,Z2199,Z2199⟩,⟨(R u113 Z2928 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4002 u72 72),(R (R Z7352 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),(R Z4774 u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z5576,Z2382,Z2382⟩,⟨Z3043,Z6664,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3355,Z6844,(R u1 Z99 1)⟩,⟨(R Z1169 u24 24),Z4175,Z7708,(R Z1169 u24 24)⟩,⟨Z1839,(R (R Z4964 u12 12) u76 76),Z1839,Z1839⟩,⟨Z2626,Z6016,Z2626,Z2626⟩⟩,⟨⟨Z298,Z3620,Z7022,Z298⟩,⟨Z1357,Z4386,(R (R Z7842 u64 64) u128 128),Z1357⟩,⟨(R u39 Z2034 39),(R (R Z5054 u12 12) u76 76),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2782,Z6224,Z2782,Z2782⟩⟩,⟨⟨Z554,Z3827,(R (R Z7151 u64 64) u128 128),Z554⟩,⟨(R u93 Z1485 93),Z4618,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2240 u108 108),(R Z5317 u84 84),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2972,(R (R Z6530 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R Z933 u84 84),(R Z4036 u72 72),(R Z7494 u108 108),(R Z933 u84 84)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z4828 u72 72),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2490 49),Z5666,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3067,(R (R Z6710 u64 64) u128 128),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3150 93) 109),Z6751,(R u1 Z11 1)⟩,⟨Z993,(R (R Z4071 u12 12) u76 76),Z7552,Z993⟩,⟨Z1750,(R (R Z4912 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z5775,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z160,Z3460,(R (R Z6873 u64 64) u128 128),Z160⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z4220,(R Z7751 u108 108),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z4989 u12 12) u76 76),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2668,(R Z6076 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3679,Z7082,(R (R Z374 u16 16) u24 24)⟩,⟨Z1401,Z4478,Z1401,Z1401⟩,⟨(R u109 Z2122 109),Z5153,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6358,Z2831,Z2831⟩⟩,⟨⟨(R Z695 u16 16),Z3875,(R (R Z7247 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z4715,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),(R Z5386 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2996,Z6586,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3233 u64 64),(R Z6799 u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z4099 u12 12) u76 76),Z7585,(R u93 Z1082 93)⟩,⟨Z1801,(R (R Z4931 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z5857,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3512,Z6907,(R u65 Z226 65)⟩,⟨Z1309,(R Z4270 u84 84),(R (R (R Z7781 u64 64) u108 108) u128 128),Z1309⟩,⟨Z1951,(R (R Z5009 u12 12) u76 76),Z1951,Z1951⟩,⟨Z2736,Z6136,Z2736,Z2736⟩⟩,⟨⟨Z478,Z3726,Z7102,Z478⟩,⟨Z1420,Z4539,Z1420,Z1420⟩,⟨Z2179,Z5220,Z2179,Z2179⟩,⟨(R u88 Z2870 88),Z6416,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 Z758 80),(R Z3978 u72 72),Z7324,(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z5464,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3026,(R Z6630 u108 108),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z6830,(R u65 Z66 65)⟩,⟨Z1128,Z4131,(R (R Z7626 u64 64) u128 128),Z1128⟩,⟨Z1827,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z5990,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z3589,(R (R Z6991 u64 64) u128 128),Z270⟩,⟨Z1344,Z4335,(R (R Z7817 u64 64) u128 128),Z1344⟩,⟨(R u39 Z1983 39),(R (R Z5036 u12 12) u76 76),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2770,Z6182,Z2770,Z2770⟩⟩,⟨⟨Z512,Z3793,(R (R Z7136 u64 64) u128 128),Z512⟩,⟨(R (R Z1465 u76 76) u84 84),Z4595,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2212,Z5265,Z2212,Z2212⟩,⟨Z2942,Z6500,Z2942,Z2942⟩⟩,⟨⟨Z883,(R Z4011 u72 72),(R (R Z7376 u64 64) u128 128),Z883⟩,⟨(R u93 Z1592 93),(R (R Z4786 u72 72) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5598,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3047,Z6676,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3392,Z6850,(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),Z4183,(R (R (R Z7717 u64 64) u108 108) u128 128),(R Z1173 u24 24)⟩,⟨Z1848,(R (R Z4968 u12 12) u76 76),Z1848,Z1848⟩,⟨Z2644,(R (R Z6028 u64 64) u128 128),Z2644,Z2644⟩⟩,⟨⟨Z308,Z3637,(R (R Z7036 u64 64) u128 128),Z308⟩,⟨Z1362,Z4414,(R (R Z7852 u64 64) u128 128),Z1362⟩,⟨Z2042,Z5060,Z2042,Z2042⟩,⟨Z2786,Z6244,Z2786,Z2786⟩⟩,⟨⟨Z558,Z3832,(R (R (R Z7157 u64 64) u108 108) u128 128),Z558⟩,⟨(R u93 Z1489 93),Z4659,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2250,(R Z5342 u84 84),Z2250,Z2250⟩,⟨Z2978,(R Z6544 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z942,(R Z4043 u72 72),Z7513,Z942⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z5708,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3075 u64 64),Z6718,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3180 u64 64),Z6758,(R u65 Z21 65)⟩,⟨Z1003,(R (R Z4078 u12 12) u76 76),(R (R Z7560 u64 64) u128 128),Z1003⟩,⟨Z1759,(R (R Z4918 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2524 49),Z5783,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3465,(R (R Z6882 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z4232,(R (R Z7762 u64 64) u128 128),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R Z1920 u103 103),(R (R Z4993 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u84 84),Z6086,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3684,Z7087,(R (R Z379 u16 16) u24 24)⟩,⟨Z1406,Z4502,Z1406,Z1406⟩,⟨Z2144,Z5162,Z2144,Z2144⟩,⟨(R Z2838 u103 103),Z6368,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z711 80),Z3879,(R (R (R Z7277 u64 64) u108 108) u128 128),(R u80 Z711 80)⟩,⟨(R u29 Z1509 29),Z4723,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),(R Z5397 u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3000,(R (R Z6598 u64 64) u128 128),Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3254,(R (R Z6805 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1101,(R (R Z4108 u12 12) u76 76),Z7599,Z1101⟩,⟨(R Z1814 u103 103),(R (R Z4936 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z5956,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3531,Z6914,Z244⟩,⟨Z1322,(R Z4280 u84 84),(R (R Z7795 u64 64) u128 128),Z1322⟩,⟨Z1957,(R (R Z5014 u12 12) u76 76),Z1957,Z1957⟩,⟨Z2748,Z6146,Z2748,Z2748⟩⟩,⟨⟨Z492,Z3733,(R (R Z7106 u64 64) u128 128),Z492⟩,⟨Z1428,Z4556,Z1428,Z1428⟩,⟨(R Z2184 u108 108),Z5232,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2878,Z6426,Z2878,Z2878⟩⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R Z3983 u72 72),Z7328,(R u112 (R u80 Z807 80) 112)⟩,⟨(R u29 Z1564 29),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z5472,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3031,(R Z6640 u108 108),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,Z6835,(R u65 Z70 65)⟩,⟨(R u88 Z1135 88),Z4147,Z7697,(R u88 Z1135 88)⟩,⟨Z1831,(R (R Z4954 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z5998,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3596,Z7003,Z290⟩,⟨Z1348,Z4362,(R (R (R Z7826 u64 64) u108 108) u128 128),Z1348⟩,⟨(R u39 Z1998 39),(R (R Z5041 u12 12) u76 76),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2774,Z6196,Z2774,Z2774⟩⟩,⟨⟨Z530,Z3800,Z7140,Z530⟩,⟨(R u29 Z1471 29),Z4607,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,Z5276,Z2231,Z2231⟩,⟨Z2953,Z6510,Z2953,Z2953⟩⟩,⟨⟨Z906,(R Z4016 u72 72),(R (R Z7387 u64 64) u128 128),Z906⟩,⟨Z1604,(R (R Z4797 u72 72) u84 84),Z1604,Z1604⟩,⟨(R u112 (R u109 Z2411 109) 112),Z5614,(R u112 (R u109 Z2411 109) 112),(R u112 (R u109 Z2411 109) 112)⟩,⟨Z3051,Z6690,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,(R Z6856 u108 108),(R u65 Z117 65)⟩,⟨(R u88 Z1179 88),(R Z4190 u84 84),(R (R Z7729 u64 64) u128 128),(R u88 Z1179 88)⟩,⟨Z1856,(R (R Z4973 u12 12) u76 76),Z1856,Z1856⟩,⟨Z2648,Z6035,Z2648,Z2648⟩⟩,⟨⟨Z340,Z3644,(R (R Z7052 u64 64) u128 128),Z340⟩,⟨Z1374,Z4430,Z1374,Z1374⟩,⟨(R Z2056 u48 48),Z5072,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2796,Z6256,Z2796,Z2796⟩⟩,⟨⟨(R Z562 u76 76),Z3848,(R (R Z7169 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z4666,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5353 u84 84),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z2984,Z6554,Z2984,Z2984⟩⟩,⟨⟨Z960,(R (R Z4049 u12 12) u76 76),(R (R Z7521 u64 64) u128 128),Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4873 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z5715,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3087,Z6727,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3202,Z6766,(R u65 Z25 65)⟩,⟨(R Z1014 u24 24),(R (R Z4084 u12 12) u76 76),(R (R Z7566 u64 64) u128 128),(R Z1014 u24 24)⟩,⟨Z1763,(R (R Z4922 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z5801,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3493,Z6887,(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1261 29),Z4246,(R Z7769 u108 108),(R u29 Z1261 29)⟩,⟨Z1937,(R (R Z4999 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6102,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3708,Z7092,(R u65 Z441 65)⟩,⟨Z1410,Z4513,Z1410,Z1410⟩,⟨Z2156,Z5188,Z2156,Z2156⟩,⟨Z2843,Z6392,Z2843,Z2843⟩⟩,⟨⟨(R Z745 u16 16),Z3883,(R (R Z7291 u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z4731,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),(R Z5415 u84 84),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3011,Z6606,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3261 u128 128),Z6810,(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),(R (R Z4115 u12 12) u76 76),Z7608,(R Z1117 u24 24)⟩,⟨Z1819,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z5964,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z251,Z3543,Z6926,Z251⟩,⟨Z1329,(R Z4302 u84 84),(R Z7800 u108 108),Z1329⟩,⟨Z1966,(R (R Z5019 u12 12) u76 76),Z1966,Z1966⟩,⟨Z2754,Z6156,Z2754,Z2754⟩⟩,⟨⟨Z504,Z3741,(R Z7121 u108 108),Z504⟩,⟨Z1440,Z4567,Z1440,Z1440⟩,⟨(R Z2188 u108 108),Z5240,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2887 u128 128),Z6436,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z830,(R Z3991 u72 72),Z7344,Z830⟩,⟨(R u29 Z1568 29),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),Z5506,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3035,(R (R (R Z6652 u64 64) u108 108) u128 128),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,Z6840,(R u1 Z89 1)⟩,⟨Z1148,Z4156,Z7701,Z1148⟩,⟨Z1835,(R (R Z4959 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z6006,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3616,(R (R Z7015 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1353,Z4375,Z7833,Z1353⟩,⟨(R u39 Z2002 39),(R (R Z5046 u12 12) u76 76),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2778,Z6212,Z2778,Z2778⟩⟩,⟨⟨(R Z536 u12 12),Z3814,(R Z7145 u108 108),(R Z536 u12 12)⟩,⟨(R u29 Z1476 29),Z4612,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2236 u108 108),Z5302,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,Z6520,Z2965,Z2965⟩⟩,⟨⟨Z927,(R Z4026 u72 72),(R (R Z7397 u64 64) u128 128),Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4816 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2424 109),Z5635,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3060,(R (R Z6698 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,(R (R Z6862 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u88 Z1183 88),Z4199,(R Z7734 u108 108),(R u88 Z1183 88)⟩,⟨(R Z1865 u108 108),(R (R Z4978 u12 12) u76 76),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2652,Z6052,Z2652,Z2652⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3653,Z7058,(R (R Z349 u72 72) u103 103)⟩,⟨Z1383,Z4444,Z1383,Z1383⟩,⟨(R u112 Z2073 112),Z5098,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u39 Z2807 39),Z6276,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3857,(R (R Z7187 u64 64) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z4677,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R Z5373 u84 84),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2988,(R (R Z6566 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z982,(R (R Z4055 u12 12) u76 76),Z7533,Z982⟩,⟨Z1729,(R (R Z4904 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z5754,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6735,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 (R u29 Z3121 29) 45),Z6744,(R u1 Z5 1)⟩,⟨Z988,(R (R Z4066 u12 12) u76 76),(R Z7547 u108 108),Z988⟩,⟨Z1736,(R (R Z4909 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z5771,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z147,Z3455,(R (R (R Z6868 u64 64) u108 108) u128 128),Z147⟩,⟨(R u88 Z1231 88),Z4216,(R (R Z7747 u64 64) u128 128),(R u88 Z1231 88)⟩,⟨(R Z1870 u108 108),(R (R Z4985 u12 12) u76 76),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2662,Z6070,Z2662,Z2662⟩⟩,⟨⟨Z357,Z3674,Z7064,Z357⟩,⟨Z1395,Z4467,Z1395,Z1395⟩,⟨(R u109 Z2115 109),Z5132,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,(R (R Z6292 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z671,Z3868,Z7216,Z671⟩,⟨(R u29 Z1502 29),Z4710,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),(R Z5380 u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2993,Z6578,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3209,Z6795,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z4095 u12 12) u76 76),Z7582,(R u93 Z1070 93)⟩,⟨Z1789,(R (R Z4927 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z5847,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3503,Z6903,(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z4254 u84 84),(R Z7778 u108 108),(R u93 Z1293 93)⟩,⟨Z1947,(R (R Z5005 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z6128,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z3719,Z7099,Z459⟩,⟨Z1415,Z4526,Z1415,Z1415⟩,⟨Z2170,Z5212,Z2170,Z2170⟩,⟨(R (R Z2866 u24 24) u64 64),Z6410,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z3974 u12 12) u72 72) u76 76),Z7321,(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z5448,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3022,Z6620,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z6816,(R u65 Z63 65)⟩,⟨(R u88 Z1122 88),Z4123,Z7618,(R u88 Z1122 88)⟩,⟨Z1824,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z5980,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z262,Z3581,Z6962,Z262⟩,⟨Z1341,Z4322,(R (R Z7811 u64 64) u128 128),Z1341⟩,⟨Z1974,(R (R Z5026 u12 12) u76 76),Z1974,Z1974⟩,⟨Z2764,Z6172,Z2764,Z2764⟩⟩,⟨⟨(R Z509 u76 76),Z3769,Z7128,(R Z509 u76 76)⟩,⟨(R Z1461 u84 84),Z4587,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2209,Z5255,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6494,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4003 u72 72),(R (R Z7361 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z4781 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5588,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3044,Z6668,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,(R (R Z6847 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),Z4176,(R (R Z7711 u64 64) u128 128),(R Z1170 u24 24)⟩,⟨Z1840,(R (R Z4965 u12 12) u76 76),Z1840,Z1840⟩,⟨Z2628,Z6020,Z2628,Z2628⟩⟩,⟨⟨(R Z299 u72 72),Z3632,(R (R Z7026 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1358,Z4387,(R (R Z7847 u64 64) u128 128),Z1358⟩,⟨(R u39 Z2036 39),(R (R Z5055 u12 12) u76 76),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2783,(R (R Z6232 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z555,Z3829,(R Z7153 u108 108),Z555⟩,⟨(R u93 Z1486 93),Z4619,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R Z5324 u84 84),Z2241,Z2241⟩,⟨Z2973,(R (R Z6532 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z934,(R Z4038 u72 72),Z7496,Z934⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4831 u72 72),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2492 49),Z5668,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3068,(R (R Z6712 u64 64) u128 128),Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3151 93) 109),Z6753,(R u1 Z18 1)⟩,⟨Z997,(R (R Z4074 u12 12) u76 76),Z7553,Z997⟩,⟨Z1751,(R (R Z4914 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z5776,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3462,Z6875,(R Z162 u12 12)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4226,(R (R (R Z7753 u64 64) u108 108) u128 128),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R u109 Z1905 109),(R (R Z4990 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2671,Z6078,Z2671,Z2671⟩⟩,⟨⟨(R Z375 u16 16),Z3680,Z7084,(R Z375 u16 16)⟩,⟨Z1402,Z4479,Z1402,Z1402⟩,⟨Z2133,Z5154,Z2133,Z2133⟩,⟨(R Z2834 u103 103),Z6360,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z696,Z3876,Z7259,Z696⟩,⟨(R u29 Z1506 29),Z4716,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R Z5387 u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2997,Z6588,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z35,(R Z3234 u64 64),Z6801,Z35⟩,⟨(R u93 Z1083 93),(R (R Z4105 u12 12) u76 76),(R (R Z7587 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1811,(R (R Z4933 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z5859,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3524,Z6908,(R u65 Z227 65)⟩,⟨Z1310,(R Z4274 u84 84),(R (R Z7786 u64 64) u128 128),Z1310⟩,⟨Z1953,(R (R Z5010 u12 12) u76 76),Z1953,Z1953⟩,⟨Z2742,Z6138,Z2742,Z2742⟩⟩,⟨⟨(R Z481 u12 12),Z3729,Z7103,(R Z481 u12 12)⟩,⟨Z1422,Z4542,Z1422,Z1422⟩,⟨Z2180,Z5223,Z2180,Z2180⟩,⟨Z2872,Z6420,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z759 80),(R Z3979 u72 72),(R Z7325 u108 108),(R u80 Z759 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),Z5466,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3028,(R Z6632 u108 108),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,Z6831,(R u65 Z67 65)⟩,⟨(R u88 Z1132 88),Z4142,(R (R Z7631 u64 64) u128 128),(R u88 Z1132 88)⟩,⟨Z1828,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z5992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3591,Z6993,Z281⟩,⟨Z1345,Z4342,(R Z7818 u108 108),Z1345⟩,⟨(R u39 Z1984 39),(R (R Z5038 u12 12) u76 76),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2771,Z6184,Z2771,Z2771⟩⟩,⟨⟨Z524,Z3794,Z7137,Z524⟩,⟨(R u29 Z1468 29),Z4596,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2215,Z5268,Z2215,Z2215⟩,⟨Z2946,Z6502,Z2946,Z2946⟩⟩,⟨⟨Z894,(R Z4012 u72 72),(R Z7378 u108 108),Z894⟩,⟨(R u93 Z1593 93),(R (R Z4788 u72 72) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5608,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3048,Z6680,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,Z6852,(R u1 Z104 1)⟩,⟨(R u88 Z1175 88),Z4184,Z7718,(R u88 Z1175 88)⟩,⟨Z1850,(R (R Z4969 u12 12) u76 76),Z1850,Z1850⟩,⟨Z2645,Z6030,Z2645,Z2645⟩⟩,⟨⟨(R u39 Z309 39),Z3639,Z7039,(R u39 Z309 39)⟩,⟨Z1368,Z4415,Z1368,Z1368⟩,⟨Z2043,Z5061,Z2043,Z2043⟩,⟨Z2787,Z6250,Z2787,Z2787⟩⟩,⟨⟨(R Z559 u76 76),Z3842,Z7158,(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),Z4660,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2256,(R Z5345 u84 84),Z2256,Z2256⟩,⟨Z2979,Z6546,Z2979,Z2979⟩⟩,⟨⟨Z943,(R Z4044 u72 72),(R Z7515 u108 108),Z943⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4859 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),Z5710,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3077 u64 64),Z6720,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3181 u64 64),Z6759,(R u65 Z22 65)⟩,⟨Z1004,(R (R Z4079 u12 12) u76 76),Z7562,Z1004⟩,⟨Z1760,(R (R Z4919 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2525 49),Z5784,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3467,(R (R Z6883 u64 64) u128 128),(R Z166 u12 12)⟩,⟨Z1254,Z4238,(R (R Z7765 u64 64) u128 128),Z1254⟩,⟨Z1924,(R (R Z4995 u12 12) u76 76),Z1924,Z1924⟩,⟨(R Z2678 u84 84),Z6092,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3688,(R Z7088 u108 108),(R u1 Z408 1)⟩,⟨Z1407,Z4506,Z1407,Z1407⟩,⟨Z2150,Z5163,Z2150,Z2150⟩,⟨(R Z2839 u103 103),(R Z6374 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z714,Z3880,Z7278,Z714⟩,⟨(R u29 Z1510 29),Z4726,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),(R Z5400 u84 84),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3005,(R (R Z6600 u64 64) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3258 u128 128),Z6807,(R u1 Z39 1)⟩,⟨Z1102,(R (R Z4110 u12 12) u76 76),Z7601,Z1102⟩,⟨Z1815,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z5958,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3536,(R (R Z6916 u64 64) u128 128),Z247⟩,⟨Z1323,(R Z4288 u84 84),(R (R Z7796 u64 64) u128 128),Z1323⟩,⟨Z1960,(R (R Z5015 u12 12) u76 76),Z1960,Z1960⟩,⟨Z2749,Z6148,Z2749,Z2749⟩⟩,⟨⟨Z495,Z3735,Z7118,Z495⟩,⟨Z1431,Z4563,Z1431,Z1431⟩,⟨(R Z2185 u108 108),Z5233,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u88 Z2879 88),Z6428,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R Z3986 u72 72) u84 84),Z7329,(R u112 (R u80 Z813 80) 112)⟩,⟨(R u29 Z1565 29),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u112 (R u109 Z2359 109) 112),Z5475,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3032,(R Z6644 u108 108),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,Z6836,(R u65 Z71 65)⟩,⟨(R u88 Z1137 88),Z4152,(R Z7698 u108 108),(R u88 Z1137 88)⟩,⟨Z1832,(R (R Z4955 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z6000,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3613,Z7007,Z291⟩,⟨Z1349,Z4366,(R (R (R Z7829 u64 64) u108 108) u128 128),Z1349⟩,⟨(R u39 Z1999 39),(R (R Z5043 u12 12) u76 76),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2775,Z6198,Z2775,Z2775⟩⟩,⟨⟨Z531,Z3810,Z7141,Z531⟩,⟨(R u29 Z1472 29),Z4608,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,Z5279,Z2232,Z2232⟩,⟨Z2958,Z6512,Z2958,Z2958⟩⟩,⟨⟨Z907,(R Z4022 u72 72),(R (R Z7391 u64 64) u128 128),Z907⟩,⟨Z1606,(R (R Z4798 u72 72) u84 84),Z1606,Z1606⟩,⟨(R u112 (R u109 Z2412 109) 112),Z5615,(R u112 (R u109 Z2412 109) 112),(R u112 (R u109 Z2412 109) 112)⟩,⟨Z3052,Z6692,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3413,Z6857,(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),Z4194,(R (R Z7731 u64 64) u128 128),(R u88 Z1180 88)⟩,⟨Z1857,(R (R Z4975 u12 12) u76 76),Z1857,Z1857⟩,⟨Z2649,Z6036,Z2649,Z2649⟩⟩,⟨⟨Z343,Z3647,Z7054,Z343⟩,⟨Z1380,Z4434,Z1380,Z1380⟩,⟨(R u112 Z2067 112),(R Z5085 u84 84),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u39 Z2797 39),(R Z6266 u108 108),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z563 u76 76),Z3849,(R (R Z7171 u64 64) u128 128),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),Z4668,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5357 u84 84),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z2985,Z6556,Z2985,Z2985⟩⟩,⟨⟨Z962,(R (R Z4050 u12 12) u76 76),Z7527,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z5716,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3093,(R (R Z6730 u64 64) u128 128),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3205 u128 128),Z6773,(R u65 Z26 65)⟩,⟨(R Z1015 u24 24),(R (R Z4086 u12 12) u76 76),Z7578,(R Z1015 u24 24)⟩,⟨Z1765,(R (R Z4923 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z5804,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3495,Z6890,(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1281 93),Z4247,Z7770,(R u93 Z1281 93)⟩,⟨Z1940,(R (R Z5000 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6114,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3710,(R (R Z7094 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1411,Z4514,Z1411,Z1411⟩,⟨Z2157,(R Z5196 u84 84),Z2157,Z2157⟩,⟨Z2846,(R (R Z6398 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z746 u16 16),Z3884,Z7307,(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z4732,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R Z5416 u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3012,Z6608,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3263,(R Z6811 u108 108),(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),(R (R Z4116 u12 12) u76 76),(R (R Z7611 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨Z1820,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z5968,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z258,Z3564,(R (R Z6931 u64 64) u128 128),Z258⟩,⟨Z1330,(R Z4306 u84 84),(R Z7801 u108 108),Z1330⟩,⟨Z1967,(R (R Z5020 u12 12) u76 76),Z1967,Z1967⟩,⟨Z2755,Z6160,Z2755,Z2755⟩⟩,⟨⟨Z505,Z3756,Z7122,Z505⟩,⟨Z1443,Z4576,Z1443,Z1443⟩,⟨Z2189,Z5241,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6440,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z3994 u72 72),(R Z7346 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2363 109),Z5526,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3037,Z6656,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,(R Z6841 u108 108),(R u1 Z90 1)⟩,⟨Z1160,Z4162,Z7702,Z1160⟩,⟨Z1836,(R (R Z4960 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z6008,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3617,(R Z7016 u108 108),(R Z295 u72 72)⟩,⟨Z1354,Z4378,Z7834,Z1354⟩,⟨Z2030,(R (R Z5051 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2779,Z6216,Z2779,Z2779⟩⟩,⟨⟨(R Z537 u12 12),Z3818,Z7146,(R Z537 u12 12)⟩,⟨(R u29 Z1477 29),Z4614,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2237 u108 108),Z5310,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2968,Z6524,Z2968,Z2968⟩⟩,⟨⟨(R Z930 u84 84),(R Z4028 u72 72),Z7490,(R Z930 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4823 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u112 (R u80 Z2470 80) 112),Z5636,(R u112 (R u80 Z2470 80) 112),(R u112 (R u80 Z2470 80) 112)⟩,⟨Z3061,(R (R Z6700 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,(R Z6863 u108 108),(R u65 Z128 65)⟩,⟨(R u88 Z1184 88),Z4202,Z7735,(R u88 Z1184 88)⟩,⟨(R Z1866 u108 108),(R (R Z4979 u12 12) u76 76),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2653,Z6058,Z2653,Z2653⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3654,Z7059,(R (R Z350 u72 72) u103 103)⟩,⟨Z1388,Z4446,Z1388,Z1388⟩,⟨(R (R Z2079 u72 72) u103 103),Z5099,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2809,Z6280,Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3859,Z7202,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z4681,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2300 45),(R Z5375 u84 84),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,(R (R Z6568 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4058 u12 12) u76 76) u84 84),Z7535,(R Z983 u84 84)⟩,⟨Z1730,(R (R (R Z4905 u12 12) u76 76) u84 84),Z1730,Z1730⟩,⟨(R u113 Z2512 113),Z5757,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3102 u108 108),Z6737,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3141 93) 109),(R (R Z6747 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z991,(R (R Z4067 u12 12) u76 76),(R Z7548 u108 108),Z991⟩,⟨Z1737,(R (R Z4910 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z5772,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z148,Z3456,Z6869,Z148⟩,⟨(R u88 Z1236 88),Z4218,(R Z7748 u108 108),(R u88 Z1236 88)⟩,⟨Z1871,(R (R Z4987 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2665,Z6072,Z2665,Z2665⟩⟩,⟨⟨Z360,Z3675,Z7066,Z360⟩,⟨Z1396,Z4470,Z1396,Z1396⟩,⟨(R u109 Z2116 109),Z5138,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2822,Z6350,Z2822,Z2822⟩⟩,⟨⟨(R Z692 u16 16),Z3873,Z7239,(R Z692 u16 16)⟩,⟨(R u29 Z1503 29),Z4711,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),(R Z5381 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2994,Z6580,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,Z6796,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z4097 u12 12) u76 76),Z7583,(R u93 Z1076 93)⟩,⟨Z1799,(R (R Z4928 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z5848,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3505,Z6904,(R u1 Z206 1)⟩,⟨Z1304,(R Z4258 u84 84),(R Z7779 u108 108),Z1304⟩,⟨Z1948,(R (R Z5006 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2731,Z6132,Z2731,Z2731⟩⟩,⟨⟨Z465,Z3722,(R Z7100 u108 108),Z465⟩,⟨Z1417,Z4530,Z1417,Z1417⟩,⟨Z2171,Z5216,Z2171,Z2171⟩,⟨Z2867,Z6412,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7322,(R u80 Z756 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2336 45),Z5454,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3023,Z6624,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3323,(R (R Z6817 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u88 Z1124 88),(R Z4126 u84 84),Z7621,(R u88 Z1124 88)⟩,⟨Z1825,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z5986,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z3582,(R Z6964 u108 108),Z263⟩,⟨Z1342,Z4326,(R (R Z7814 u64 64) u128 128),Z1342⟩,⟨Z1975,(R (R Z5027 u12 12) u76 76),Z1975,Z1975⟩,⟨Z2768,Z6178,Z2768,Z2768⟩⟩,⟨⟨Z510,Z3773,(R Z7130 u108 108),Z510⟩,⟨(R Z1462 u76 76),Z4588,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2210,Z5256,Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z6496,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4006 u72 72),(R (R Z7369 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z4782 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),Z5591,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3045,(R (R Z6670 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,Z6848,(R u1 Z101 1)⟩,⟨(R Z1171 u24 24),Z4178,(R Z7712 u108 108),(R Z1171 u24 24)⟩,⟨Z1845,(R (R Z4966 u12 12) u76 76),Z1845,Z1845⟩,⟨Z2640,Z6024,Z2640,Z2640⟩⟩,⟨⟨Z300,Z3633,(R (R Z7030 u64 64) u128 128),Z300⟩,⟨Z1359,Z4394,(R (R Z7848 u64 64) u128 128),Z1359⟩,⟨(R u39 Z2037 39),(R (R Z5056 u12 12) u76 76),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2784,Z6238,Z2784,Z2784⟩⟩,⟨⟨Z556,Z3830,(R Z7154 u108 108),Z556⟩,⟨(R u93 Z1487 93),Z4620,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2244,(R Z5330 u84 84),Z2244,Z2244⟩,⟨Z2975,Z6534,Z2975,Z2975⟩⟩,⟨⟨Z936,(R Z4040 u72 72),(R (R Z7500 u64 64) u128 128),Z936⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z4835 u72 72),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2493 49),Z5671,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3072,Z6714,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,Z6755,(R u65 Z19 65)⟩,⟨Z998,(R (R Z4075 u12 12) u76 76),Z7555,Z998⟩,⟨Z1755,(R (R Z4915 u12 12) u76 76),Z1755,Z1755⟩,⟨Z2522,Z5777,Z2522,Z2522⟩⟩,⟨⟨(R Z163 u12 12),Z3463,(R (R Z6877 u64 64) u128 128),(R Z163 u12 12)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4227,Z7754,(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u109 Z1906 109),(R (R Z4991 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,Z6080,Z2675,Z2675⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3682,Z7085,(R (R Z377 u16 16) u24 24)⟩,⟨Z1403,Z4490,Z1403,Z1403⟩,⟨Z2136,Z5159,Z2136,Z2136⟩,⟨(R Z2836 u103 103),Z6362,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z708 80),Z3877,(R Z7272 u108 108),(R u80 Z708 80)⟩,⟨(R u29 Z1507 29),Z4718,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),(R Z5388 u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2998,Z6592,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3235 u64 64),Z6802,(R u1 Z36 1)⟩,⟨Z1091,(R (R Z4106 u12 12) u76 76),(R (R Z7596 u64 64) u128 128),Z1091⟩,⟨(R Z1812 u103 103),(R (R Z4934 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z5860,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,Z6909,(R u65 Z232 65)⟩,⟨Z1316,(R Z4276 u84 84),(R (R Z7790 u64 64) u128 128),Z1316⟩,⟨Z1954,(R (R Z5011 u12 12) u76 76),Z1954,Z1954⟩,⟨Z2743,Z6140,Z2743,Z2743⟩⟩,⟨⟨(R Z483 u12 12),Z3730,Z7104,(R Z483 u12 12)⟩,⟨Z1424,Z4546,Z1424,Z1424⟩,⟨Z2182,Z5224,Z2182,Z2182⟩,⟨(R u88 Z2873 88),(R Z6422 u108 108),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z776,(R Z3980 u72 72),Z7326,Z776⟩,⟨(R u29 Z1556 29),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z5469,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3029,(R Z6636 u108 108),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R Z6832 u108 108),(R u65 Z68 65)⟩,⟨(R u88 Z1133 88),Z4143,(R (R Z7632 u64 64) u128 128),(R u88 Z1133 88)⟩,⟨Z1829,(R (R Z4952 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2602 113),Z5994,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3594,(R (R Z7000 u64 64) u128 128),Z282⟩,⟨Z1346,Z4346,(R Z7820 u108 108),Z1346⟩,⟨(R u39 Z1987 39),(R (R Z5039 u12 12) u76 76),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2772,Z6190,Z2772,Z2772⟩⟩,⟨⟨Z525,Z3797,(R Z7138 u108 108),Z525⟩,⟨(R u29 Z1469 29),Z4599,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,Z5273,Z2229,Z2229⟩,⟨Z2947,(R Z6506 u108 108),Z2947,Z2947⟩⟩,⟨⟨Z896,(R Z4014 u72 72),(R (R (R Z7382 u64 64) u108 108) u128 128),Z896⟩,⟨(R u93 Z1594 93),(R (R Z4792 u72 72) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z5610,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3049,(R (R Z6686 u64 64) u128 128),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,Z6854,(R u65 Z115 65)⟩,⟨(R u88 Z1177 88),Z4186,(R (R Z7722 u64 64) u128 128),(R u88 Z1177 88)⟩,⟨Z1851,(R (R Z4970 u12 12) u76 76),Z1851,Z1851⟩,⟨Z2646,Z6032,Z2646,Z2646⟩⟩,⟨⟨(R u39 Z310 39),Z3641,Z7044,(R u39 Z310 39)⟩,⟨Z1369,Z4418,Z1369,Z1369⟩,⟨Z2046,Z5067,Z2046,Z2046⟩,⟨Z2792,Z6252,Z2792,Z2792⟩⟩,⟨⟨(R Z560 u76 76),Z3843,(R (R Z7162 u64 64) u128 128),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),Z4662,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z5349 u84 84),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z2982,Z6548,Z2982,Z2982⟩⟩,⟨⟨Z945,(R Z4046 u72 72),Z7518,Z945⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4864 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z5713,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3080,(R Z6724 u108 108),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3182 u64 64),(R (R Z6763 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z4082 u12 12) u76 76),(R (R Z7563 u64 64) u128 128),Z1005⟩,⟨Z1761,(R (R Z4920 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2526 49),Z5786,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3488,Z6884,(R Z167 u12 12)⟩,⟨(R u29 Z1255 29),Z4240,(R (R Z7767 u64 64) u128 128),(R u29 Z1255 29)⟩,⟨Z1931,(R (R Z4996 u12 12) u76 76),Z1931,Z1931⟩,⟨(R Z2679 u84 84),(R (R Z6098 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3691,Z7089,(R u65 Z434 65)⟩,⟨Z1408,Z4507,Z1408,Z1408⟩,⟨Z2151,Z5180,Z2151,Z2151⟩,⟨Z2840,Z6378,Z2840,Z2840⟩⟩,⟨⟨Z722,Z3881,(R (R Z7282 u64 64) u128 128),Z722⟩,⟨(R u93 Z1527 93),Z4727,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R Z5401 u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,(R Z6602 u108 108),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3259 u128 128),Z6808,(R u1 Z40 1)⟩,⟨Z1114,(R (R Z4111 u12 12) u76 76),(R (R Z7604 u64 64) u128 128),Z1114⟩,⟨(R Z1817 u103 103),(R (R (R Z4938 u12 12) u76 76) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z5960,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z249,Z3540,Z6919,Z249⟩,⟨Z1327,(R Z4292 u84 84),(R Z7797 u108 108),Z1327⟩,⟨Z1962,(R (R Z5017 u12 12) u76 76),Z1962,Z1962⟩,⟨Z2750,Z6152,Z2750,Z2750⟩⟩,⟨⟨Z502,Z3737,Z7119,Z502⟩,⟨(R Z1437 u12 12),Z4565,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2186 u108 108),Z5234,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u88 Z2882 88),Z6432,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R (R Z3988 u72 72) u84 84),Z7330,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u29 Z1566 29),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),Z5478,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3033,(R Z6648 u108 108),Z3033,Z3033⟩⟩⟩,⟨⟨⟨Z87,Z3337,(R (R Z6838 u64 64) u128 128),Z87⟩,⟨Z1140,Z4154,Z7699,Z1140⟩,⟨Z1833,(R (R Z4956 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z6002 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3614,(R (R Z7008 u64 64) u128 128),Z292⟩,⟨Z1350,Z4367,(R (R (R Z7831 u64 64) u108 108) u128 128),Z1350⟩,⟨(R u39 Z2000 39),(R (R Z5044 u12 12) u76 76),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2776,Z6200,Z2776,Z2776⟩⟩,⟨⟨Z532,Z3811,Z7143,Z532⟩,⟨(R u29 Z1473 29),Z4610,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,Z5292,Z2233,Z2233⟩,⟨Z2959,Z6516,Z2959,Z2959⟩⟩,⟨⟨Z908,(R Z4023 u72 72),(R (R Z7394 u64 64) u128 128),Z908⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4803 u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2420 109),Z5616,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3054,Z6694,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,Z6858,(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),Z4195,(R (R Z7732 u64 64) u128 128),(R u88 Z1181 88)⟩,⟨Z1860,(R (R Z4976 u12 12) u76 76),Z1860,Z1860⟩,⟨Z2650,Z6046,Z2650,Z2650⟩⟩,⟨⟨(R Z347 u72 72),Z3649,Z7055,(R Z347 u72 72)⟩,⟨Z1381,Z4435,Z1381,Z1381⟩,⟨Z2068,Z5093,Z2068,Z2068⟩,⟨(R u39 Z2801 39),Z6270,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z564,Z3854,Z7175,Z564⟩,⟨(R u93 Z1495 93),Z4671,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),(R Z5360 u84 84),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2986,Z6560,Z2986,Z2986⟩⟩,⟨⟨Z979,(R (R Z4051 u12 12) u76 76),(R (R Z7530 u64 64) u128 128),Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z5719,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6732,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3206 u128 128),Z6774,(R u65 Z27 65)⟩,⟨Z1042,(R (R Z4087 u12 12) u76 76),Z7579,Z1042⟩,⟨(R u39 Z1770 39),(R (R Z4924 u12 12) u76 76),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2530 49),Z5806,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3496,Z6892,(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z4248,Z7774,(R u93 Z1286 93)⟩,⟨Z1943,(R (R Z5001 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6118,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3715,Z7096,(R u65 Z447 65)⟩,⟨Z1412,Z4515,Z1412,Z1412⟩,⟨Z2158,(R Z5197 u84 84),Z2158,Z2158⟩,⟨Z2852,(R (R Z6400 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z747 u16 16),Z3885,Z7309,(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),Z5433,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3016,Z6612,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,Z6812,(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),(R (R Z4117 u12 12) u76 76),(R Z7612 u108 108),(R Z1119 u24 24)⟩,⟨Z1821,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z5974,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z259,Z3566,Z6954,Z259⟩,⟨Z1335,(R Z4310 u84 84),(R (R (R Z7802 u64 64) u108 108) u128 128),Z1335⟩,⟨Z1969,(R (R Z5022 u12 12) u76 76),Z1969,Z1969⟩,⟨Z2757,(R (R Z6166 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R Z506 u76 76),Z3763,Z7124,(R Z506 u76 76)⟩,⟨Z1446,Z4583,Z1446,Z1446⟩,⟨Z2197,Z5245,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6444,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z3995 u72 72),Z7347,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z4765 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z5531,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3038,Z6658,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,Z6842,(R u1 Z91 1)⟩,⟨Z1161,Z4165,Z7703,Z1161⟩,⟨Z1837,(R (R Z4962 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6012,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3618,(R Z7017 u108 108),(R Z296 u72 72)⟩,⟨Z1355,Z4379,(R (R Z7839 u64 64) u128 128),Z1355⟩,⟨(R u39 Z2031 39),(R (R Z5052 u12 12) u76 76),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2780,Z6218,Z2780,Z2780⟩⟩,⟨⟨Z550,Z3823,Z7148,Z550⟩,⟨(R u29 Z1483 29),Z4615,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2238 u108 108),Z5311,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2969,Z6526,Z2969,Z2969⟩⟩,⟨⟨(R Z931 u84 84),(R Z4034 u72 72),Z7491,(R Z931 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4824 u72 72),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u112 (R u80 Z2476 80) 112),Z5641,(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,⟨Z3062,Z6704,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,(R Z6864 u108 108),(R u65 Z129 65)⟩,⟨Z1193,Z4206,(R (R Z7740 u64 64) u128 128),Z1193⟩,⟨Z1867,(R (R Z4980 u12 12) u76 76),Z1867,Z1867⟩,⟨Z2654,Z6060,Z2654,Z2654⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3656,Z7060,(R (R Z351 u72 72) u103 103)⟩,⟨Z1389,Z4454,Z1389,Z1389⟩,⟨Z2083,Z5109,Z2083,Z2083⟩,⟨Z2815,Z6284,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3860,Z7204,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z4682,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),(R Z5376 u84 84),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,Z6572,Z2990,Z2990⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4059 u12 12) u76 76) u84 84),(R (R Z7538 u64 64) u128 128),(R Z984 u84 84)⟩,⟨Z1733,(R (R Z4906 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z5760,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6739,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u109 (R u93 Z3147 93) 109),Z6750,(R u1 Z10 1)⟩,⟨Z992,(R (R Z4070 u12 12) u76 76),(R (R (R Z7551 u64 64) u108 108) u128 128),Z992⟩,⟨Z1749,(R (R Z4911 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z5773,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z157,Z3458,Z6872,Z157⟩,⟨(R u88 Z1242 88),Z4219,(R Z7749 u108 108),(R u88 Z1242 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z4988 u12 12) u76 76),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2666,(R Z6074 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z366,Z3677,(R (R Z7067 u64 64) u128 128),Z366⟩,⟨Z1400,Z4474,Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z5146,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,Z6352,Z2828,Z2828⟩⟩,⟨⟨(R Z694 u16 16),Z3874,Z7246,(R Z694 u16 16)⟩,⟨(R u29 Z1504 29),Z4714,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),(R Z5383 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2995,Z6584,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3232 u64 64),Z6797,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z4098 u12 12) u76 76),Z7584,(R u93 Z1077 93)⟩,⟨Z1800,(R (R Z4930 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z5852,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,Z6906,(R u65 Z221 65)⟩,⟨Z1307,(R Z4266 u84 84),(R Z7780 u108 108),Z1307⟩,⟨Z1950,(R (R Z5008 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2734,Z6134,Z2734,Z2734⟩⟩,⟨⟨Z466,Z3725,Z7101,Z466⟩,⟨Z1418,Z4538,Z1418,Z1418⟩,⟨Z2172,Z5219,Z2172,Z2172⟩,⟨Z2869,Z6414,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7323,(R u80 Z757 80)⟩,⟨Z1553,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z5458,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3024,(R (R Z6628 u64 64) u128 128),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,Z6829,(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),Z4130,(R (R Z7622 u64 64) u128 128),(R u88 Z1125 88)⟩,⟨Z1826,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z5988,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,Z3585,Z6984,Z267⟩,⟨Z1343,Z4334,(R (R Z7816 u64 64) u128 128),Z1343⟩,⟨Z1976,(R (R Z5028 u12 12) u76 76),Z1976,Z1976⟩,⟨Z2769,Z6180,Z2769,Z2769⟩⟩,⟨⟨(R Z511 u76 76),Z3774,Z7131,(R Z511 u76 76)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4594,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2211,Z5262,Z2211,Z2211⟩,⟨(R u113 Z2939 113),Z6498,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4007 u72 72),Z7371,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R Z4783 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z5596,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3046,(R (R Z6672 u64 64) u128 128),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3373,(R Z6849 u108 108),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),Z4182,(R Z7716 u108 108),(R Z1172 u24 24)⟩,⟨Z1847,(R (R Z4967 u12 12) u76 76),Z1847,Z1847⟩,⟨Z2642,(R (R Z6026 u64 64) u128 128),Z2642,Z2642⟩⟩,⟨⟨Z302,Z3635,(R (R Z7033 u64 64) u128 128),Z302⟩,⟨Z1360,Z4406,(R (R Z7850 u64 64) u128 128),Z1360⟩,⟨(R u39 Z2040 39),Z5059,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2785,Z6242,Z2785,Z2785⟩⟩,⟨⟨Z557,Z3831,(R Z7156 u108 108),Z557⟩,⟨(R u93 Z1488 93),Z4658,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2245,(R Z5337 u84 84),Z2245,Z2245⟩,⟨Z2976,Z6536,Z2976,Z2976⟩⟩,⟨⟨Z941,(R Z4042 u72 72),Z7512,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z5695,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3074 u64 64),Z6717,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3179 u64 64),(R Z6757 u108 108),(R u65 Z20 65)⟩,⟨Z999,(R (R Z4077 u12 12) u76 76),(R (R Z7556 u64 64) u128 128),Z999⟩,⟨Z1756,(R (R Z4917 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z5778,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z164,Z3464,(R (R Z6880 u64 64) u128 128),Z164⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z4231,(R (R Z7758 u64 64) u128 128),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R u109 Z1917 109),(R (R Z4992 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2676 u84 84),Z6084,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3683,Z7086,(R (R Z378 u16 16) u24 24)⟩,⟨Z1404,Z4498,Z1404,Z1404⟩,⟨Z2138,Z5161,Z2138,Z2138⟩,⟨(R Z2837 u103 103),Z6366,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 Z710 80),Z3878,(R Z7273 u108 108),(R u80 Z710 80)⟩,⟨(R u29 Z1508 29),Z4719,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),(R Z5389 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z6596,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3237,Z6804,(R u1 Z37 1)⟩,⟨Z1095,(R (R Z4107 u12 12) u76 76),Z7597,Z1095⟩,⟨(R Z1813 u103 103),(R (R Z4935 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),Z5954,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,(R Z6910 u108 108),(R u65 Z233 65)⟩,⟨Z1321,(R Z4277 u84 84),(R (R Z7793 u64 64) u128 128),Z1321⟩,⟨Z1956,(R (R Z5012 u12 12) u76 76),Z1956,Z1956⟩,⟨Z2745,(R Z6142 u108 108),Z2745,Z2745⟩⟩,⟨⟨Z491,Z3732,Z7105,Z491⟩,⟨Z1426,Z4550,Z1426,Z1426⟩,⟨(R Z2183 u108 108),Z5229,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u88 Z2876 88),(R Z6424 u108 108),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 Z806 80),(R Z3982 u72 72),Z7327,(R u80 Z806 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z5471,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3030,(R Z6638 u108 108),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3331,Z6834,(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),Z4146,(R (R Z7696 u64 64) u128 128),(R u88 Z1134 88)⟩,⟨Z1830,(R (R Z4953 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z5996,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3595,Z7001,Z283⟩,⟨Z1347,Z4358,(R (R (R Z7822 u64 64) u108 108) u128 128),Z1347⟩,⟨(R u39 Z1996 39),(R (R Z5040 u12 12) u76 76),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2773,Z6192,Z2773,Z2773⟩⟩,⟨⟨Z529,Z3799,Z7139,Z529⟩,⟨(R u29 Z1470 29),Z4606,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z5275,Z2230,Z2230⟩,⟨Z2952,(R Z6508 u108 108),Z2952,Z2952⟩⟩,⟨⟨Z897,(R Z4015 u72 72),Z7383,Z897⟩,⟨(R u93 Z1595 93),(R (R Z4796 u72 72) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u112 (R u109 Z2409 109) 112),Z5611,(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,⟨Z3050,(R (R Z6688 u64 64) u128 128),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,(R (R Z6855 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u88 Z1178 88),Z4187,(R (R Z7726 u64 64) u128 128),(R u88 Z1178 88)⟩,⟨Z1854,(R (R Z4972 u12 12) u76 76),Z1854,Z1854⟩,⟨Z2647,Z6034,Z2647,Z2647⟩⟩,⟨⟨(R u39 Z320 39),Z3642,Z7045,(R u39 Z320 39)⟩,⟨Z1370,Z4426,Z1370,Z1370⟩,⟨Z2049,Z5070,Z2049,Z2049⟩,⟨(R u39 Z2795 39),Z6254,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z561 u76 76),Z3847,(R (R Z7166 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),Z4663,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2266 u12 12),(R Z5350 u84 84),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2983,Z6552,Z2983,Z2983⟩⟩,⟨⟨Z959,(R Z4047 u72 72),Z7519,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4866 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z5714,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3082,Z6725,Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3183,Z6765,(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4083 u12 12) u76 76),(R (R Z7565 u64 64) u128 128),Z1009⟩,⟨Z1762,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1762,Z1762⟩,⟨(R u49 Z2527 49),Z5787,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3489,Z6885,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1260 29),Z4242,(R (R Z7768 u64 64) u128 128),(R u29 Z1260 29)⟩,⟨Z1936,(R (R Z4998 u12 12) u76 76),Z1936,Z1936⟩,⟨(R Z2680 u84 84),(R (R Z6100 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3707,Z7091,(R u65 Z440 65)⟩,⟨Z1409,Z4510,Z1409,Z1409⟩,⟨Z2152,Z5182,Z2152,Z2152⟩,⟨Z2841,Z6386,Z2841,Z2841⟩⟩,⟨⟨Z724,Z3882,(R (R Z7289 u64 64) u128 128),Z724⟩,⟨(R u93 Z1528 93),Z4730,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),(R Z5412 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3009,(R Z6604 u108 108),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3260 u128 128),Z6809,(R u1 Z41 1)⟩,⟨(R Z1116 u24 24),(R (R Z4114 u12 12) u76 76),Z7606,(R Z1116 u24 24)⟩,⟨Z1818,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1818,Z1818⟩,⟨Z2575,Z5962,Z2575,Z2575⟩⟩,⟨⟨Z250,Z3542,Z6924,Z250⟩,⟨Z1328,(R Z4298 u84 84),(R Z7798 u108 108),Z1328⟩,⟨Z1963,(R (R Z5018 u12 12) u76 76),Z1963,Z1963⟩,⟨Z2752,Z6154,Z2752,Z2752⟩⟩,⟨⟨Z503,Z3738,Z7120,Z503⟩,⟨(R Z1439 u12 12),Z4566,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2187,Z5237,Z2187,Z2187⟩,⟨(R u88 Z2885 88),Z6434,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z3990 u72 72),(R (R Z7331 u64 64) u128 128),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),Z5498,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3034,(R (R (R Z6650 u64 64) u108 108) u128 128),Z3034,Z3034⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z6839,Z88⟩,⟨Z1146,Z4155,Z7700,Z1146⟩,⟨Z1834,(R (R Z4957 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R Z6004 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3615,(R Z7009 u108 108),Z293⟩,⟨Z1351,Z4374,(R (R (R Z7832 u64 64) u108 108) u128 128),Z1351⟩,⟨(R u39 Z2001 39),(R (R Z5045 u12 12) u76 76),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2777,Z6210,Z2777,Z2777⟩⟩,⟨⟨(R Z535 u12 12),Z3813,(R (R Z7144 u64 64) u128 128),(R Z535 u12 12)⟩,⟨(R u29 Z1474 29),Z4611,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,Z5300,Z2235,Z2235⟩,⟨Z2962,Z6518,Z2962,Z2962⟩⟩,⟨⟨Z926,(R Z4024 u72 72),(R (R Z7396 u64 64) u128 128),Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z4810 u72 72),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2421 109),Z5634,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3055,Z6696,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3418,Z6861,(R u65 Z126 65)⟩,⟨(R u88 Z1182 88),Z4198,Z7733,(R u88 Z1182 88)⟩,⟨Z1863,(R (R Z4977 u12 12) u76 76),Z1863,Z1863⟩,⟨Z2651,Z6050,Z2651,Z2651⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3651,Z7057,(R (R Z348 u72 72) u103 103)⟩,⟨Z1382,Z4442,Z1382,Z1382⟩,⟨(R u112 Z2070 112),Z5096,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u39 Z2804 39),Z6272,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3855,Z7177,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z4672,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),(R Z5363 u84 84),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2987,Z6564,Z2987,Z2987⟩⟩,⟨⟨Z980,(R (R Z4054 u12 12) u76 76),(R Z7532 u108 108),Z980⟩,⟨Z1712,(R Z4901 u72 72),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z5742,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3100 u128 128),Z6734,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3207 u128 128),(R (R Z6778 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R (R Z4088 u12 12) u76 76),Z7580,(R u29 Z1044 29)⟩,⟨(R u39 Z1782 39),(R (R Z4925 u12 12) u76 76),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2531 49),Z5814,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3498,(R Z6894 u108 108),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),Z4250,(R (R Z7775 u64 64) u128 128),(R u93 Z1287 93)⟩,⟨Z1945,(R (R Z5002 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6120,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3716,Z7097,(R u65 Z452 65)⟩,⟨Z1413,Z4518,Z1413,Z1413⟩,⟨Z2159,(R Z5198 u84 84),Z2159,Z2159⟩,⟨(R (R Z2864 u24 24) u64 64),Z6406,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z3886,Z7314,(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z5437,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3018,Z6614,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z6813,(R u1 Z45 1)⟩,⟨Z1120,(R (R Z4118 u12 12) u76 76),(R Z7613 u108 108),Z1120⟩,⟨Z1822,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z5976,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z260,Z3572,(R (R Z6958 u64 64) u128 128),Z260⟩,⟨Z1336,(R Z4311 u84 84),Z7803,Z1336⟩,⟨Z1971,(R (R Z5023 u12 12) u76 76),Z1971,Z1971⟩,⟨Z2762,(R (R Z6168 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z507 u76 76),Z3765,Z7125,(R Z507 u76 76)⟩,⟨Z1452,Z4584,Z1452,Z1452⟩,⟨Z2198,Z5247,Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z3998 u72 72),Z7351,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R Z4772 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2365 109),Z5574,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3042,Z6660,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3353,Z6843,(R u1 Z92 1)⟩,⟨Z1167,Z4174,(R (R Z7704 u64 64) u128 128),Z1167⟩,⟨Z1838,(R (R Z4963 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z6014,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3619,(R (R (R Z7021 u64 64) u108 108) u128 128),(R Z297 u72 72)⟩,⟨Z1356,Z4383,(R (R Z7841 u64 64) u128 128),Z1356⟩,⟨(R u39 Z2033 39),(R (R Z5053 u12 12) u76 76),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2781,Z6220,Z2781,Z2781⟩⟩,⟨⟨Z551,Z3826,Z7150,Z551⟩,⟨(R u93 Z1484 93),Z4616,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2239 u108 108),Z5312,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2970,Z6528,Z2970,Z2970⟩⟩,⟨⟨(R Z932 u84 84),(R Z4035 u72 72),Z7492,(R Z932 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4825 u72 72),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R u112 (R Z2482 u108 108) 112) u128 128),Z5653,(R (R u112 (R Z2482 u108 108) 112) u128 128),(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨Z3066,(R (R Z6708 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,(R Z6866 u108 108),(R u65 Z130 65)⟩,⟨Z1200,Z4210,(R Z7741 u108 108),Z1200⟩,⟨(R Z1868 u108 108),(R (R Z4981 u12 12) u76 76),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2659,Z6064,Z2659,Z2659⟩⟩,⟨⟨(R Z352 u103 103),Z3671,(R Z7061 u108 108),(R Z352 u103 103)⟩,⟨Z1391,Z4458,Z1391,Z1391⟩,⟨(R u45 Z2084 45),Z5120,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z6288,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3861,Z7210,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z4686,Z1500,Z1500⟩,⟨(R u45 Z2306 45),(R Z5378 u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2991,(R Z6574 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4062 u12 12) u76 76),(R (R Z7545 u64 64) u128 128),(R Z985 u84 84)⟩,⟨Z1734,(R (R Z4907 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z5768,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6741 u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36342 ok36342)
