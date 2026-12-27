import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s29822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 129755526299716) (lf 57349)) (node (lf 101716168335497) (lf 7527091322972686172188) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 963870384271835190) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 96766150443016) (lf 15906676901) (lf 15906676901))) (node (node (lf 4899020807) (lf 783715955829489692) (lf 4899020807) (lf 4899020807)) (node (lf 131403519221903) (lf 819742002056183838) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 85221681618958) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538450182190) (lf 101164465455116) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161191059) (lf 94568939372588) (lf 14161191059) (lf 14161191059)) (node (lf 65425170178103) (lf 105564391587904) (lf 65425170178103) (lf 65425170178103)) (node (lf 12544308438262509879316) (lf 1130494776001740822) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974953) (lf 9076734911060837531662) (lf 974953) (lf 974953))) (node (node (lf 10551960982613777399830) (lf 1135019264605519939) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 810743595673223214) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 1130533261996294212) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 107763145932836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3359067) (lf 135253889826896) (lf 1204363)) (node (lf 8560118005452542083208) (lf 7822338307344378200092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 98531217821735768159698950) (lf 918839885556187200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 127552476479496) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167620109) (lf 85770363232284) (lf 5167620109) (lf 5167620109)) (node (lf 4362477613) (lf 86869874950174) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301325) (lf 1130534357481406472) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723297968) (lf 114358605185036) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14295670933) (lf 864790095440904244) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322663) (lf 1008922876038611028) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1130500274633703462) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852565098911132447113276) (lf 101165002326036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123158188507292) (lf 1135030262339436640) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058205) (lf 8265042160611307880494) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 1044949473161969744) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 107763280150566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 783718704742776862) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 918844280381472840) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 7674512144379207122956) (lf 15638012073) (lf 15638012073))) (node (node (lf 5301723147) (lf 1008913529518686238) (lf 5301723147) (lf 5301723147)) (node (lf 12282405043) (lf 94569275310124) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 1130534357749841932) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389566549) (lf 6493929531958414721038) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532423) (lf 918839888039215168) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719529) (lf 810742499382820908) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 1130511270421233712) (lf 761931) (lf 761931)) (node (lf 8389402689) (lf 7674593214670058078230) (lf 8389402689) (lf 8389402689))) (node (node (lf 125905692598437) (lf 8264852999531353325596) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 7379562419573154644020) (lf 8523341855) (lf 8523341855)) (node (lf 876579) (lf 1130538761970434152) (lf 876579) (lf 876579)) (node (lf 3178801) (lf 7674728336952530599984) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 8707655931444491223180) (lf 774706005782396958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936859236700815496) (lf 9298167931624653324364) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726093) (lf 7305658327697637818380) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288457229) (lf 116561320149076) (lf 3288457229) (lf 3288457229)) (node (lf 93091568025198314593337364) (lf 1008905283852566580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 936833944174329870) (lf 15101206729) (lf 15101206729)) (node (lf 8523800663) (lf 7674638246268285353998) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302683) (lf 105564056043584) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 9298059827641410191404) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 12349300792) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 114359276273686) (lf 3211529) (lf 3211529))) (node (node (lf 100617059377319) (lf 7379472334386467536924) (lf 100617059377319) (lf 100617059377319)) (node (lf 869299194305118384) (lf 1135006070600597556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 7674485120582419595272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 107764488110136) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 8707908145663846449220) (lf 548871)) (node (lf 97318121808009) (lf 7379562406379015110684) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 7527172407557188288576) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 7305739390291907379208) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11342520453) (lf 864776894858919964) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 7822284265248361283614) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 698136016694919176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 9076626823570268815372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 1135001675037114412) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 1008916278968844360) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 1130517865746268182) (lf 134705007206597) (lf 134705007206597)) (node (lf 958521) (lf 134149948997646) (lf 958521) (lf 958521))) (node (node (lf 14966579343) (lf 112163273293900) (lf 14966579343) (lf 14966579343)) (node (lf 8389140541) (lf 7527091332868290822190) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 936857584546742342) (lf 15101304989) (lf 15101304989)) (node (lf 3359007) (lf 129753378816036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 135255500439656) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 918820094346887196) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 1135012667535769664) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 135249057988616) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 783715955963707422) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 963857190132301854) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 1130494775330652172) (lf 130305886822541) (lf 130305886822541)) (node (lf 129757943038128) (lf 9076734909961325903884) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 47832447049751) (lf 1135014320561684532) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1135030262674980960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1130512369261789222) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 7674737328758622568468) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 417827) (lf 123153758814275) (lf 417827) (lf 417827)) (node (lf 16980091037) (lf 8265060175009817395246) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 1130537660848177232) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 127554489745446) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 900812295054622750) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 1008916274136858696) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 6493929530858903093260) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 94569275613228) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 918829992770109486) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 1130485979371716622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 7674521152677973508110) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659209) (lf 105558351306816) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 819749698637578284) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 11812429872) (lf 1007711) (lf 1007711)) (node (lf 3219847) (lf 7231916392896497319958) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 783718704608559132) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9298023803242437673012) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1130538762373087342) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 7674737344151785357360) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 8264925058224903012382) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 117656200593486) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484325) (lf 8707610877302113878028) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219407) (lf 138551552704636) (lf 5436219407) (lf 5436219407)) (node (lf 134702591025317) (lf 918834390816620598) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718215763) (lf 1130531059349127182) (lf 7718215763) (lf 7718215763)) (node (lf 69826975031351) (lf 7674674275065304383502) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020865789331144716) (lf 1008916278633300040) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056381) (lf 8265060173910305767468) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1130534360702631992) (lf 1663131) (lf 1663131)) (node (lf 3408145) (lf 134150485868566) (lf 3408145) (lf 3408145))) (node (node (lf 127005875364007) (lf 9297933718055750565916) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 7822284278442500816950) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 7305577260705321746440) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 129755660517446) (lf 1138821)) (node (lf 128104447385737) (lf 7896071240443822080028) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 8265042170506912530496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 107761266884616) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 918820090991370268) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 864777998329970718) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 1130504670667014152) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927441) (lf 8560172032700990390284) (lf 16040927441) (lf 16040927441))) (node (node (lf 12147925139) (lf 810743601377476654) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 954875282463555660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364932) (lf 1130534358420930582) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040507) (lf 91269397528596) (lf 1040507) (lf 1040507))) (node (node (lf 15100797085) (lf 138546787237955) (lf 15100797085) (lf 15100797085)) (node (lf 4094009373) (lf 819750798149206062) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 1130531063107223622) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 6789194543922755797030) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 135255903092846) (lf 2483101701)) (node (lf 15772000427) (lf 8265096193911231774748) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 9298113881832055013440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 6789041407241773760524) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 864777994370547742) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751766697) (lf 783720904437121068) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898132620) (lf 1130511268005314572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 134149814779916) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1130531060959739942) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040509) (lf 127553281785876) (lf 1040509) (lf 1040509))) (node (node (lf 1466531) (lf 138551552360572) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 1135002771931119662) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 15838961772) (lf 14967038111) (lf 14967038111)) (node (lf 3440941) (lf 135251071254566) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 92369580965918) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 9298167929425630068808) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 8707538819708075819020) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 100066833752118) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579221) (lf 1135002774884286510) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465225) (lf 792718756098211854) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 6494001589552452780046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1515669) (lf 963875884313002048) (lf 1515669) (lf 1515669)) (node (lf 516157) (lf 7822284272944942678060) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1130533260654116912) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 8707655918795945803798) (lf 3350935) (lf 3350935))) (node (node (lf 8412490009117514285188) (lf 900812294920405020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 918833288486420532) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 6789032397843495747592) (lf 1990887) (lf 1990887)) (node (lf 3211577) (lf 9002947953457562779696) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 7527082316872943042590) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 963886876946251860) (lf 15772262603) (lf 15772262603)) (node (lf 16980484269) (lf 96766418878476) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219401) (lf 878297596391964716) (lf 5436219401) (lf 5436219401)) (node (lf 9002857885867424759972) (lf 1135007172930797622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 1130537656418992142) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259766) (lf 107761669537806) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 85837127663780156267462668) (lf 109959619084355) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 1008900880974069804) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 891820488761327684) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 6789194542823244169252) (lf 3195157) (lf 3195157))) (node (node (lf 8486322024707295297670) (lf 7822203199355556839452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 8265042165009354391606) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 82472499068936) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 130854232637496) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 127557308317776) (lf 1138823)) (node (lf 128105521160329) (lf 8265042150715703230492) (lf 128105521160329) (lf 128105521160329)) (node (lf 47834058006599) (lf 7822338327135587500096) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 114358336749576) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 1008892084880957468) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 8265060166213724373022) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 10402988040) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709681) (lf 108861046964236) (lf 15906709681) (lf 15906709681))) (node (node (lf 12147990677) (lf 1008901984982138926) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 117659019165774) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 891802896575283236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 96766955749396) (lf 2056435) (lf 2056435))) (node (node (lf 1581213) (lf 1135023667417153620) (lf 1581213) (lf 1581213)) (node (lf 12953559213) (lf 7896071250339426730030) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 1130537660177088582) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 96768163708966) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 9298167905236374257692) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 963875881829974080) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 8559928838321111941132) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980775231620) (lf 86866653634590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864788446912544936) (lf 918828893258481708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 44535523106831) (lf 10403020812) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224480056519836713138) (lf 9003074034455920082956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 107214598553654) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 828759092217905179) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040449) (lf 90170020102166) (lf 1040449) (lf 1040449))) (node (node (lf 10773348927598900822020) (lf 7084261378811794538524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 1008901982499110958) (lf 4228309023) (lf 4228309023)) (node (lf 15101321425) (lf 16846340214) (lf 15101321425) (lf 15101321425)) (node (lf 3408175) (lf 101166881374256) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 774706002561171486) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 8265096220299510841420) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845590604) (lf 8707601870102859120652) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 95668115988618) (lf 109962438402120) (lf 95668115988618) (lf 95668115988618)) (node (lf 64325255864341) (lf 900818892795478068) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 882790748645785614) (lf 6510223433) (lf 6510223433)) (node (lf 1103514964915290292) (lf 91268994875406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 516123) (lf 864785694911365164) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1130538758212337712) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 107762206408726) (lf 3514795) (lf 3514795))) (node (node (lf 10846928735012479320070) (lf 1134999475544096796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575609) (lf 8265096207105371308084) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 6124958618387998687240) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 130853695766576) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 711654507528044572) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 810734802801426462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 9298167937122211463254) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 9076590794773249785868) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023082331226120) (lf 878307491996762156) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9002857885867424645268) (lf 105564391194688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1130511268542185492) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 8560181040999756775438) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8117414155484147122316) (lf 954875276826345507) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 963864886713696300) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 13154607172) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 9002803831672416895012) (lf 3277079) (lf 3277079))) (node (node (lf 128104447402149) (lf 7896017197248293535772) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943860034904130) (lf 963870381587415094) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 6789194527430081380360) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 108864805060676) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 130855037943876) (lf 155653)) (node (lf 128105521160359) (lf 819740899323330588) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 9298167919530025418806) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 8560081958509419560968) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188989884648439812) (lf 810737553593761820) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 96218744414351) (lf 7379562407478526738462) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 96767426125872) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 8560117989505461846028) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 94563235029036) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 918844286421270600) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509764628) (lf 1130500273559961622) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974905) (lf 127552879132686) (lf 974905) (lf 974905))) (node (node (lf 10551960982613777399822) (lf 1135019269370642508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130534361507938372) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 108862657576996) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3391835) (lf 129757942218856) (lf 1335435)) (node (lf 8560118009301034123400) (lf 7896125283639350624284) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023060679) (lf 954868679756595264) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 129751499767816) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167751181) (lf 107212853723164) (lf 5167751181) (lf 5167751181)) (node (lf 1369129474381430828) (lf 8265096195010743402526) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323533) (lf 1130537656016338952) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469257216176) (lf 8560226075896518934540) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 117110136348821) (lf 900818892459933748) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 1135023665605214292) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 1130504672680280102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1139548161054703836) (lf 7305793440084505690132) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 1135030259721961539) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 900815591442022446) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 1130531063778312272) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 810740302507048990) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 8265060189303468556360) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 81373255860236) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080497671) (lf 1134993975838007326) (lf 2080497671) (lf 2080497671)) (node (lf 12148170899) (lf 819750800967778350) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 1130537656284774412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566517) (lf 6789077437138304417806) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782210711) (lf 918839882200670272) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 7527091331768779194412) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 891809493645049904) (lf 1007709) (lf 1007709)) (node (lf 794689) (lf 91269531746326) (lf 794689) (lf 794689))) (node (node (lf 99517145063557) (lf 9297870667660967264284) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 7527136372163099492404) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1130534364192292972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 107763951239216) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 6715398556030482104350) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 1008918475173527628) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 7674593209172499939340) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435940877) (lf 123156577935456) (lf 5435940877) (lf 5435940877)) (node (lf 101716973740197) (lf 1135006073419169844) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 10403037198) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523800631) (lf 96766553096206) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 105561572532288) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 900814491930394668) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 16845832248) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 127553416003606) (lf 3293449) (lf 3293449))) (node (node (lf 127005338443943) (lf 774704903049543708) (lf 127005338443943) (lf 127005338443943)) (node (lf 1597507) (lf 7379562420672666271798) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 78074452492296) (lf 7315726437) (lf 7315726437)) (node (lf 3473729) (lf 8560172056890246201400) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3539277) (lf 114362497499206) (lf 286739)) (node (lf 128104984289445) (lf 7527136358968959959068) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747289221) (lf 900825483825446976) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7674674271766769500168) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 878307490923020316) (lf 13490004101) (lf 13490004101)) (node (lf 131404458745999) (lf 7896071241543333707806) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 1130484879457419272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960233) (lf 7305793435686459179020) (lf 16040960233) (lf 16040960233))) (node (node (lf 10182836931262867980292) (lf 94568939765804) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 1135017068535447624) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 10403102742) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852597305) (lf 135249460641806) (lf 7852597305) (lf 7852597305))) (node (node (lf 8191210140077751713934) (lf 117658683621454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 819750794927980590) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1130517868967493702) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 130852890460196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3318163) (lf 130857722298476) (lf 1089541)) (node (lf 3020251147) (lf 963856087936253980) (lf 3020251147) (lf 3020251147)) (node (lf 1035945575462789314) (lf 105561572622400) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 8707908112678497615880) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 810737553727979550) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751783081) (lf 9298167906335885885470) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707854109071898132676) (lf 792710508485935116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395719213236274) (lf 127552744914956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10256632915856606773254) (lf 98966986276916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 123156577632352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 936839992360697894) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 108861583835156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 123158389571680) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 918829989951537198) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8523603999) (lf 1130538760359821392) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 129753513033766) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 92369580572702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 1135017065582280776) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 6789077436038792790028) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 95668787241006) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 95668786544686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 738675560569667598) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 82472901722126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237129) (lf 107215269249088) (lf 1237129) (lf 1237129)) (node (lf 12416622761) (lf 7379562415175108132908) (lf 12416622761) (lf 12416622761)) (node (lf 1007699) (lf 16845766704) (lf 1007699) (lf 1007699)) (node (lf 3260675) (lf 7305703369191469744150) (lf 3260675) (lf 3260675))) (node (node (lf 125905692565637) (lf 810740302372831260) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292319) (lf 864790092957876276) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1130538762775740532) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 108863462883376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 9297942726354516951070) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 1135030259721961550) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 6789194529629104635916) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288440841) (lf 11275624574) (lf 3288440841) (lf 3288440841)) (node (lf 134702859460757) (lf 100066833055798) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933395) (lf 1130533258372415502) (lf 5704933395) (lf 5704933395)) (node (lf 135805995245751) (lf 101164599672846) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164980977407000588) (lf 1135017068199903304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564851) (lf 9298077842039919706156) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1107986671322202139) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457297) (lf 135249997512726) (lf 3457297) (lf 3457297))) (node (node (lf 6715398561535624495238) (lf 774704906270769180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 7896071254737473241142) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 9002947957855609290808) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 130855172161606) (lf 1204357)) (node (lf 101716705222793) (lf 8265006121918684200988) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 9298059838636526469184) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 8707745983091911983112) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 918841536836894748) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 8265042151815214858270) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 1130511267736879112) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927409) (lf 8707745985290935238668) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295408787) (lf 864786796906020910) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 1008918477992099916) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 1130538756467507222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007731) (lf 6789194534027151147028) (lf 1007731) (lf 1007731))) (node (node (lf 1581215) (lf 8456355907) (lf 1581215) (lf 1581215)) (node (lf 8389107757) (lf 7379562416274619760686) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 1130533262130511942) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 7231916401692590342182) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 135256305746036) (lf 4630585349)) (node (lf 11745452171) (lf 9298113862040845713436) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 954868682575216704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 7305550241306580729868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 878307491057238046) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11879686313) (lf 810742502201393196) (lf 11879686313) (lf 11879686313)) (node (lf 8707854107422429315212) (lf 1130512367516958732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 135249326424076) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282224791) (lf 1008906383028650038) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 8264925065921484406828) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 1130534359494672422) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523849825) (lf 129752305074196) (lf 8523849825) (lf 8523849825))) (node (node (lf 1351717) (lf 756691609286066204) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 95665967972398) (lf 4362592287) (lf 4362592287)) (node (lf 123160269340830) (lf 16846258284) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457325) (lf 7231952435987167510576) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 6420241643651337650206) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 1008916276150272072) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 6493992581253686394892) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 105564391891008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 95668786937902) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223439) (lf 1130500273023090702) (lf 6510223439) (lf 6510223439)) (node (lf 1135041812513980628) (lf 7231871352502177021966) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12416360585) (lf 963875879145463872) (lf 12416360585) (lf 12416360585)) (node (lf 499763) (lf 7896071249239915102252) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1071953478740197424) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 9076590800270807924758) (lf 3416479) (lf 3416479))) (node (node (lf 8412526037914533249156) (lf 918826693429919772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356228145) (lf 954862082686828596) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 7674476113383164837896) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 9076734929752535203888) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 7822230222052832739358) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9298167936022699835476) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 8560081960708442816524) (lf 15906480301) (lf 15906480301))) (node (node (lf 1225005487863463944) (lf 810742501865848876) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9002857885867424759956) (lf 100066833449014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 1130538755930636302) (lf 16309215443) (lf 16309215443)) (node (lf 135805928128694) (lf 8707745986390446866446) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10537312397) (lf 109964250038344) (lf 10537312397) (lf 10537312397)) (node (lf 1466539) (lf 94566456344620) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 1130512371275055172) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 7305703376888051138596) (lf 3277077) (lf 3277077))) (node (node (lf 97318121824421) (lf 8264925057125391384604) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 900819989488533558) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 90169080578056) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 134152767569976) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 129756331606096) (lf 1204359)) (node (lf 6789194545579406164104) (lf 9298059818845317169180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 43435608825863) (lf 7896125303430559924288) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986798631) (lf 8707800026287440527368) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 1008913529384468508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 918821193858514974) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 16845438984) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906513073) (lf 8560181039900245147660) (lf 15906513073) (lf 15906513073))) (node (node (lf 14295474325) (lf 1008913530592428078) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 123156577386574) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 11007123492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 8707655917696434176020) (lf 2056427) (lf 2056427))) (node (node (lf 1843357) (lf 116556688949315) (lf 1843357) (lf 1843357)) (node (lf 12953559197) (lf 8265006131814288850990) (lf 12953559197) (lf 12953559197)) (node (lf 6510338127) (lf 1130538759688732742) (lf 6510338127) (lf 6510338127)) (node (lf 3260709) (lf 8707655927592038826022) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1008892086894460956) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 9298167925027583557696) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 8707502790911056789516) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828892453707908) (lf 954849988058832926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 94569274916908) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 16845471756) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 6493920524759159963662) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 900825489529700416) (lf 14429905047) (lf 14429905047)) (node (lf 1405158271937331252) (lf 7896017206044386557996) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1108007568553853078) (lf 828759096714264624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523620417) (lf 8707601875600417259542) (lf 8523620417) (lf 8523620417))) (node (node (lf 88255274414894044026257412) (lf 7526983236581629083676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 1135002772065714222) (lf 8523341879) (lf 8523341879)) (node (lf 15101305041) (lf 1130533264412213352) (lf 15101305041) (lf 15101305041)) (node (lf 3457327) (lf 8707691961886615994416) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3359091) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 7895981169550786134046) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 9298113888429124780108) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944845590572) (lf 9002749775282748817420) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95668115988614) (lf 109964250382408) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987297813) (lf 918833291304992820) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 1130511268139532302) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298262528114529304756) (lf 6789194530728616263694) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 1135012670153392192) (lf 237595) (lf 237595)) (node (lf 1007679) (lf 7527172396562072010796) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 1130511270958104632) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 108861718052886) (lf 3547567) (lf 3547567))) (node (node (lf 10847144907794593103878) (lf 92369446748188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575601) (lf 963869284760207412) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 6493893499862860808200) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 134152230699056) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 92369916755996) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510375) (lf 7527091324072197799966) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921925) (lf 1008923972731666518) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298226494919463764140) (lf 7231952416195958210572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1225023082331209736) (lf 900814488306286627) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1499191) (lf 954868685393788992) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 1130512368053829652) (lf 46734814781461) (lf 46734814781461)) (node (lf 974965) (lf 9076689875064563744782) (lf 974965) (lf 974965))) (node (node (lf 1302559) (lf 1008918477656555596) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 9298167914032467279916) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 13154345028) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 101166076067876) (lf 3293463) (lf 3293463))) (node (node (lf 101716705222823) (lf 8264952078723155656732) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681079912863791333380) (lf 100064014483510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 7231916385199915925512) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 114362363281476) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 134153572876356) (lf 155655)) (node (lf 128104447402121) (lf 7896026204447548293148) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713432342661) (lf 1008906380545622070) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 9002803816279254106120) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520455) (lf 819744752848519196) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971407) (lf 7527136360068471586846) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 698134917183275016) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 8707691942095406694412) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 109962437705800) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1130511268676403222) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986815033) (lf 129751902421006) (lf 7986815033) (lf 7986815033))) (node (node (lf 86441664369572064459407374) (lf 112161125810252) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 810743598894448686) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 114360215797796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3440987) (lf 130857453863016) (lf 1597579)) (node (lf 8560118009301034107016) (lf 8265060165114212745244) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118210990497927) (lf 963875879145553984) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 130851011411976) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 774708756708950046) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524526761) (lf 9298113863140357341214) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306960629957) (lf 1130538755527983112) (lf 130306960629957) (lf 130306960629957)) (node (lf 130857723101360) (lf 8707800028486463782924) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 7822230220957683957892) (lf 1008905283517022260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 116559507865684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 1130511269750145062) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1139548161054703804) (lf 7674728321559367811092) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 303139) (lf 1135030264486920288) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 918829986730311726) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1071971070926241872) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 108862791794726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 819747501761806366) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 918844283602698312) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 8707529812508821061644) (lf 1925227) (lf 1925227))) (node (node (lf 3154370575) (lf 89620801896478) (lf 3154370575) (lf 3154370575)) (node (lf 16308936883) (lf 864786797241565230) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 1130538755796418572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852433461) (lf 7231799294908138962958) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551422750854) (lf 918841539252813888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639145) (lf 7896026213243641315372) (lf 12416639145) (lf 12416639145)) (node (lf 778323) (lf 1130512369932877872) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 8707610882799672016918) (lf 3187075) (lf 3187075))) (node (node (lf 125905424130181) (lf 711654511487467548) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 7822284277342989189172) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130537662727225452) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 8560172052492199690288) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 7084333437505344225310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 1135019264740130892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639757) (lf 91268860657676) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288457225) (lf 123158389915744) (lf 3288457225) (lf 3288457225)) (node (lf 134702322573477) (lf 98967321821236) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 16845488142) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 9002803819577788989454) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 107215269642304) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 918828887218683948) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1130531062167699512) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 129752439291926) (lf 3326217) (lf 3326217))) (node (node (lf 100616656707719) (lf 7895981168451274506268) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 7527136373262611120182) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 8781289765007005958152) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 108863999754296) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 8707800060372300988486) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 864776895597117468) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 7822320312737077985344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 101164197019656) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490266249) (lf 900809546141335580) (lf 13490266249) (lf 13490266249)) (node (lf 7010555477762724118670) (lf 8265006123018195828766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 1130494775062216712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960209) (lf 7674728317161321299980) (lf 16040960209) (lf 16040960209))) (node (node (lf 10182981059645083369476) (lf 94566456254508) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 109962438099016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 16845553686) (lf 134705007206549) (lf 134705007206549)) (node (lf 860217) (lf 82473304375316) (lf 860217) (lf 860217))) (node (node (lf 1302685) (lf 123151745400899) (lf 1302685) (lf 1302685)) (node (lf 4094074909) (lf 7896026214343152943150) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 13288824902) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 134151425392676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3375457) (lf 134156257230956) (lf 872488965)) (node (lf 11745468587) (lf 1134992876326469660) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 7896161332227578953792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 6124958620587021942796) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 819744752982736926) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702697) (lf 1008893186406088734) (lf 11879702697) (lf 11879702697)) (node (lf 8117504253868195217548) (lf 1130500272888872972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 129751768203276) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238822162438) (lf 98964502765620) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 138549740421244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 11141341222) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800687) (lf 114359142055956) (lf 8523800687) (lf 8523800687))) (node (node (lf 1368227) (lf 138549404876924) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 963865983540903982) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 15570526312) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 130853024677926) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1008898686111711262) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 109959619133512) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 7674521151578461880332) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 107214062026798) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 954858789789138990) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 747682759824424974) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664461525) (lf 6493992582353198022670) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 954868685058244672) (lf 1515671) (lf 1515671)) (node (lf 12953526441) (lf 7527136367765052981292) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 1044931880975925296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3285391) (lf 7674638250666331865110) (lf 3285391) (lf 3285391))) (node (node (lf 6641602578041397330052) (lf 819747501627588636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 900818889976905780) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 5239505895649074839560) (lf 1876131) (lf 1876131)) (node (lf 3408183) (lf 8560181059691454447664) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 783713205037154334) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 123153758814286) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 7231916387398939181068) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435924489) (lf 13087604862) (lf 5435924489) (lf 5435924489)) (node (lf 134702322458773) (lf 963870387090407478) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 1071941932995690510) (lf 14430150867) (lf 14430150867)) (node (lf 135805189939383) (lf 7305793436785970806798) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606868) (lf 1135017070347386952) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 918828890439909420) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1107986671658254392) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 91270471270436) (lf 3490065) (lf 3490065))) (node (node (lf 8486285992611741450374) (lf 6715398554930970476572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 6124994647185017716744) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 127555697705016) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 134153707094086) (lf 1335429)) (node (lf 128105521225897) (lf 9298023790048298139676) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172895966150788) (lf 900825487046672448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 7674737322161552801800) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 85767142006812) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 900806795349000222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 8781532961585907662860) (lf 16040730801) (lf 16040730801))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 1135019267558703180) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 792723704772952100) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007723) (lf 7305703368091958116372) (lf 1007723) (lf 1007723))) (node (node (lf 1843359) (lf 1008922877850550356) (lf 1843359) (lf 1843359)) (node (lf 8389107741) (lf 7527136368864564609070) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 1071965573368102982) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 7305703377987562766374) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 954848891365916700) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 8265105220901695832128) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7674485122781442850828) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 918823944785068062) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460909) (lf 864785697729937452) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 936833944040112140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 8781695091172493295628) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429708439) (lf 1008913531129298998) (lf 14429708439) (lf 14429708439)) (node (lf 3825655861) (lf 783720901618548780) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 1130537658029604902) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523849793) (lf 130851816718356) (lf 8523849793) (lf 8523849793))) (node (node (lf 10773348927599370608674) (lf 6346391615862070296604) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523358271) (lf 8265096203806836424750) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 16846274670) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 7305739412282139934768) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 7084324430306089467934) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 1135017065716875336) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 6789140486433576091660) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86871016292486) (lf 105564391104576) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638464533) (lf 819754099502661684) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 828747553117241358) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513980596) (lf 7305658328797149446158) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1515657) (lf 1008911880586788928) (lf 1515657) (lf 1515657)) (node (lf 1007677) (lf 8265006130714777223212) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 1130534360165761072) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 7305739397988488773654) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 92369446354972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 1008905279020580916) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 76974940848136) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 127555160834096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 138551552344099) (lf 11208351879) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 8264952079822667284510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772246155) (lf 1008922873220038740) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 8707655913298387664908) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080049508360) (lf 819749701120606252) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9002839869819446395028) (lf 900825489865244736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 7674737325460087685134) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12684861581) (lf 112155421147203) (lf 12684861581) (lf 12684861581)) (node (lf 1466523) (lf 7896161321232462676012) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 936856485035114564) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 96768029491236) (lf 3162391) (lf 3162391))) (node (node (lf 101716168335525) (lf 783712105525526556) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 918834384776822838) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 7305658325498614562824) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 135252279214136) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 130855843250256) (lf 1335431)) (node (lf 8560118009301034123428) (lf 900805695837372444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217785703672605851654) (lf 8265060184905422045248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 9002947931467330224136) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 1134992876326379548) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 1008893184392675358) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 1130531058946473992) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638077617) (lf 8707754992490189996044) (lf 15638077617) (lf 15638077617))) (node (node (lf 12147925125) (lf 95668451393582) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 138549740404814) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 16845668388) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 9002803822876323872788) (lf 2072701) (lf 2072701))) (node (node (lf 15101075613) (lf 116561319805012) (lf 15101075613) (lf 15101075613)) (node (lf 16980123837) (lf 9298023799943902789678) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 13959913552) (lf 8523620447) (lf 8523620447)) (node (lf 3309861) (lf 9076590809066900946982) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 1134992876461064220) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 1008911878103760960) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 9002650696090946486284) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 1008900885806055468) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556295) (lf 1130531059214909452) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566579) (lf 81373390077966) (lf 8389566579) (lf 8389566579))) (node (node (lf 118208171532435) (lf 900825483422752832) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 8264952087519248678956) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798001593970114710) (lf 1130504673351368752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024097) (lf 6494001593950499291158) (lf 1024097) (lf 1024097))) (node (node (lf 99517413531813) (lf 711654508266242076) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 7527091336166825705524) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 1130534363923857512) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506479) (lf 9076626843361478115376) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 6936768500368374268044) (lf 8264916051025648255006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 954875279644983372) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 6494001588452941152268) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 112161461657676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 98967321428020) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432137) (lf 891797947900542990) (lf 14027432137) (lf 14027432137)) (node (lf 1135041811574325428) (lf 7231916388498450808846) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 1135012667535679552) (lf 253979) (lf 253979)) (node (lf 417835) (lf 900814488709169196) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130512370469748792) (lf 2056415) (lf 2056415)) (node (lf 3383707) (lf 8560181045397803286550) (lf 3383707) (lf 3383707))) (node (node (lf 10847144912192639614982) (lf 6715389547731715719196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559225) (lf 9298167918430513791028) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 6789041405042750504968) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 135251742343216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 774708756574732316) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 819741998834958366) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 1135024762298269782) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7305739392490930634764) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 918828892922937388) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1008911880922333248) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 16845537300) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 114358739402766) (lf 7986913385) (lf 7986913385))) (node (node (lf 10551816850382935736334) (lf 1008918473160097859) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 1008900882987483180) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 16845930564) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 8707691955289546227748) (lf 3375389) (lf 3375389))) (node (node (lf 97318121824393) (lf 9297969746852769595420) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 7305703361494888349704) (lf 16443613413) (lf 16443613413)) (node (lf 3260743) (lf 8707800059272789360708) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286727) (lf 3457357) (lf 135253084520516) (lf 286727)) (node (lf 101716705222821) (lf 819740902544556060) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111478853765) (lf 1135007170112225334) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 7231952413996934955016) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 864780749122306076) (lf 13490004103) (lf 13490004103)) (node (lf 105015105872015) (lf 864777995108745246) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 1130480481410842632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 8781478918390379118604) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 954873083440300104) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1130512368188047382) (lf 117112149942421) (lf 117112149942421)) (node (lf 958569) (lf 130851414065166) (lf 958569) (lf 958569))) (node (node (lf 10671546511) (lf 112158642372675) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 7084369475098456277038) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 1130538759554515012) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 127554355527716) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3473755) (lf 134155988795496) (lf 1335443)) (node (lf 1400875) (lf 9298077833243826683932) (lf 1400875) (lf 1400875)) (node (lf 127007083520135) (lf 1008911876090347584) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577847527) (lf 134149546344456) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 774706001822973982) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783085) (lf 954849990877544478) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 698136016963354636) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857454665904) (lf 9002947933666353479692) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 117659019493462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 891803996086911014) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054572732) (lf 107762072190996) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 319523) (lf 123156242088032) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 7822338317239982850094) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 1130534362313244752) (lf 8523604047) (lf 8523604047)) (node (lf 3260711) (lf 114360350015526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 864783498035593246) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 963880277192065096) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 9002677717688710758412) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301854223) (lf 86869874860062) (lf 5301854223) (lf 5301854223)) (node (lf 12282388627) (lf 900815594260594734) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 698139315632504846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329169461) (lf 7305586271203111387150) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237141) (lf 105564055650368) (lf 1237141) (lf 1237141)) (node (lf 106115288703145) (lf 8264961094718503436332) (lf 106115288703145) (lf 106115288703145)) (node (lf 778315) (lf 936845489918836784) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 6789194535126662774806) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 774711505353801756) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1130537662861443182) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 9076680886557006659632) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 783713201815928862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747592) (lf 116556688949326) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 8560036924712169029644) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435940873) (lf 138549740724348) (lf 5435940873) (lf 5435940873)) (node (lf 101716973625493) (lf 864791195288076342) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1044920335231418382) (lf 5839167571) (lf 5839167571)) (node (lf 65428660084791) (lf 7305739393590442262542) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 918844286085726280) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130533261190987832) (lf 2056395) (lf 2056395)) (node (lf 3375377) (lf 130851950936086) (lf 3375377) (lf 3375377))) (node (node (lf 100617059360903) (lf 8264916049926136627228) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 864791189248278582) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 7231790284410349322248) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 8560181064089500958776) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 127556637229126) (lf 1106053)) (node (lf 128105521160357) (lf 7822284264148849655836) (lf 128105521160357) (lf 128105521160357)) (node (lf 7822338331541218279556) (lf 7896107289032050409536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 8560117987306438590472) (lf 7047274567) (lf 7047274567))) (node (node (lf 900812293645844612) (lf 918823944650850332) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959783715651750) (lf 9298023791147809767454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 1130500272620437512) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960177) (lf 107761535320076) (lf 16040960177) (lf 16040960177))) (node (node (lf 10537312403) (lf 107213927465004) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 112161460961356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1130531059885998102) (lf 134704470204565) (lf 134704470204565)) (node (lf 1024123) (lf 90169885884436) (lf 1024123) (lf 1024123))) (node (node (lf 12953313437) (lf 123158389325902) (lf 12953313437) (lf 12953313437)) (node (lf 8389107765) (lf 8264961095818015064110) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 16845946950) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 135250937036836) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 135255768875116) (lf 1409359877)) (node (lf 11611234443) (lf 85770363322396) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 8265096213702441074752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 6493893502061884063756) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 864780749256523806) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 1134993975972691998) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 1130504670935449612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 130851279847436) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 783720898397323308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 16845684774) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457101795695841518534718) (lf 9002947938064399990804) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1400995) (lf 138546921832515) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 1008901980485697582) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 16846225512) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 134151559610406) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 1134999475678314526) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 963880279876485192) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 82472767504396) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 98967322124340) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579237) (lf 1008901985317683246) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465229) (lf 1130494775464869902) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461493) (lf 90169483231246) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220745) (lf 954868679756505152) (lf 1220745) (lf 1220745)) (node (lf 864792845495992488) (lf 864785691690139692) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827037) (lf 1130531061630828592) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 96767089967126) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855906) (lf 864783497901375516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 864796144030826654) (lf 8265060178308352278580) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925351) (lf 6493884492663606050824) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 114361021104176) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 7084360459103108497438) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181295691) (lf 138546921832526) (lf 7181295691) (lf 7181295691)) (node (lf 16980484301) (lf 7674638245168773726220) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219405) (lf 783720904101576748) (lf 5436219405) (lf 5436219405)) (node (lf 6936804533563976614036) (lf 1008906383364194358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 1130534357884059662) (lf 16309199059) (lf 16309199059)) (node (lf 135805928259798) (lf 7674728318260832927758) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478164998020038606860) (lf 109962102554696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 963864884029276204) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1130538758749208632) (lf 6510321749) (lf 6510321749)) (node (lf 3522833) (lf 8707610890496253411364) (lf 3522833) (lf 3522833))) (node (node (lf 8486322021408760414342) (lf 783712102304301084) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 864791192469504054) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 7305586267904576503816) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 129754720993336) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 135253218738246) (lf 1597573)) (node (lf 128104984289417) (lf 864776898818342940) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 918839882334961728) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 1008895937198424092) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 918821190637289502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 936833943771676680) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906709713) (lf 7674737324360576057356) (lf 15906709713) (lf 15906709713))) (node (node (lf 10537312389) (lf 107214061289518) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 112161461354572) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098995421161226388) (lf 882795697320525860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072827) (lf 7674638249566820237332) (lf 2072827) (lf 2072827))) (node (node (lf 15101075615) (lf 1135023662652096579) (lf 15101075615) (lf 15101075615)) (node (lf 12953559221) (lf 864786791201767470) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1130534361642156102) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7674638259462424887334) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 963856090620674076) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453701) (lf 9298122889031309770816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 78074720927756) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918828892453707914) (lf 918821190502998046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953460905) (lf 900814494748966956) (lf 12953460905) (lf 12953460905)) (node (lf 61028331806791) (lf 1130517865075179532) (lf 61028331806791) (lf 61028331806791)) (node (lf 16309182643) (lf 9076842996352382992396) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 100066497904694) (lf 12282159239) (lf 12282159239)) (node (lf 4362543159) (lf 7084360466799689891884) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553951382) (lf 1130538757541249062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040481) (lf 134150351650836) (lf 1040481) (lf 1040481))) (node (node (lf 10773348923200854310916) (lf 6420178592157042720796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 9298167915131978907694) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 16846323828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359023) (lf 7674674293757002055728) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 7527046288075924013086) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 112158642389068) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 90169349013516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 107215269986368) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 864790095776448564) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 1130504671069667342) (lf 6510223437) (lf 6510223437)) (node (lf 1135041812513849524) (lf 7674593210272011567118) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101165137297544) (lf 1008911876090257472) (lf 101165137297544) (lf 101165137297544)) (node (lf 516147) (lf 9298023798844391161900) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1130537658700693552) (lf 1810587) (lf 1810587)) (node (lf 3482023) (lf 101165136543766) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 1008898685977493532) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 98964502855732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 9002641686692668473352) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 129754184122416) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 734173611149213724) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 9297969747952281223198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 1135023662786642004) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 9002803818478277361676) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023082331226124) (lf 864785697394393132) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9002857884217955877012) (lf 918839888374759488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 792718756500865044) (lf 16309182611) (lf 16309182611)) (node (lf 135805122822326) (lf 108861181181966) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14832345229) (lf 112163272900684) (lf 14832345229) (lf 14832345229)) (node (lf 2056371) (lf 8265096202707324796972) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1130517868833275972) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 8707655926492527198244) (lf 3211543) (lf 3211543))) (node (node (lf 92919941079177) (lf 7527082315773431414812) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412161093) (lf 918834387998048310) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 134154378182736) (lf 1597575)) (node (lf 8560081976655523119240) (lf 918820091125661724) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 98531217821732469624815622) (lf 9298077853035035983936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 9076734907762302648328) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020136461) (lf 89620667678748) (lf 3020136461) (lf 3020136461)) (node (lf 4362477615) (lf 1134993975838097438) (lf 4362477615) (lf 4362477615)) (node (lf 130306960662733) (lf 1130533257969762312) (lf 130306960662733) (lf 130306960662733)) (node (lf 130857723298000) (lf 9076689873965052117004) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14295408773) (lf 819754099167117364) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 11275321422) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 1071946881670430756) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566573) (lf 7674674278363839266836) (lf 8389566573) (lf 8389566573))) (node (node (lf 1843393) (lf 1008923977362178134) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 864786794422992942) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 16846028880) (lf 6510338079) (lf 6510338079)) (node (lf 3326245) (lf 101166210285606) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 774711505488019486) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 1135012667670364224) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241449) (lf 9076437672385918910476) (lf 15638241449) (lf 15638241449))) (node (node (lf 2080497675) (lf 1008893184392585246) (lf 2080497675) (lf 2080497675)) (node (lf 92487031301390908245950482) (lf 1135001675372658732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61029271330887) (lf 1130533258238197772) (lf 61029271330887) (lf 61029271330887)) (node (lf 7852679253) (lf 6051207674188580175886) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782145171) (lf 900827140743299136) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 882802294390292528) (lf 778333) (lf 778333)) (node (lf 1024065) (lf 7305658333195195957270) (lf 1024065) (lf 1024065))) (node (node (lf 95119098552453) (lf 7895918118056491204636) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 8264961099116549947444) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 1130537662458789992) (lf 843811) (lf 843811)) (node (lf 3522863) (lf 7305793455477668479024) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486564) (lf 9297933719155262193694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747652) (lf 963882478899740748) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484331) (lf 7231871351402665394188) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739465) (lf 112163273637964) (lf 1006739465) (lf 1006739465)) (node (lf 93091568025198314593337380) (lf 954862088324022324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 1130512367651176462) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 7305703364793423233038) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 1135014321366990912) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 8265042159511796252716) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 1130517868027969592) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 9076689879462610255894) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952352403462) (lf 7084324429206577840156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 1008905281033994292) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 7231763262812585050120) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 7305793459875714990136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 878296495806578716) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 8264961087021922041886) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 1135030259856408672) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 7674674273965792755724) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3422740499) (lf 918841537910636588) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796951) (lf 1135012670488936512) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262509879364) (lf 1130538756333289492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913337) (lf 9002947934765865107470) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551960965571011592206) (lf 1008918479804039244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 1135001672554086444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1130531062973005892) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 9076626836764408348708) (lf 3391773) (lf 3391773))) (node (node (lf 128104984289447) (lf 810733703289798684) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 8265105215404137693238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 7674638242969750470664) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 127556503011396) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p29822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3439983e1073a286a2a3c057055e3b8c02a805b055e03540118f9900aa017417d83f5055e01fc2a38fc90c6242440f745478332067c26e873714490d660cc89db055e0d340cc819f078a0d62004c0091f2d0d6651d83e1073a0c0639e8a3c8013088c2288f94800303ac076808100b2016c02e805700fe0154000835907720edc1d783bb013a0c0454188b3148e29942a38a55045a0a9482f80090ea629bc0a3880d137206840508a8509b6100478b8109151120360af83a504ba05e40e080510b26163c20a4547876e0ee41d78a65115e2a0c04e8239013e028c4dc8a8502be164c2a38403080a0ab43a98147029a05e41d081d5044a115c2268fc88a8f0ee41d783b714ca0ab400444c984fa3b12180c4c9173e270c2a3830107da2034432cf4b1e7a213e318842e901b061c09a842d1dbd1f2e31781ee8ebb06b40f8435986b20ee41db83ad03261d745298a410ee70e64158877e8ebb0d640c983b907760eb44d940099f7e3d241f7814d00110c062a38753030e0c023a9cf4d08963d2a2a3cedd030e3d221acc09f07720eec42743019dc2112c76f40099f7e3e4c7a48fb30c620c0421985311f8d00061dc83b7075e03ac076808100ae01541fa800900021d4c04e8359014206545418a4714ca295454284db054a151c770847301a91d4e04f8359832a066c4dc4001800200241dc83af150e0ebc1db800900022e5c1d783b9001200041ac80eb075e2be45a782a50e8b016402b877286b3027c3e54001801200041dc83af077603b402e805710ca02841fa835b06b20d448538c210b361d142ba84c518662034407858b0eba1d4c3be882302da153408384e50a252966436882c93872d641528b0090cb00241dc83af077641f2264c09f20f9047e089811f005100260cf800900ae0174076800109920ee41db819314ce0ee44e183ad14b221945255079845a0a4a004c05700ba03b400080088e8b166c2b7907880131324004819307720edc1d6907b149a0d343a2507b8b3615d483cc4c513ab20343ae882d0b6d26f62c585129367270c530886514a11dfe1a683e080130ee41db83ad032600244e18199136621944da44c98772027c2648193033226f23a6c3ef086513261dc83b70992064c004859b098a20343ae882d07720eb43a6475b81aa3b8a3a6c19913660aac1a6875b0ae616da264c19903262702000c08108fa00041dc83b7075e02743bf84c908d60fd460b8c0b0e9a2d3a4e1c2a7055628fa4dbc3ef0c6210ca264c4c90326299a264c3ad0326292c2648a5890cb0d34237484f832642323bfc09f00020ee41d7877f0f972a1c0c68a0c8eff027c00083b9076e0eb43e5834d0efd1f2e525818f13a91dfe00482ab07c20e6c0c989bc8eb70f841cd839d0326270a2a0c1ad0c6207c2004c199032626da000c47d08d60fd41dc83b7075e0eec1d6835101d603b4040809d00ba015c00080090eb615023b9cf4f030e3b8a3a6c67321251d163a2839907c20a9c1588ace8e8b064c52e4541a14e150484f85478b0a136c2564541961a30545d18b6309930d34155846f87320f82188c335000d0026000847d07720eec842800108d60fd41dc83af0776020404e90a8800311bc23e85470a820edc1dd835b06b20d5c1a880eb01da020402c805b00ba015c0048005000216dc416882f0eba1d4c3e5880d0efe2194264907920f61d6c0b690950e4217bc27e83fb0fd61fc43a2874d109e1dcc340810d0c260b64188507b88fa11ac04e83f507720ebc1dd808100fe423a83cc0ed08fa03ac04e835100ba015c83f875b08d60ee41d783bb210e0fd41db83af0776420c1dc83af077641ec83c507f87720ebc1dd907ea0fb41f454850a9a14e161425684db182a28740c78a94a14f2ab40c98c3ca14b21b440650a390aa1dca424c85d1091428635686d2a13f067c610509d8b0a12b2842cc63153606445145083a10a420a84dc5870746426638b87288fdb218c3f650978c6207ba84ac009000217ac32e83fb109221743f7509389ba12ba408c76d105d1d5e3ab88108f5f219c3d7508fa11e064c54a8a9b14a21374848c64108d1423e60a8a171842164c26e84ac8eab1d5440f507b832641ea83fd07f152242360cc89c4a1170aac1f040078012001c00085f307f606e4844c7f310561e72843cc2103262a6a842c5910965420e61f8bbb165a2dfc1559081873241b283fc19320f91f263e4885f0f0141f60c68a16a0f730fc33c8b58a0f32abc33c8a60a0ef1fb4431883c8edf05840b280d48eb7027c81d80f70a7e15043b7875b098940f62e1903d108941d6116828ea0e7171437850718c4e1bc2837c1af03620dfa3adc75b102541b61168262a0d711cc2b5506986ca0a3a833c717074e19e4395506580d6023c00880d4a0c71d5c3b580f6a0c31f843b6c8670efd1d663ac876ca0bf06f41cf825c8f8f219c3e3505d87e20fcc2b5505b89ce140282cc3930b0240ea82bc2c120ab08b41cf837ea0a7056c2c0816ca0a30d2c36a504f8c06104a826c795209721843d040d981b2006406d47e78eb61f9a3dfc75b0f7d20de3a288370b851eee42c87ba8f6f21b43db504989da1452823c86710c9411603580d4a0871f7c820c86d0f111e464198790a07f0e7c12f503d90c220da81dc15b013e05bc81cc0f7206f1dfc4338768a06b05742cf83b30301) (ReplayFast.packedGroup 6 0x1e261ac87d083d71e240f580ed00ae01542a0827d1df91e7e1d183a703a91e260f580eb01da3f3a3a2c3ef00aa04ec21941eb8c620fbc02a81eb086510b63a28f0a83d707ac3188055085a04ec2a047459e061c14775442d827606b402a82ad03dd0c4642a87d283d7015431883ef086614c402a808101d60c42000c2fb01d603b402c805b00ba015c02a800103d610b47638f4b1e7e09f43a2442d85f6016402d805700aa10b47a68f4114921502216c2fb085a016c264c0591e8510b602c805700aa18c42a0878909923d220f5c42d03d61e7a406c3ed03560144014479f80b601747d2454789da15aa0f5c42d05f603ac02e805700aa06b42a381f103d618bc312809b1dbe3bec77c81fb0e0a3b9a2a3c42d04f609f4216849981d62032216c00105f603b402d805700aa151c2a0842d01363b5a216c2fb0a82026c7698ccf199a112c1f7875b085a17142e7852f0a5212642b5848f08ee004420844998b76126427145478a8e0004076805b0f3e3e9a427c5ff094a10523cfc05b00ae3b641f782fb00aa061c06a8b610ede004401081450a5e14a47d0844b0eb6171420884991d7d151e07580ed00ae151c77e827d1f9d1dc643187708a8f18c407580010a8e09f402b879e8fe733bc676856a8f3f01543ad844b1de11e5e1ac883c8f13112c3ad47518c0e0144208454780aa18c43ad844b1f85040e41587f28003000417d80eb00b2016c02e80550206151c7a58f3f0e8b06b40f881eb0c5e18940fd8f5f1eba1c147aa454785f60004081805900b601542a08f428207040c04d827a86b3218c3cb427b80ba015c77b410380aa150402d80571db2026e0c380d881031144029c6230eb500263a8879e800f059404d400185f600240038001032a1d14271400781d603b402d805d00ae3f3c00380531dea09f47d1405380aa1d6c3188fa6800f0fd4076805b00fe0154234884f1f4d000600482fb0102016402d805d00ae01543c4800100a6001c3ad869b055a18c47a284851605001e156800680a73b1c13e8f3e800f0fd402c805b00fe01542a38f4280031e2400483590102051c0a68b05033616ec2dc89d107ea0bec02d805d00ae01fc02a800108ca001c4278ed4800f016c02e827d1f4900061fa82fb00b6015c03f805507de3b14000814510ca10cc01081630206333c2e784770ad5000602a805b05f63b141f7805702623b641fa800105f603b4040809d00b2017402b807f00aa06b413d8547054a07cc029802902ca026c23580070142028c4e189ea800f07cc7758ebd000e3b3a762c76f04fa03545b08021028a3b0e2948ebf9a5e15aa582c3f505f6016c03f805509c61a6c1568547160a12147d54b0595ee2c4c39d8b168f130024075805900b6017402b8055160a138c3c485bb0b723f2c02a83ef1d7e10b2582c0eb00b22c147a74ebf8a52015476e8d4b0ad63b8c5b0c09901a92c16075805b1f320bec07583f500fe01542a3864108ca078c1f784330a620c460a68fd51f721c147ee400985f60c440044a5987de10b2524cec904fa3d02188c18d01d6020402c805b00ba015c02a87450622274615682a9156e027c4e8431186221e223a2c3f500b2016c03f80550e8a29247a183cd02c209f40c585b110c929261fa805b00ae01fc02a8187026a3b64432c54703c607fc3a684648e8b03ac3a24311830e04d476f89b71da100261ac83f501d603b404e805700aa00242c284df095a11cc06a8efc80130fd417d808100b6017402b80550342164c0048865095a11cc06a8ef51dae18c40d681ef06221d6a432c1a10b260fd4040805900ba015c26e869b055a12cc5848af5160a292423590350b3626ca188c47907ea020402c805700fe01540d6827d03f607fc0f981e310ca3afc1888ec290cb164c0af814702f2014c232836907de10cc098852f0a5241ac01440098342164c0af805900b6017402a80090f12051c0bc836106ca3f2c3a9c7530eb70fbc2174009834201647a7859302be0fd402d805d00ae01fc02a8147029a05e41b0836506d200242a38f95051e18a43ad400988f20fd402d805d00ae01fc00481e31e2a1d6e2c9815f00aa0fbc219852f0a5215ac239875a909f07fc2a347899e960fbc43247538c5218c41474547835a2962237c3ef109d0d661ac809d010203b407587530142151c02e8059055e0f1417d805b00aa2d84237819f0f122da439983e1073a2daa5b0c05d00b20abc2a38f7300aa0f1417d805b1d8a2d827b9c05900b6017402a8fc91e9a3e5c1f78631086614c43718fd296c3015402e805b00b20bec0cf82af0f123c5c1ce84dd16be1ccc5b04f17855e22ca78acfb508ca3c540fc8f73000f0b540034edd8ede334250dc1bf0051151e02e8059055e0bec02d805514362db4237c399045a09740d5854708dd286e02e8059055e0f1417d805b00aa286c762c399045a09740d5854707c129660f786250c6211922a3c34d029a151a50dc2af1f9e13745b149e38e7a2dfa459c3c507c11e261a6814d1192151e7a590971e7911f652c878886b31d4c0c9800101d603b404083590a8e11f40cc805900ba015c4e1819911660164237814d1e9d270e4da89e302ba16ac0be89b3898a1d5c3c7446f878a11ba459c2a70556271a406c05d1f951d4e0c980eb01da020404f80a306b2151e15783c5033e06642a389d11432)) (q (ReplayFast.packedGroup 6 0x213e1f6884e83f70fb40fd428380ea0a0a082c16302091ae638c86b883db06b40f6447787e211da0bcc15f02f107560d581d483a706ac0e941cf8356073a0e8c1ab03a1103e1f6840e882b0fb420a46518e361942393c7170e4d1c9638b87248e471c5c391443187de10c2165c1b1059507360d581cc831705840c5472b8e2e1caa208c3ed082110361f6840c864701e4191454180fa15023a8c3ed0ea1419e2c89066a2471274208512186e60db4193511f89da14ca88ec1fd011d099e03781ad03fa09f40f6426184c20d94133511b889e1d6a065c0cb02554466038875aa22f01c488ac6290eb543862ff90e0a0af0f2482b47858f0a0d7c41987da9dab061c06947ab8fba1eaa769c1a704da3b523e5ced30c6d0c8e0d683230f9542f685e8636a22711a43ad5111905e205e4338816a21f00cc04150f182f6068283fd06107ad0406080856a8a17142c83f43fd87ca0ff20eec1a703b942ee0d3861121e142561d1837e83e301e40d6832303e1217e0d69094904b069c85d481f8a46153440f885f1049425618c9094a21b1844864510b80ee1d32884c5e70c1a18da883c07d136d3e8e7d18764a1bf178c31b452d8a5a437a84bc065212d44162c5851490c742440d0485d8a16055a423c863108d214e42e8852a20709142f584850cb9215602e80fd0616148442a90ca90af1a0c3d587dd10ad1f5643687d506bd43260d390c8a2031ab4377410d85b213f408650ff8c2a130420e50fd87460bba87dc71f161543e618190ca8c37019430d9096885f0fbc3118455085d146e0d690948a2f145c2a8851a88270fb420950f78ac2156c29947c1807e023a3d0c7c10f4143d6312820521e7116c86a477590c21dd2878c30303b943861f6804b21c143be26086829e8b069c7a250ed8e5a09b4569465d8c8e1972875c6b506fd43a607e812ca1cf061c06a50c7a18e1ffa872c1871e95438e02d80828ec31d8404150e189521042253c4a7092a15aa86fc5270ad5437613480d6a1b705cc02380b2a1b3062406a48398d620dfa2e1c8631072170a0f7c1ad03dd435e311844d21ab17e432150d38126035a868c1a700b63d1630d8f44a19f1db43c550cd834e186c18581dca197069c30e81dca19309ac0ed4843809e055a12ac0830eca1f744218636849b0954126837ea18f20ac3d450c58ab612aa861c4a90169430631386f9217f175c34450bd8fee20ea85dc26d03b542e62eb86d28a77190423345398a72156429d446f80fa11ba85bc4ed0a6d42d635686030bc142b6856812ca09f0fb482750b380b204b40018082a163011c0b98f54a15f0c2c84f50ad8ef21ff23b1c083065b20ac3b1432b86560dac19650ab807e1bda854c5f70c8533be0d28ceea14f1b4c16286d6a13f069c308806503b910ae1f7842aa12f069c07e830303ba215609687a70ef321543bc42f980ee10ba17ac2f906c60bd284ac07d212d424e09a85b10a6d424608d858f0a29423e84787410e762cb2847cb290e6a2caa846c1ab0092073236ec0c70192290236bc6dd0b921b5a843c4db0b0a12d2434c8690f6721643d950858d861b1461850838c0e075283fc5070ad541f604980b0a0f71ab436a43178d5a180c36a4315862e0c541bf411587da181c0ea8115024600a40548414a06b0f241924fd38bbe00a27cbcf9720313f1e3868f029f471f7442141b7834a00d412381b69f2f407c3858fe89f2b024c06946f7812602d2379c6f30ba21bda7c9c1ad03e318bc0f847d1878a1f427b9c3ed0b06161420a47cf90be1f3a7afc25f04ce08bc0594f5d8de21bbc19185349eab024c0594f4d82ca057c0594f4b812603527a4c1af045e00a27a2c30503b93d0600e85e09e2b187420ec3e708393bee819870b1fe93be61f38069083d3bd6160837e9dcf1bfc7f64edf835a18ac2f04ed786ce15aa3e1c85d0f853b5631b81db1da7412c41d47c190c21f020f5c01b03d53b26116828c9033217c40c4ec78bc21c64359856a9d8b069484481ba87f70f941fd47f790c21fda761c1a5036d3afe1f285e708860fea677c2d50bd200e40dc4b05845a025c0694a498da21c9a4e8c46d0ae2122205dc1350b62062a05bc0b7002202ea4e1c4d701ed21962c58401095903360ae83bd019a060a3e9c6cd0d9217823e8c22d054e0a4a292c5250eaa1e32394c5910e511d2638b87270e521ab42fe85e08e8f06ac021860505d208340e94745809e103a327c021003616c406a44c9801a1d243a344998c9e11da0ffc177094202ea0fdc5f9081901562f481b68003000402c849900ba015402d8f3f01d63d2c02b8ec704fa07fc7ae84c903f61c347aa44c983fe3d740d681ed0c5e1c047af449980b6126400084c88a131cb434044998c6206b4000805900aa126428481ff03da07ec7b1870d1ead142624c800100b2015c13e8eca8933000407580591e9d09ee1d481a081b71414284856a8003000402d805d1f4a000406d827a83ff06b431281ff03d9036e02a818701b6000424c40db84fa036a141c0970506034a0f5c02101a900060f580ed00b600047d3443385920dfa04dc58b096100060f5805b00ae3b643a2814d03d60fbc000805b00aa061c04d8b6101021dbc15687d1086618b47cf8fa90e0a3ec23e8c13b0fa22bcc2dd873715dd1f462978ec28e8b07ac075805b1f3107ae0f586310e89) (ReplayFast.packedGroup 6 0x15aa8e0c5150a22013c81d41cd809a07328dfc1e105193cfe3ab84c49beb01ec52c49c38146031414e8183138637be3b5878e9bdb3cfc6f7806900ce37b26f7cf3f1bea01946f74f3f80b2016c02e8f3e806b17cc01a51bd8bf646ee02181d0a37318740ed50958db21b4c16090948003000404147c584ee1eec3e251b780ee44522f7c4fd0bdd43be28e82fb21dd46d686381dc8b6701d42d951b3809207428d8c4490c6d467e303919ea31f01348c751af86fe1ac416551ad8c0e0144896431983da415c0f7407980f20c640f751ab809a181417681d2a353012c20751a78a5e1d328d2c60700a210528d1c5d70b8e1b6242fc1f510bd468610382e903a5467e0288412a33b09cc891519b84a21a8a8ccc44b105109562f38254a32f179c8cb50bd8c1a12dc85e50e780e6439a22bc5f908ae20a289bc04f226d20a60258828a32f0ff41fd857709ce46562459193900e1f6a8aec1f922b945ee2fc917a904b185c412519182e641f28c7c20f0bf6463617381d2a30f0b5c8c3518b80f6014a8c4c5f307f545f6311917ca30f17c40dc518582420bca8c1c4710ca1460603987fa9dab01cc76a517f830e01cc7a5517d88a20be28bdc44d082145e631881eca2ef10f431b50bda17a10728bac3fb20ee18da01ac03504823b0a8b9c03b05aa06e28b8c065060607728b7c60503a545b62a78536a2d717143ad5169873e41b28b3c13102094596108804300de45728b1c5fb03a145861ac915f907a18da8aec6250bf644b60f781ed03a6415c0e850dd8c0e074a7c7c36d04c53b4e0228459011d2bb630381d0949309440e8442f80e210ba4e8c07108aa023a4dbc04508b6023a415c33106560c0c57644b58f2a06e2257c4af0aa612d2400c61d00d209b425b8ed28ff71874034904b21ba076a2e0c6730d4516ce14489d08a0b44b485a41df8c1e20f441d87ed0fee3afc267841c825703f409540cb9d9e032c2d9820500de18940f782fb03da09a4282845b1f0a053c0a580e91002077c33e8a4883bf10d40318f8107ce3e2c7878f3921fe00ec07e87f90ff61ff44298779105604ac2e081de900318d440045b382aa16ca322c7b30f8916ce32285b31f091916065806f03fa26dc20b82991f0a12e40d68505086a117c7c38f7b1492183c87f87fb10a61c143858f8f1f1a18bc0f6882704d21914341515b8c5e07b28acc2350bc126de065806f136e3e0a8abc105005129267ba8a491f15449e287841490033e0c22a8f8681973b3c0658f6c83bf02fc26440cb8a0a455c22d8455086a3e147c18f8107ce187489387f90ffa20043bc87ab00c2069c0aa814b029e3dec79c8f0f060603f401d81df019613228abc1551ef61c347c3515588fe3afa8a9c5af0b7945462c38722a29f18a43a650bb80ca42ea8a6c7d90ef9452e2c18512a293161425550b5806e42d28a3c3e106c60c922f7c5ef07f943be0ee90c7083d3d761b0832e9a3b011468dc5f90821218631086428a0b3b3c282806f1a3a00fc7c2808f03fa16ce0748f748a0b055489a850502963b3c7c28f7b1e7216cc25c8f828b673db418190ef1f0514167c288611d9e347401f8f85029e44d47ae85f9082610442c584d909a203a47ba82170a0a14542ac85bd163514167c291351eba03a47ba821709a213642828b1b032a292a282cf85226a347401f8f5d0bf21044209858b092a141468d814b02aa45140748f750d26134479c80c50b66066c8a0914706562eb28a3c03f1f0a3d7487086a5042e023c00c82a901612eb65d68129171516ce0bd85b2a28b0814037808ea28715642de51418c42440289fc2c7020944f62898561095944ee0fe806f14912186436807110c23e042218f86a273187484b51378a1e413a89ac07114b134767678f8501c6395a68dcd1b1a3a15aa899c473000d44c63a787a8a25f03a40718e52a25b41dc87c512ba1f2179c01d883d0fda0ff2894c60f08394436030910ca24718440ed50f98bce18da877cf15218e432a85ac4811d7d3b4e7698f14a07717fc2084f5d9f0610f47c34ee78ab21452769c8010f56076a524c27f13a318ac0f6486d9f0610dc7c048678c6210c2430c6230861216e3178f5c822b06ac08a4859872240ea419c6111da520ae30a90ee90530fb4891482787da42d2411c06921f1208637e8ee680ab069402a48098e2e29223f4c4cd13a105b60ad816c82fb05740be418382ba060a390c70f0e4106d60d281b4837706940dd41b9834a06e20b7c15b02dd05c60ad817082d3056c0b4416b82b605aa1fcc3e507f10ffe1f283fe830b05740c2418182ba06020bfc15d02fd077e0d381de83b3069c0ec441f87ce107a0edc1a703b51cbe388872e88430f9c21047938fd21e4a3c3c7e90f0d1f7641988088ecb1f743b2474f90561d3a3ffc82b0ffd1dee415877a900f2164403476b90b21daa3ebc8670fad1d2e433874a900b219c40246ab90da1aaa3ecc86d0fb10afe43082be8d57216c355454d905215323edc8270a991f66410854c8faf208c2a6435f8fb60d7a3e2c7d906bd1d2e3eb835e857f1f1415f400d8e9600323a7c74f0019449e30e806909721072892c629085543fe03190fea19701a486542f987de0be2841c1ab210506de2f681b69e2b01a478a40bb82c202ea24cc3f109311ca638b8728819b16a4066474587da1d123cfc1ab0f3d))) (q (q (ReplayFast.packedGroup 6 0x17cc8b940559b62496c02a843521c2496402b441d83560124014405580aa015e92d8d4d02c2015c00780e51e96339a02bcdb101e22eb46d0405580ae496c20e8c81097a496c02a8057083a32041f78cd924ea012c3b74cd9a4b6015402b841d190236c40b181650ede20346418f851b4a351c69585e90f2d1dbe3b78d3f198f039466c4c838bfe4662640cdb1252a003c7a6441d80ae015492d8db1083a003c03b8bad1901107602b841d097b12f4947876f0fe512f69458db0883b12f42f38d490ede0394666841d0f2f016c41944bd80aa0fbc92d927500921e5c03e84bc8f2f01f492287969903351c3f9c0e519c11e5e67180e51a911d8667b80e5198d12f603f837906de1dbc1498ca70a820d14112441d8ad2157c2ab856524c1077e0b08f4a80af015c00780f101ce3b720acc5e701bb184431b405780ae496c06e8db102be059407880b10f2e42243f940dd9e9a496a02bd25b1b6203c420e4055a4b612f40ac8055005600cc07892971b6101566d8815f02ca015407880b3175a02c402b823904b61fd40ef8f8480af11e468f929480ab36c40078055190211e402b87ed1a3e03c494a40558092003c11c805706b20154072925680af1d840b2816100ba016c02b80dc9903057c05b415982b2350a3f9c479094612a46a38ebf1a7d1e5e6d8823904b6015468a441d82be0594949415980ba36c40af8165252636c40af816502b202cc5d680b108f212a46a3823904b634fc75f8d150fea077e004805482b3183c641809d02b2057c0258049249634fc68a81df016e08e402a87950f3a1fdc081841d083e0fec23685a1099e465a0efc04b1a7e183c6d884a31a8e077c87c44bda4b636c43cb8d431aa6017425f802b097912fe0af8165250202ca25ec60f190602746d8815902be012c024924b1a7e345485e8d47094602dc11c80550f2a1e743fb8103083a107c25f84bd232d1e5e6d885690abe155c2b280e501e21e5c64087f31b4a4a445d64c818c1e36c40af8c81252a3d3405b802b0096012411c8d170bd248ea640c60f00ba02740ac8161006644242f3883d10761fb43fb83fb083a107c23c84bf097a3d348cb800f1e9632023cbcdb102be36546c484a3175a49e405b802b009235c411c8d1922121e5c02a52979e9a4a5625184a91ae94a4e0158033006234fc68a84a904b602e2948c00f0edd43fe23c8d1f8bce0fea665cccb21fe347a947c68d1b61493e225924ea51b112c24d8750a5171a346a3528580924a12944c12502ad4a1e028927ea50b180412d81d0a507117c0474bad89463d32533c27309822eb453352818ce602c293fc253240149f620b8464a4f741347615279809612747a6527786f20d9c0af8165016602dc024825ea4eb058c0b281ad00fa00a2939c03f01650a0614080d8a4e30f5457c51a1a342074c937c2e70a2949b62d58182a2f32bf439c8b2a996b49b434d925a994f01f48bc4c978fc20f5a644c7b30fc532166448c8501be038c64b4c85990a039c65a4c899912329c0768ce0a4db057c2af855702c216f40d0526b86920f82561c32506062b0a92dccb924b635240758c98a4b73524934806b24b632e2934ccb91a9203843b78ce29b1b35e46d684391b19499e2e68028a49317fc02284592491499630790f8a4870de41b79242a4c70d2c10d52618ede1fca92fc13b02ad490e1479242a42b013490a525d9af210ec6c6525b81c2338a92cc4471af1495e3b78cca9f47175c33d402d805a3e8a000c02d0001495602e841ea4a7192476f525187da0fbc232524f8bfe4922926c5370e99492e2f385e91a7e014468a4fd382c605942ee8fd2a493126c20852479192027c43d4d278e5a311206eccdd01ba349a922c16502c2037614480dca1d30354149405980b243a27d1cfa30001490e0b2816101b9490639e8904a47f113c226821ea47b028447e523ba2c20152404c58d0746202291cc63100fa46b291bc0a502dd48d60f08345044548ce090834b02ad19ae330866b0bc148c61f983ef0a6910160d781ad0519050626e840508d104f609e8141005148be2768512a42b0bb490a522d8ae2122a915c6690cbe1782914c5990b3a30e2913c5d10b8a1b62912c46908c2188c3a652238cde12ca910c5752439487e2b0855b0a6d486e156921aa43b0e4404f816ea437078414852198c9611da90bc3a90e4d47e62ca91f8a4270e1414d9212a42b18140ea4295868a079410d4291852a0db414852138452092a908c66f0955483e08d8512a2434484147520d8cfe09da905c8070f1d482639b873d18a9481e27a8104a40b0e7484c52038aa214da900c60103a10b7613b87bf098d08ee11d82dc839f18040e751ff83c20a3a16fc2bd066a0b7a8fec6050c021caa8fdc6570afa1c828fcc3a9213147de1ae823b05bd122e236848aa3eb079c81a46638cda198c2f051e7874e479a8f9c3f50a2147c62ad84b0a3df17fc20951ed8ac212c28f5c5870e4d06161dc85a502521b940c2830f23d31f3c3c651e78b0e47628f2c6030821478e2788104903b1e1c40e51e184ba18040e951df82320bca8eec4ed0a69476e03a8028a3b319c484c51d78c5a10aa8ead0cf02d9474e1b9825ea3a313b428851cf86da097a8e4d1c9091147360848170a39747240b847bf8f7e204a8e4c8070f05471e3169118a38b18140e751c388ee) (ReplayFast.packedGroup 6 0x42ac1114c899912484a983c67123f14ade82080c523ef4adc2a48182a3a7433c6704f5fa0ba1d222a5d0cf24f1140e0e182f489d7041c090816d02d215ec04f8b7689d3028481c41a9a3a60b0419f81a9034204cc6ca8b2a896b1c5c63f41a9a3a60b0417d873f059a3d7c8fb9309074636749828a3b17722df463a8c6302b60e1c98383b1013e08a42bd8da50efa1e0c3c087090f662064124824b036617b417781070a02140c2a584e909d600f43ea81a9096947de8e982c1073e4c2438b8671260a1c9469f86cb0d9e47da984c73f18fd47de0d081610266350c1e5837f065218bc11881df03d9474e602873f075e474c63f83a3260a28ec5be8c63066e0e1c1508da4a3a70ebc1cf8c7f147647dc3388337070e1db43f091d307ad3d7e14f929325562edc1cf93051a7f0e8c15981bd0ce23d7c69f811d05dd4c1e1c38a3119c235c45b453058cde1ca2981c67304bd4c061c38ce0a3ef31fc51d86710e520e1c8fb52ff876649e297ec14b24694bee2378538a5f31f7c82092f7a4f231b297ac5510ac212ca95dc1b125754bce2a791f0a5e319cc7aa52ef8e3608c41bf52b782ba41043db92b70fa94bb694c926c98b316ac62c52eb96fa477c51d52e980d6023a973c9c1018a27ca972c2c505dd4b8e0c184d120c7418c3c752e19666477c4f952df89a2106426252dd89c61a9296dc1bd043942462769090a5b30acc69f427186ba09c418652d7877a060a96ac0c9184d41560b182c320a94af606892bca5a71e2c3d7874b04920aec0d982eea5a303141de924aa59f1ecc3c152cd89ba4692965c1f10441170626e85c0a593071c7aa4f959f2a003c37b52b3a5661e2a963c6d305e546b632091aca58b162c94552758c820ab493a52c3880212ba930c57d0cae4982960c3b1076629a295fc403251d45661b9836506f2456295ec0cf00514aee1618028a5730e7c82a906f058a178295bc275061205f295ac48b184d4ace3b691dea5634a3c00780450e9a119a957c2a115794566837915906fd4ab61d983af14fd4aae14f82a11665458e0249162a553012483e52a780ea07ba952c2b315f94a8e1a58afca54305dc82e529f858a0dfa62cc0c5030528c65188ce118b14a76424879885c70e7c1715299a5322ebc0638a68a5372c4c67089d6a53303140648a9c8dbb1b7458d5297a0860f5a94ac04b08294a4e14f8acea5231acc2f0528f88d2117c038874ca51710042555279818e16a40c142e384be0b8c1bf527583c2023411152618146122e267848a8fbb195c3ee52598462460a92bc73f178d492e2d28182a48b1f7c1eb5243856606f469f82eea47708c4328523798fe48b639f8c3c9493012452452238252485e2d28180a41f0e7c0de82b31a7e0bda8fdc561095547de6708c62a3bf160490e51db855a462435051d385320a7c1508b2b17722df40de822d207d46fe2008516a37b0dcc13247dd8146092a3dac7dd0f6946e608c83a102f146b6159808d233b06f41125199873e0aa40e49197845a097a8c4c6850d0e17824e1c3bd13853b5e2c88ed69a930f146a44c8183ee32028bbc61121bd45ce1c591f6a24f183c8bb45058886141208ac04f0229354e1548d52852b021414a512389da483a88ec4cd245943262c89222a17b0e848ef471380b64672355c06121910afe38986aa835306a415f4ebf87223afa68bc3951a2d33360388ccca11300f48c4508380d246e22f7c03b0bdd41fe1c991fa9df73bec37e87051fe533663008cd89997180c665506987de49d2576c05115d93d362ca92169e8308448de4d1d88b63472433c07d10cd3b7602890829daf1c5c24d848f1dae426275fc57f246d36962bf907f246d36863a890e104b936761d181210da20bca6cac1e1206936262c284df0b7935d61c282a107ad35c62bd921c99c315fc6704d5383c61a1c83a4d4d997632e42b545258a4a060207cc1831bde03e26a4c2af20d20f826a3c3c9237d350e09983cb064934fe1b98363037a097a695c28f0526024c8ed4d19873e474c1784d178b0205ba68ac36d06c20acc67bc67304c533b650480a11811339e03a8f9299c7163c90746798cf21ca2670c0a102dd0a6e1d7829b04520f5c1af82fd04e93376037911c99b3012412d81d4894b124c252856a99ab191c34047158e261c5441b4cd180b6448a666c4530f81332e0279126998f18bc0f74c8180de18bc8d6441d82c6059420e4bad801e1d6a3e5c40108d112fe3e581da80ab015425f8c988fe70d3410d44bf897e496a3b1c155043912fe6d88763097d1dbe0a585368ec7003c01f92688ebf00f42f98ec2897b19cc059405580aa36c492d8bad199a496c6a4875f097a05843b0c0751e951d7e1bc836f02c20a3c06c84bd81e21fca0efc01f1e81015625e800f24d201546d886971a8e039c0ef8cd0897b003c9348049009600ac02a8db106f20dbc25e8c810c4a33343b78cd9052607b41018cdd00ba33543b08cc701061d8c3af87f719951d860079269008e1d8266ac0e519a91d8e02b87630f3933760728cdc99b3003c0ef9268999b01543458db0990332046d880550d16003c92180e51999320602a8db10d2e003c934804b097a49746d880550d16075c007924301ca3374670880119d91dbe007926900961a5c3b7843b088a36223b7cd71087e35d225ec055001e02040788d9c80af)) (q (ReplayFast.packedGroup 6 0x664079c24b176a092c07982b713ad03ce27581f107461c9c2c88809049627cc3d689e707c20f1c079454b853e0a745aa424b8a962ccc27583a303e2202439287270ca616441258b76966713ac1d181f110121c9498286530a962ccc125c391013e0a7411482ff259e092a599c54b03e213ac1d187270ada1c9432993050f5a2df41df8b330f16064c9564b338f5a2da4050880509162dc22a5c1f109d60e8c393856d0e4a194c98288090f5a2ccc5d4809f05fe1e0c403848b175d13ae275854b1769140e08e850290d30234320822289d74b6427547b1809641f236ec5b1031513ae3d687b1072e21a40c981f10f5a4b8495a8391053a08a427582bb05821b74114839102b61c443ea874b0efa1e2c8ef92c089d7027c1c887ad05e20bcc0d9930d09d51b7663f92eb155a1b743be48698f5a064c69f41f183e221a45dac137142521a643486d1074607c49828a7f16ee0e4404f829d04520bfc3c187b30496194c09b83a3213215b414e9305183a4b5442c84cf184d2dde3d6813716a929fe09b8b9a94631ce45be486983e21eb409b87b198762d548ef877d0f6e48dc5aa8b9b053a08a4613847b877e032490642fd872641fc43487dc828716c40a1818a84eb18b437841f18326152c23d8b770da20e5c3d6930501e60f8415b89d7260a4b8417f877d2082293462c8b2a81e74b84114829d03e228ec4e092e7144a3164051878f0ed61eec07b80f304ea275c26a807f03ae0adc1118641143107c61e180b725c208a414e815b0722027c3d881f105fe1df43db82750dba2ab453f871105fa1f5236ed041256e316460242ff872235c451841f182b64b840628aad14fe415c38886e30efa1b743ea82b705fa0bfc72e8e7903e239225bbc47b0da22ed44f98d710efa41045348bb907824bb23d8c3db1cd511ee3d689e7072e4c1405b87ad072e4c145b480a10da22ddc2bd8b3314ba0ef4062815b0d962df438885ab18b21e2c3c7878d0f221db43b587cf10e633840b58353020e1ec415b83e106d60f0c1778b47234a1b8c3978ce704da03dc736847b2525339e5be8b470dc60284186870d1c5a38fc67381f91d6d38fe0508e5f1cce19045af4e2d9c7e38b494cc62f0de11ec63d68abc8a97064c3d882b70a96036415b9299256a4ca614e8ee2a61b4b3c12452b58f5a2dec3988b7c8a970e5c3d683e10786152a435c78710d51ec60c987ad256a4b845948abd13ae2cac52687b123bd4b861de83bf15594ad63d68d3e8a972edc5c78a6925c22ebc1dc854aa537158c2aa85129a7f2ee453483c11a7d37fe04f8e2e9a7f2edc5dc8a6925364b8267bc4cf019203da3d6ccf71a7e37fc0de839f069604643d64d9d8ca64ad2292c6e509ce16942924d3f99ee367467b8dff069634fa81bd03701f54a4e27d87d685cb0dcc172825ea1b74a4c57e4dffa61a0e7c6ff82b1068e22cc1cf8cf71bfe0ac41a383e1037a0d1c158839f06d60db41e182ef20be19e486d814f04354c9e3389325a39e0f826ffc349073e37fc991c3c5054e0f826ffc1931bfd19d61cf86cf0cea1c926ffc2b5149a37fc1cf83e107862bba6ffccf707722b3c5958c590b561e4443988e311ca0e7c338930507c21c94902836d0d961b3c2a986e30e5e19f46ff52a58ce21a820b5c0a102d537fe35286a10ca2178431c84e299ef4b646ff8cf7078a4a92663c53900de331a98ec39519c133de96c8cf725494c3696c8afca0a70e548294e5f81420fdc72f4cf79bfe0f646ff83c3261a4c741b6836b073e33dc0de905f04be0bbc33990dba1b600643ae814f0c4a0892986d31d1bfe0dac1cf932319ed4a6e3be904125d933de6ff83c7263a0eb41b6930d073e2b3c5268b2b18b21e2c3b6819913ae0e5468b929b013a33da991c1bd04364c860a782eea63f052c29c531d87b637fa5ffc6e117fd4c6e2b2855f0a694c6616083249bff4b6498c8afd069637fa98cc3491bfd21ae4358720897b12f412e4dffa5b237fc952d31526193b860a5821a9bff4a941cf83e09bb7376c71780ed1dc1373e6ed8dcf01c637fa98bc63b0bc14c563988c3ca54b0ad495253138c421bc2952d2d925494c3696c8c3b06924c34594515b80de456a988c293051a18ac987c06f03dd4c3696c8c3b073e0ac41f083ad078e2aac0de92d918760ac41cf83e106d60db41e282ef20be31fc5db8107013a05cc62c8a390f1604843b68c730af605aa985ce711c02037c77152d987a204da8ccc66d233109e633f80c904f14b0662c8aaa933f041c4cf50ab855a078c31d90ab05214ab652e8c59166546f61d19304a0af29746b88aa29b3b0e8c33c499f813a05a23d8d0cf18b11eb6177867125b112d60f1828e84ef1b7c33e872e83530e7c8de82ee82fb06f41598260826f1ce439f84b50352057c1d08119255a0b0419f90bd05de18140d5817d0792415c1bf823318fe16546ce8179031a01240e881e11b2a0c9c0938137027604bc36f8029132a4174460899f09ce165c1d9852482fb4ab416081a9067e42f435d811907420bbc39f8c7f0b2a36740bc818d013a4b048fc865304b64aac5dc8aad18ea2df490980c504521eb43d887af20821edc40c87e1030605f4968827704ea35d429f85450c2e425c28052ad83521cfc9565309a4f2031c83152ad98fe47e40c68671255a30145568b7d066e4be697c8d74a157) (ReplayFast.packedGroup 6 0x34661cf81c90bee097c68c837302a20bda9c4c2c30222041251fc2a1147d2e6605089de958b0a745cc4ab195622b1296dc34b25b54e1e07280e91c314e1652a829d14c92b16562829d15693eb6137826b1f593f661398fd8a70717442e286d2a4c706f49315381948e0a7c5204a5385420a7c529537f9ce2091c7ba537d9f320c0c7a752c79dd60394706411982324b1a558c2a1053e2ac29bdc01b001e04929bcc5dd0b961b629bbc3b507662ab29bac58d0fa61c9a9b9c6c505c10c4e1bf831305194c361cd930ca6a3181436a4bd997b24d445ee4bd98d862f62891c58f22454dc67f48709203d3c2677587091e113f1e7e38eeaa6df18040ea536d9dba075430084aaa6d72bbc570833315f91f1611487c4a6c300fc7aa42d180220b42960c011001e0352948d05d252215aa78ec2d705aa3c728e6c34307c10b2e35a82caa38b0af4187c3b9061d46e62d380c926c131661c6857b23990c360ad815d1381092609792c082e3056c186824902e1073e1df8c58839b47140e7908d1dba07348dc4bd98d822f629b4c2bd05c14bde1d992f6a6cf0e0c1c28b3c9d8f18b4763536587720f04602536384520e2c3a553618cfe131a1c7c38f0e414d362e890be837f06fc9a651d3a3a649e2202c023003a10129afc3a706fd4d760f083451a854d6e0e08260a62f18fc98b42e1871a0b829acc60321290b8617091e8a6af008c00e80d2a6ab008400d80d68f571eac4265353862e14529a8c6c518e54d3e15e8784a69b02b412e534b8ce22ffc3924bbfa6962f1c19b8bbea6970ce419a8beca6930b241935347854a07841e49074a68b0b2c9a1c021002602ca138c2710e5d19e61d38678a68341848f4533f835606b410e44c788da133c26342e182120b8299ec66f0e4544c61f39130a6770ebc1da8c04a5d74104975533986661eca99bc73917bd12d635686f120e212d2864c3ed07e24a4c864533580460054058476186ca1d82999c4dd0c821aa2998c6ad0de14cbe1e2877f85561dfa996c57f09154cae1e1930d86820f8297ec6230bc11f2e32087ca8c8b1ce451d42d1801e035a0a1c3cb0285092616a82d10c8a0922186c38b06194bb635692270de14b9e2c686d885a70b4c124513180d244c48414277878216ac15583c503c20d04973879110e60f841b18365064e09dc14752eb8fbe35d2973c34105560f042d5920d03024b6605e8127259f4b3c6a352d58cfa1a82969c67d0ca61a82967c3731b294b0e97e8d94a5830b1c6ca4d49876235d23d9c3af1ae90c363be87830faa1ecc167c35d059e09220ebc30d0e5e075c33e8d48a56f08b483692b584be0124956c5fb03a54aae2fd8260a54f137496152239cda1584432520b8c4a4a9a8f4c38d0af604240b650ab8772488a6edc5c50da9367602890dc861f04a42d2830f23d206023e4c5f70da90b863e482e090d716041ca886b1a2d2ffe131825f166701248b747ad8046005405946cf87e60fb428842ff8092011c17742bb85762ffc60242bb8dc61b9463d4137a19e3afa079cd9d06960bfc905813712aa256459982bb074603cc3d691f91e9a1b2c3679305231242ac9154d9d8f5a2ccc1d182ff05763674160833f05b9367690581371666202461783a3260a30742bb82ff23f2194c0c682bb013a2a345f68c2703e2373a17fc0f31bb6482c3d6813716aa284c04f81a116660e8c4049305185e307417f857b0f06201c9558d9d0e494aae1d19305183a20246178959079a1c5c0b0906f0d961b3c613846d099e122c244865307ee476c3208c109bb7482c09b87ad0342376c61381371426056c3d68b5501e60f3459983a310124c146178c1d05fe30f42bd846d099e1e1c38885a710b2153405e84e7017630d2951cefd1d42037c70c42dd82e60b7294fc019001e02d2845c3c521154a4e0128017016149b62d583c1030148de1d186d10b1a1caa916d0cf1ae148361e0926ca41703cc1e28b3307460abc93551b98b1612cc2b08518a11310d484451b38efa477a85ec42308cd415e1d783d69667415c599813701e60ab457e507f8bf617dc17a505796660abc0794ddba55e2bf2599d0571666376a82bc3491bb53ade147829104664112736c4011379399e4aa8735134d397e0d781ad051d39767dd8f71048e39aa3b0c2930ec20a3a202c0d508093926177811903a138fe0358f4a83c7078c1484e2d89da162c20085109bb72ddc07988b3872e22ca6e7c3b924f134fe38c929e976b0a4c146862b03dd151e2c5854696ef2ddc5da4ce79b9e376c06f80e71cdd2ed663f8ba98e7230ea5bbc731245903ce0798349166704dc9514a7f8d5a41cc36943a192f625fc01442fd8442238a16ec11923660bba15dc595237107c6905848a82330bbc30282f281e707c416e811903e204dc0f887ad01e6152c5cd8b5504520e849828c1d0576309a16ec1371879046608c818d01e50aee1df80c90cfe169c267846d05b904663d681f101e629fc97082fd02320aec09b8a8c857705741148137217a30ec61e82bb0e1e0e4c1afc35f18b129fe0f88a7e8a974aac2a58b9a823307c435d811885fb2d545bd873516f9046607983a10f5a04dc08c8c3b17362d5461e870f0726152c11483bf05fa30742c9818d02f22a3404e815d25a631624f9c7031dd50d7e3c8835e89d721cc397424b843a0894037875c83e3)))) (q (q (q (ReplayFast.packedGroup 6 0xfb430385e09cc308446d74e3384d21a224f0c71b0ace0df42ae8555035627841f781590c0e3b1c5ae41599c66348c0ac8d5a9c670fbc38d85670e320df42ae8555035638cc76385e10c5239843828d869cc344243828dc89c77370c8848d809c6718043028e330c221c2c69a4e33a1be32e63858dc493c3278465c8cbb0e1a43e46ad4cbb8c1e18446944cb98e361c640d583ed0c0e17843138b5d9ac62d6e3828db893c3363c6da860f221218dc2f188010e1a356a400cd2f100236cc9248d9e8ec7179c2f28d84836b18743558197a09a1d7a030c69100c2137c65c4061832e137c05b8dd509be02dc348868d0d2a138488b89e100c201ac0da876316ba3a747348e930c1e179c31b8b5b10752d762f180b70ec63994308863710763a645add04b210609a49ff476380d606d42f4449984863b0a0dac7510ec63b4a030c9e109c2445c26f80b709321a340308e370bd201142088603036a1c1c75c41b5a22e17a402284110c061d440da87071cb517a674c84391d1d06d688b82432256398488687a306b21d7c65d8e8a80c3137c05b84e109962d6c2f48b5d0c22018431b8e3b107a090c1ac81b496bb17a47348e610486183c8b081b496b7137c2708b5b1cd238ec72c80610ea2179c7494b5b8bc62d747308e3300c301845ad4b5d9c6e178c0318e6516b709ac25f49e189c2445c26f80b709321a3438a94091d32395c30780b7099617a431b883d06b206d41218eac836b2d6c4f08b5d036a3b0c3af846d0afe0e3401c91cb0911502674c912b88723a3c65dc0450822180c3838eb091f7090c72b471580de010c0fb808e89331a54738419789be02dc34a8e7111f6137c05b86910d1a1384265867d032e126465d80b701ca183c02e83e71d5a39942f19177097e20ec14e87f716ba1c5477c4cbb89be1a4465cc0b71d5512662208eaa832f137c05b869109c2065c74c8629222a10ac00c800f09323aac22385ad1d1e32ec65c840f0822142c71cc6032091065e47d84df016e1a4434684e101ca065c74e91b71c75065e03f8197236e3f9a0cbc0e51cc23a6c719805b0bc612fc134829d053e03640cb8b4a91f7137c05b84e108de3a6426f8695016e39c427084df0d2a1a3434880b71c721104307805d07ce01fc265867d01ca3ab42f1863710761fdc89492550e2a0a8414e8fe709c20a2406c819717251c562d08637107623ec5ad89e10e2a11b42bf84c702b6203c3b688050fae05ac24484e7225538e673980e51c720a249ff540788f21cc432c540585ce423225fc611097d13ae2d583bf019a19fc3c884eaa80719cc35243ff8be60ffa599c2e916650956019860f04a90dd61ba836f06495006181891e8f4301a413688250f420a8a9ffc19501b14ff61288aec9df3187477c53fb807a461a7f5cf851fd63c7e16d8f1ea6834d041eb53f988763e029fbc5ad23b94fd62c191430a214fce9e887c09d8b162c28843ff9d8a0ffa0f6c06f03d94fc638f8f8ca64b0e6499251d58b020e548ea53efa00a1c7c80053ed9c461c7c71353eb902216da862c585218a16f2309c39d0e4914263098508a093160c82453e985820cfc8c253e7873a4c129f2c6e12041460e311842a8ccb19948c150f18b6a43c29e4c38d02d93f167e2844708823efa952c2b5254905ae2bf816aa4eb0d1493a4da5870e4f22124c3450491140e1a585028f7b0de402a865306ce098a14dc7bd053534ae72f8d2a9057049c4154b87872236921ddc3bb170d4f8e1da83b1075e2e429f0c21b0c854f7e9e0939f27bb38442218e209fb33eb476c8f0704da3b8a7d6cfad1fb23e629edc39102dd499e1b08328a4a349449338468a7930e449e442c382220b0a9ecc59d0b3e166455453d78c06105296bc0c525ad4f565bf931d13d5374e67380e501c203a46e9417d82fa09840e48642a7a703c40778dcca7a3006400780b0a70f18c42f0530ba7a63f3a94ad30b1fcf4f446f180eb1c6d3f362549294846f08dc3284e09a70e4f4c0788de29c0f381c21c8e089f8b3f1421d8fcc9fc73f8c21d8fe6a7a74e1c77e53c3a782380e70893c31c4137f67018dfb087237f2218c5c508614f4607080e51ba94f3e14e8b58a79b0a7c1508b3485e30dac1b082f0a78b06ac9e252c9873e097c9648262a797165439553c9872a2d5a9e3c4471ff548de338923691af15d442c48cd91ae0a7c46653c1a7823ffc21d900ea78b06bc12f53c38872385a9e0c441088e3fe29dfc5710ade306251fca3f148d4ef6300867a858713d416153bb82764c629dcc751081a1d1430182f4a76f32ec0758c9aa76b4e7435150b98bfa42e433d53b38bee17ec17853b18bf2104a9d7ca17014230829d6cf571fea0c2c7cf53ab87860f142a04a218aea15c42b78a20940b1b8c50253a99ba237e40778e0a85cb0e7c1724fa38b923e8a9d3c6690cde10529d0c1ab035a08828ddc1ab274126d605089b491df0a8414f88eea2cf17342ed867a944f18048dd42c38586459a2b9c5730aea15c451353a58022003c06953a38ae615d42b78a32a4cf499c20a53a1835a086a9cfd00b2032110470c539d8bfe103294ac5ff25294e6e1b5836105ed4e66523833714894e5e93b9268a72b0e1c1c2838913d14e4e03893918086023a0c0c47d03014e3e051809f13754e3602192e8a717061c0ab53858c061b4a529ca532709) (ReplayFast.packedGroup 6 0x35fc2ae83ef0356155438d856706fa181c7638dc1000210d48cf87511b3a081c3198dbe840f0ba410346338ac61aec88282e7040f1c0c6b241f9838a35f4380855d07de06ac2aa871b0ace0df430381dd9d8e36e20ecc7050dfa356c8718d84838b042c2238435193600049c9410b9b5e020e0d585fb1c65001634a8ca480030004002843508de07746c74005838a077400081f303f236440fa8d5d03b224c4002919d0e321c5c38593511b3100160e281dd040e00040f98d4501d632cc02480e519be18cc0fc8d910bce00cc0ea907d0dee0b340b3817308f233ec1fd87f10fea428c3b2810b000a020a498c1c503ba00040fc8d9103ea3574302870b1b310716103800103ea07cc0fc83770ac606ac1f7807d04ea18140e081c516b624c46a780eb01ca32f46488ce892630fbc49880eb01ca3364682c70b1ac533661bb8563198633c4648d07d012605cc8ab4b5b96b6353c07580e5197a43946744b5b926203ac0728b5b0e1632bc8728cd696b7330c8728cf0926334f43858d568c6718cc10381dd000207cc0d58d731a8201f413a81c1038a0fbc1bb856301d603946588cdb20fa024c0b9802921ce0412319c1dd000207d40fc81ab0c0e3a2c13a862f1aba36443828d9a8bcb132c318807d22250cb6019915484eb1c6c38c83ef270d09560788d4e840f077400081f503f2076438d87190356327464a83ef0c6217843028c910e16328a0eec1d91936077400081f91b5d077600081dd1d1618bc5ad800103ea358a0eecd7d0882017412a4001800234ba017c71904e900060ec8001005e24c487180dd8e0e328a017c00121c624c4017904b1076077422080dd0002081c6a58931005e1ea4825883b03ba11043ff8ef90a3a03ac8bb85670aba15542b1832d1b6633646a6432d9d16105c4988001041e0cf486f86f30bca1bf43199127205e1a346d541dd805e412c41d87a9065a24c43088001040e1c6438b8d051a2642cc30383ed035607742f28db69a0b3414689c05b010635f2682c7190e2e42cc682928d1b1d34166828435089645dc6c94d058c0e0dec1b485550ac6467c414851504c6344a3fdcd990dfa366a0eed1b10e36159c1be855d0aaa362c6d48ec70dfa36aa017c05b1262000410381dd088e11046a58825005d077600087190e2e42cc02d893103ba0374420832d0106016c00082071262077476a80eb107620948868cd104d2360c66d8cb101263a748578d0500e6182c3fd8d729d3b360c38d8e9d1b0d03763b180dca1c71c6438b90b283bb24c4000820703ba3b5638c87170e0e42cc6ab41dd80b6209476a81dd01e2369a0eeced512623a2c00087190e2e189c07590e303ba45dc37e90df21de33649a88cc2a1df1c6438b93511b89437e303871b0e2e0ba40de8dc5198612a433d41dd9262184402d81dd1daa3a2c31390df21c620ec3fb86e51df1438e0788daaa1bf3a2c31480f11b1542ce17493509dab016c4128931221a3a2c668826901d636d431486272166337c6cd8cb3215e024c76a8d06a1673a2c498805b104a42cc41d8db50c4e07648868db9276e3394857809323023432859c05b104a3a2c4988001041e42cc3138db4a16745dc02d882521661c04346902ea1673a2c319928d1b85344e1738edc994b1c6c1bd83710c5246dc1468688926324c40004c8d86963b72498c20f1b5d00066898daf0c7606ac2fd8e33191a358c00081d90e361c6474585e1126235cc0198e610e3242cc6948d9b21a21ea419690e29263329421d8930a1671bbc09d86f0994b1c64692861d0e06361c37786f10a3a0bec73090cb218e4952646cd131ac607640d58c9d0bf618ec7458e33192a32343818ca51cc2187403487190dde43bc3784e338e361c641f792fc9bdb11e46b7c04904a21bda689c70d1ac533fe38d856706fa15742aa8d871ae60fbc76349318e2e19044b6873112e500060008d628df312141fd40018e060002017cd8f1afa36d43148e8a800324c4105837706e20c94000802f0c5a36e2041c447221d00be1f7871b0e3206ac2f086051b5e020c01786f881071c2c6e5402f8e3215742b186f10a6d0006498820b06ee0dc419281d900023a2c7308ded0e3200bc3788ca4805f33fc041802e99ff1c643788d1281070c0c041882321763642041c7190f4e1ea43bc832d2166020c28e80330df2361a017c71922c1000669781d91bda24c41058d6f0c4e37046528d131b36110485d87a9065a0004041870b198a00bc6e58251242a33fa6b7c93104160ddc1b883251c6618ca49ccdaf0882326a498c1d9044618ec0d5837706e20c940ec82230bf635bc38d87190bc20ddc1b883251ac634bc1f7855d0ac614f46868303127224c43708db89cc3326c6c7843b1af935be38d87190aba188437c92310bc107660fb820d03b210d40a58d6f238e0ddc1b883251c6715742b18dbd8a6a1bca6b7ce61041a2d724f0cd8f087235f2305c71b2255076610881f7041208346b78d4f13c2412c6b28d3103b2052c68741d98e3601948b88303104a182c0ec8e331b7935be4f0904b041a08240fb871b21be052c8e586111a1a01948b890af03b620946b48d6f04d23a728e5c1f71a5d45863788d36a25718a434450df9a42412c69e90bb0296340a4f0c2091a9608440fb820d107627846d74eb982960c9274ec6270d113a2e38d87190356)) (q (ReplayFast.packedGroup 6 0x36d41f787190356072c31686631b65072e41f87c3047200041bd83710e2e072c14786e91a6e09b45698ad10e6a0a8a0e5c3ef00020dec38c83690aba0dc42b181ab194e18c428d807d04ea198c0e5874d04c634ac09f85368dd30dec1b8828f0106000487686548c33018c6c580831b4632dc0318d8b0106368c1f780010e36159c38c837d0aba155438b81ab0c0a46ac76386191b561c146af46e78e361c5c9de46c7863a1c0c8718d648cab34c4383870d1a6a438c691451993121cc44c1425380d6010c7aa818d1e95081e62089771949072638d87170c02094c33d4063840e1d940e280010df235dc0e48cf9235614f46bf860f0ec61464658863710761fdc03190b119b5018e03184b92251146637c8001039233e48d58d85009a081c6bb87650e2e14646a0927f1b02120c5ad45198df2081c0778d768393081c37c8d770eca000438d87170392360494286010cf632c412980ef1a81072608382070df235dc3b281c500021c6c38c87170356194c29e8d7f0c1e178c31b883b0dce236c5858b030cae120c55b8cb104a21a8c0e48ad91dbe361c32a8d248393071400085550e2e158c30281c90a321b1c6c246e78a7a2e3232ac7f720960f9c0d390cb1df21b9c3748837165a195458b453d838a00040d585fb0a791be61038765038a000438d8719035623a458385fb0df211fc58188df19491be658385fb11d21be40838207038a00040d588e125361c6438b86d291c3041c38d87190aaa158c28c8da915e213f44708ca4960f23a437c803b020e081c3b281c5000215542b18b070c0a14645888c91196f1c1c6d44c91a2aa41dc9324b119b4636fc23f84fd16212c961f08930960f23a432986f90076081c3b28417038a00043548a49160e368c23f845f16052c1e2f5860f0c6e20f43f69155006e32da474c207160e367a29ec71b0e321c5c29e86390bc223a439888ec960f1fd437c81072536081c20b81c500022c9431a845f160e13f46db4b258df2041c94d82070eca07140008b25192213f458388e11b66000438d871903564a143008ca519792c960008481162213f46e28b250d1636fa58ccb1f0dc22c6237cc0010aaa158c67e91ab0a221be2652c6390bc132460008dc5250a330a5adc71f16292bc638b90fa8df32bc41038d9e806f00dc37c4af1800233f4026836906e22bc423f848116b6463c6d9928524fe32bc656868b19820f8425b927096b7120423f800123562d6c6488caf19861c2c65e4c91800246ac9428d67197236ea5c6c207082e117a5adc0012356081c20b81c50e2e233417386011b8a1b1c0a98462964b371c25b8b0e95e3000410387650e2e2c543988b16958718148d5861985d24a6c36d4207840e2b0c68286189263423c4984ad98fee412c38d871911b62c342f0862f0c4e34946c18f150cfe420a319c0010ace15742aa85630d3618ca561cdb70feb18143fa4a678e3218bc18d86f0840f081c8718db70e0e36ba363cb0b160e1b1c56c49398e0e36da319cdb3149218ca498cb0115fa1ccc57f48cd809a4632415c6fd0fea36da30cc2071b5d0c7638086fb1b7d081e10385fb038a00042aa8563063a1fd42888d7d1b6e186467e918f0dfe358a30cc61900ba13f42f787eb0fee107c3708b24863b158c2fd869d082e000438d837b0e320da42ae8371035636e431086f10dde216c2f092310d220c7414783e1119a352a3fac0010e321c5c8d5929b0da518ce2428d4c8a7b2c343988b0a840f326c2fd841700021c6c1bd87190aba0dc42b1804308ba1a449c6808f00da1c5414b81df0d3a188429e81550fea35643818d3c838b10d40e282070c661d4473047658002159c2aa84ad250a12aa319c6330bf610d400086430c3e1d94942916304a220ac22b86a49057081c0e28e608ecb00042b385550eca2bb4256869709651d961bd856706d2155433984b10d3a098a319c633040e071449c8d908c67081c0e28c9b0882363a103c1c50002010c10392ad1b3a18cc4f08d908c67071400082071b3a010c9568633087236ba319c9e11afd081e0e284350eca18cc10387f183f21d42319c1c50eca081c6a5863300de34bc0358ce51262000431987651d160dc41bd806b00de0a342ae806d06ee09ac0748d09159613046d3861f10561fc2498c1c50c661d940358d8b19be03a46a2476586e218cc035855d00da062c037801f038a1c6c1bd871906ee06ac3b28cdf1a52341c4988d910bf61a742f0828d1a8a1884135832f1b360c2c5c580c714c524c6319806d038a341c0378d2900d6337c000855d06e20ddc415c82b03160cc41818325148a031c57547658c660dc4036806f00021c5c1bb876510560cc41928d2f1a1a0c0c578873115e520ae0e284350aaa158c4f08d63233e1d1c93747658eca1a746d747658c660dc4035855d00da062c03781c500020dec1bb8563051a1d943f886210c3e0cbc29e81550fea35546698d2114ce340a3fac37106ee0cbc2ae818b0fea34046888cc904d6130456547f59056333c66b87f519e520ae4158d231a6e34cc290830704de2e32415ca671ad237243fac52110551fc61b8837b051a33a46a78d3104d605546878d3106e20ddc5618d648ecb18cc00f871b0e3206ac2f085fb1b5d18ce21a80012721081e6be8d8f086e367a0fcc0010ace155494393fd096107160fc8083038a) (ReplayFast.packedGroup 6 0x18c22d8dae80c700b4002800115da1d4401bc6731b6500ce0168005000200cc9fe9287193e03b465f40338066000401680f11aa24a140768cac806700b40008c9f191e4a140778c86805b194c0168103000a194c01684cb1d16187c352402d8066132c0028e8b0c0e0714000871b0e3206ac3f893fd03f200b422d80830c3e32546438ca1090612dc103402d899600143298e8b005a189c34f402d800a132c0fc91a5005a2d743638dc08067194c26580051d16000430383ed0e36159c1be855d0aaa06ac03f80330fe24ff40fc8639234a119c0168ec701da32f46628705195d00ce26580051d1600cc04186290d4500ce00080051d1607142ae85630206187c31086250c7214cc0198c47189a1b840788d5880670dec1b8828f158e2c34078867f1aa900b6002860700a200042aa8563234100ae4668514800b00ac0198083005a01fc2f280048067018c0158083005a00140e2803704aa178c06e8d411a4a016c019883304d2182c6c140dd800a018c0e2802d0056020c01b8255065a1fb441e91771a5d00de01b802b010600b400284cb0eca039c0768ce91ade32f201bc063005a00142658765038a000438d85e301ba34948bb8033107609a48258037090632c45248d6f0b8a336c38986891b0503760e2802d00c6001419687ed107a45dc01580830ca9018e016800509961d9401b80631b02120465f80f11aa235bc0738cea80c700dc015808307de00b400284cb0eca0714000871903564a1430081c90dce198c13a862900c6120465e8cc1195a32a42f3879680c706ac01586010106018c0e58d7e806f00b403f802b010600142658469000a132c3b281c500022c0a016c00509961d9403181c50e360dec38c8369035600b42fd80831ae632547a0803701ba364c131847f02a6365c10382530215054e38d87190c3e178438b851881bb018c0418d730bf600142658765038a000438d87190e2e06ac942868b1966365c24085190bc2188431c8d271b3500de0168063010632547a082391ae617ec00284cb0eca071400081c91492364c65985eb08fe00dc3f788490cba1a4c6cb402d800a132c0318001005a32546c8804301ba32cc941806f1976054a06ec0dd0086001426587650002094494f928282a7001403185051ae5042e25d8cde81bb018c0028d9101ba040e26586a881bb018c6b9800509961d940e28001250a07246598d45216a1fb441e80e119be03742d991091b2d037665d8504805b00b406e87f507de1c6c2b3837d0aba15540d58db31b6e180437e81dc81bb00b400284cb0eca00046dd9285039232f40778d4e805b00b46d78db503561c6438d83ef0c5217843028938805b00140818c9d192618340168c8f01ba141464340dd8002292430280dc805b001433e86530059040e6be81030c0a36bc2b185550a22001423f83e50c1a178c32384cb0eca071438b8db702160fe44bc8c5b0fd61af441b410b89fa33f40a98d04820736bc02180050cfa194c265800103a2466c03181ab0396010c00081d1047215741f781ab0aaa1c6c2b3837d1d8e178c002847f0cba212c08190b510563312016c4cb05321a8a002c00500c600b429e8d90805b042c002c619000a00ac0ac8c9a8057018c6c7400580c6363c01686190056178c0028db50e3618a4344826903b20714697803380b612fa002c02d0c32001434a8db4800b00b430c800106d20dc438b8db5000a1384592402d805a352c30c802d05ce0b74374860d0056326c18e87ed0bde00ac2f18063038a06ac6b186371076412c0198d850c0a09d467f90d11a4900ce0e280331a3e36dc30286328bdf186401682e71a090c7630685e3038a457a173c2dd0dd200ac2f181c500020b9c41e883b0fda412c76a876303b20c746498ca3006e17bc64386f919150c763b187ed0056178c0e28001063a1c4c6928d35006e17bc6548cf50df30944a02431d805619f43f687f70ec6178c0e280010df21fec18e8cd08ff73494667803700ee434c65447f78bc607141bd837104d20a5c6688d25006e00cc6548ded1a3d1be62f18d350df209a4668476380021c6438b8ac28df33614678803700ee434c661431d8e2e1c7c596867f16390b9e871802b038a0b9c3838dcb22ee299c69a42e7a1c618d418e42dd8dd200ac2f18063038a35cc6a28c9505ba0b9c3f6883d22ee34a453390e30ff50b9e0e28001006e32cc1288b33211a366417385ef19f50b76019860d0bc60714000836906ee43e441e87ed006e347c659847904a202dc16e908c8dd3018c6c78159800205620ecc0010aba158c318851b00fa217c18d924c805b186401586350ca60a6496a402b80c600ac6b98d9300024a14659869b1a8a00b464a86010086074c1b483710e2e038466f938d09c249ac498402d8d2e36440e2802d22121a346cb402d80024a1465981c5005900ae0008083005636ec942869b197a353c0758159193900ae1f7871b0e3206ac01586290bc218046d9400588de0012015c02b0d3636ca0acc453272500ae0ec81590df23544374907700551be600086f91b864a145138cc101d6328237cc1c5221220f43f68db30057071400092010dce00ac87f41d980c606ac6c086010397076467f415987de071438d856706fa15742aa81ab039638ec884860104ea3b1c0ac8dc921c61bf46e346e9838a44246aa41cb9a96))) (q (q (ReplayFast.packedGroup 6 0xb5479841db825600d412881ff00120fb430784391de240042f181db1f0207741038fa104020cb2103c1ff00120fb41038fc30d561e8c1ac8ec30072053c793420787da1a5415982ad200609cc47841dd84a210e41f6800903fe04ac77880352002076c7c08435002e090c7e18cdd0d2a0ab47d0900301bb130406e41db841a0cb2095c01f006a09440ff83ed004a035406b83cd055a04ac21c86a1055a0a1438687070e023f848029007068a12d2095c025003e035c128812b0c2a187481282891f5104ae01a902303fe009400f80090256035c1568fd507da3ffc13480d504a207741448fa900d2076c3d187a506b21f0c1038f8700c61d7a103c20d1fda0f541518239048a3aac0c6929283bb0fb47ff90230bd63f5413483cd08f2005c21a800904a207fc81282070836077438a8fa920ea076c3d1818d108e41f48818eaa83bb408c2f58f8700c607743af4207a046191c0fc86831f5221440fb884700c619720fcc61503f104ae173843507da0fbc6c6820709c500d60ff8009002e00943298255006a128c34b80b524e60b9c34d868d0472096c338812b04964a82095c25103fe00241f6812b08720ba2095cfff1faa40947c38f030ebe09bc0da87991f521f0c10082a307aa3fb201ac1ff0ca609541f883f3006a127c095869b0d2e0b9c7558fd50ad6092c0708f028497007c01290d882a73acc2908e4e825700d412883ef07da10e42f4812b0d363f0a095c49f04a210e40a9801f07da009407090d91de100d60ff8251001217642e985cb003e0fb401286970d361a341be8fd51d563ffc81281551fda0f541f1867b04721e847d481f71f0e00d43ca87990eea1f0c07082a31e0609a4069824b0296053c0bd82fb1ec63cc4033812a87c719c41f180a3013e25140cc889287c723fc47c80a1033221fa1bec00904a210e40aa83ed065b1c347f042e98b9617741f6870d0e0e3f84828900485cf0fbc1f689e11b5d095600483ef07da363410b805484a300241f781ff04a23e941008fe5040a094e386900e84a30fbc004825102aa3f92128c3ef04a23e0c0ff800904a60fbc7c183ed1ff20f540a5814f1eb63cac181805705aa1e2419d42539f96085c807814b029e3d6c79590bb209a33ba128c3ef03fe0024108900f041a1c347f241ff801210d400f8017011d048e7e784371f85040e1f783ed10da3e12031cf870486408a02ec2411d59016e02d8ffb0872406202dc43d086e3ffa018d01d086e400a004c3ed07de018c9e084350b96174c32183ed07de018c9e0925d04a639842e9801f002e0fc42ee83f30d2e1a7434882e700120ba4107915d04a20f54018843b00ba3e84800900304da209432387a501d603943e188531d1e3bc415185090472401c0ff86ef1e9616c42b5403187de005c1f68ff91f4a4044809805b0bd609b430b88250c8e1e8c3d280eb01ca211c3e188531d323bdc15186810472501c37b400984a60fb41f7806327821a7417386910d2e09540918203006210ec80890130c8e002438e810302b203ca018c3ed07de018c9e081230406094419682530d3a0b9c01886910d2e095480090030bda090c32381b90f32212432d871d032f0564085412380c600c412983ed07de4f0434e82e70d221a5c0cb843b00ba3e8480081232005065e1f783ed1ff23e94808901300b6090c0cb8824865b0b3412983ed07de018c9e0869d05ce1a4434b833107aa0b5c16a832d0876040c80890130e3a191c004432d8b9617741f690051e4e400436c850d0daa090c9029099074e23e218ed01508764012174c06307de0fb49fc8f8285cf018c1f783ed04eb3f0c21d8fca84a3018c1f783ed1fca10ec7f041238bda090c93d882480c7048c38e83ef07da094c73085cb003e005c01282511c22385c13a86970d3a1a448fc8e231c02389432380091be645743cf8df7260a018c422910301663752004c5eb007a090c32d884d0012126216ec34d11c9048e1298255086a048c27141598e7a1cdc4d8412388f2172c1f7801707e217741f683f3004a384470b82750d2e1a447118e250c2a191c16e82cd02b21b4c27c858b137a048c25982ed016237cc11c803d07fd05661f68e111c4617ac23c83e302b24fb471388751332196435f903c85bb172c2ee86d502b24fb471389990d8a24a213ac3ef07da380a12ac3ed07de39841288253040f0fc41f9820684a70fbc1f682531c22385c21b8e1884a70fbc1f68253087e11147fc425387de0fb47fd843b201509461f783ed24ba3262103c5bb0b7215aa0a9c3ed02a507e6034826d10ae20920eed29d0cb9076619f93ba83a30aa48b441cb89f61f620e4c0c72419071605091c882b3162c36741539afa35e482e410b81e6249a081c5cb0bba1b541f78fe50e12405206ec273122d020e7ee85211e9d018e8258069104900de7e28dfc80671b449f4402d8a26479428a402b86b217b424c400580a200048349238800300ac6cf802d000200146ce82e91ac63a2c381870d1b7218846d7402d8002001430385550ac600b44668515006500b6002802d00674b348cf402d800200146ce836906ee4612015c0051d1600ac31786270c5a00cc01681c5000200dc9438db2806f363c6a588011b6900ae0158b5d00c500ae01b8033000a181c00085550ac61d1c0154037800a46940168001006e2bb2031c033000a) (ReplayFast.packedGroup 6 0x7e15b932a801300240cf83f1021500260cc82b70012067c0ac810a8013007c2e98025026e0f0c3ae819f069a0024142886909c504de1a6819f02160f841ce8158806b057438883c106bd00961a683c5055600d400f802521160d940c990e8802f04dc9064009802e067c08580090e6e25ca00bc3ef003e005c1f683f908c60df415b928287f3067c085864107e31cdc476437d806a1a9a0cbc37b06f900d601a805b021500d639b819713120fe400b802507e21a3c01a847d02ce0284059841a88fb0664451441b832e0fe41f8868b1312135c1f783ed1d2e3a34751843908be25ca01ac98909ae005c012803512ca19c448780b50542028c73743f187fe065c4c483f9002e00940cc88a30166028420d890f056a0e6413082630d520db41f888ec88370fb41fc81971312135c7468ea50cae26c4902858d133a0fdc4b9841b0d521904476441b87de007c00b83ed0d260adc941846287f30fe41ffc7430e6e25921fcc5d90ba61a240ac868d240a16341ce86131e2e0d249bc4197832e137434683ff07f200d21ffd1f905090fe69f383f8832f065c0ac43f9801225b43998972806b00d44d8874112c900d639d803487e7166c2db43f1841e0f821f1c59f0b6d0df6000825e8677418c0c14031854e00c2196d3eb23d10c462db830f900e20c2174cee106490b9e23e85b685bb410496b42a3800244b2144c66f23f109562bd86c520b5074e1d386710e4905b61d391d8821709540b6810b059a3d349bc811b03a505b644d816d12b21ce44d542858cf243220cbc591032d09be8f4881d0a01081e1038fe31c1d09ae3f08d7484ab09544ac873f134909560b681991135092e2c681dd8ce248120b6c2dd02da0adc472416d84d626941ce82551236092c493838d03ba0a1433892050ada09bc0b64285920e095448d822904d626941ce824b124e0e340ad93e707c225fc4d583ad07863afc388934f126909be3be904107c226ac1e381cf118109ae4c7825512360774829877d208203340c988c084ab26ac12a8731134909561e2839d0efe2392128c671232d092e166810a841b0ea40bc42079c0e11042238fde840339ec6e8843b1cf907fe15e83350dca0c3a0eec1dd033225641f983ed03ba338c39f89a501e6172c2ee86d91e9907760ee889b020e172c2ee83ed02160b3408489950daa145a0eec89b020e074c4ca81090215076e2908f6883a70fb41f981b98b1a144a0dbc0bd02fd018e26390a50ef9016e0cd806309c2005c1f883ed004a016c2c284ab250212b202dc0630336016c0cf84e1002e222c01280b3128a028475084cf1295016e031805b0c821ce4476419787e20fb4908412b8422074a091c2a72101016e02d80638012018c0cf893e810716b4299406380121ce44b9405b87de0fb4270845e80af020c7e5403d8b5a14d201ac73312bd00c61e28ec8801300241f681ff04a200d402d82170432048c02b83d507da094401a805b03fe00c4004821900ae00f403185d30bba259437787310e6e257c4ac81038b0e03762d685bc80c707fc00483ed04a200d402d82170432015c018803d0ba61774384900500c64cac3784063873a0e5c3e4403d87da1c0c803403184a210dc01a8063203600240ff83ed00b608147d380690422040c01e85f30432015c10b8123002e1774012868b00620f5441287a10f4608e412083591d42461c0dc80b5203e0b3433787c880c7094401a800903fe0fb402d8205086e3e9c10c80570422040c10b812301ba1e54825882302963d8202bcfe1086e3fa201ac25103fe00241f6803500c60844102821900ae04ac7f08f9f1fde3dec06e80690f2a412c41286911fe104ae02b81ff0012018c108803504a2005c1f68025036e01a430e812b1f123e042f583d50d223e2c13688250c8e1e843d187a50472091442388531cae3354a0380b48257015c1ea8251036e01a40958063006a17741f687030d22065c800902b0be600f441287a10f4608e412083591d5a06e494982cd23f21f220cbc0630ba61a4412881b700ae07fc0048211006a17741f682430f4240c40ed87952096065a0dbc057001207fc03182050422085c01a801f07da00947d08f6d1f56090c06e83d50f321f0c15182690d223eb406b8ed8825707fc0048063043208140958f9f0e123eba095c05703fe00240318219006a0944034812b0f4620940db869120623d147f8412b843208441ac8847002e0fb434881db02563e247c093f10c8e17ac88181f90cb6196472b823908f21bdc2608ece82570d6409581dd20024fec7f741dd86b204ac2f888470486191c06e93ef0cb5076e8018f8b01ba40aa0dbc2510ba617740cbd0cb05f61bc2095d00501ba40b202bc1ff0012018c10c8205042e09447dc8f9900ae1e5482590cb02964df202bc3ed03fe002403182171f8608447ba803d006a3f5c2f582191f72172c2ee875f00ae06dc8c381b904723c647388fdb059a4a4c8fc811b0db50376121875e80c7076c01a812b1e0607747d4825103fe00240318fd50d2a0ab406e902480c7408c1f68fff0b96005c01282010472018c12281d51d560b3405a929309be47e40cb42018c3a1aac3d287c304d606d41518f8707aa08347f641dd87da3ffc0ff80090ba6007c10081fd03ee3fb47ea8f8707aa018c3af87990f361f0c18882a304d21d7417d814f0676)) (q (ReplayFast.packedGroup 6 0x1b8c19a86f90e6e066c4aa46f991ee4cd4443809f1d111b9e01b88f7002a06bc013818d032a0f3432a9335110e2554348809f09b23a8236dc92f0baa06b42ef8913053a1bc42ee46d1a376052c0d6801d0362008c6a18d95115e034c48980c52651178639c896e841b165410643c78e8624ca01bc6d1078e00dc1e283c306c217542ef81b103561bc42f0890b123a0a7436d8349028e0bba36dc1ad069217722f0c3c70692177c01b83c30baa1bc436883c706c206c40d582ef0db61b9a2eec6f90bc217747a345e1861617847c846f99f7a17847a946e7835a1b8c7de85e1028e3d4a36dc037078a1b6c465829d11911b6e8dd83c7035600dc1b081b126411b461e3803707860d840d881ab11a20d1c177814f23750f1e01b83c70da20f1445488a5115608a41c583c3115a0eb415e88c50e22067c0cc88bd10ee056c3c292208da300dc1e283c3078e06b400e81ab00461b44495890b126e247447586e7069a034c062829d1d9a3b4476d83031d820b540a48eba8da300dc1e2801d00460f1c069815d07860eb437c819f03321fc436d81cf057a1c443c593630da11fc600a8023016223cc441829d018a37fa37cc037078a1cdc0cf89188db71cdc49946d18e6e24121eec4dd251500de0cf803707371cf439889a6806f00dc0cf8717048f26b439b89a0817323ac39988e2806f00540d7801d0362008c01b839d0df20dfc02a92690ca61ca405c4037806e06bc00e81b107ba091a01bc6d1006e1b6a123c37f02be4cd4934403787360e5c01b93350b9a177c0d586d50fa6091c3f882430e1239523f8c65303561c2472e42478356091c12287091ee11f4e3e98247048a3de23e9ce5b048639da36dc1af03621fbc1bf428f888645d201bc05520de00dc14786db0dcf06b40d587f28db7232414e88cb03261012147c39b072e0a3c923887b119e239c361886a851f0a3c1ee933e851f0a3c01b839b072e06ac36d80ef1f0a0904368c19f0da11b6e00a8023016208640d681b103560234174819f0296053c36d86e7112e26843e9886a8dcf1364446896b0dce21aa36dc1ad03563e147318e7f1c9a1fc4720428f806e0e6c00a802301620e5c0d681b103560a3c1ee814b029e0ba40cf86db1cb239a47428e510fe2391236dc1ad03561b44120809f1ede3df479d830311091b469208908851f1a5c36840378baa005400e87f522ce0a3c34b849b09ba1d6c01b808f0da30d3499f4037835a06ac10f803711b10a3e3fa839b002a008c058839703560a3c1ee91bb0da2394c735887b119e239c16b886a8da346ec923428f87ba459c1478015003a023c1cd802301620e5c2e685df029e064c91186db002a008c058801d0356035420286d0851f17341cd8015004602c41cb801d0bbe06ac14786d50326053c06986d19e121b443fb8f851e3a3eda3fbd12f01c63c7473547f58736005401180b1072e39d41ee9247035606b410d8fbb1f363ddc0d8814f02960ba478d8f510fe30b54a0047ef802a0074011815f016249a23e9c9250d8626823e1c3c7073a41ba3d6c4110a2512f61cc8015035e06ac01182b5097a4f123d2c67309611e8e6c4894123a6251a3cfc19b113d1e6e0ca88c48f33065445a47978baa0074270875a8f2b1e543cb8f29088a3c8a3cbc43b087e3c923cacde91bce10dc6f54789802a008c8f3877fa60a02d23b2c87d0146223a3b1c4db0b791d7e27085bc8e93005401180b10cf21eb23a3c5871b12137c33791f08e27027c71846fd92c20ccc49b42518552094237cc15f0e2e0ea483746e98baa06b42ef86ef06551b9e49186c312d51b4645580c512211b3e39c89ac8d8f1ce447546bf8b3e16ac2d48c6c8d7b1ce4485428f835a06bc156933f0d160a3a355c1ad036204ec485832507861ce447b468f86c20c92341c7430e7a256a340c333238919ae19993688cc7339c6e993d31bc203ac71a465d814602844f544bf852612fc14646558526397c28446338032003c0594619858247d207cc2a101f1185e09090488c170b0419f82f28af31c3c2bc87d680c7018c6704235846a1992087c595021e05e2300c46d099e1dac403875701ea1224262807f07ea49f22f8c5f7214117be2cf92d68bdb139c2db91110a0117a61d1872684df15ec084826e8bcb188435a84988bc30c1c1818f9c8bbb3d4c1828f3c8bb3022c04380288ba708b483a836104bd172e03b8a588acf192431484988abb0ddc38b836900020bbc36d45558b5a447a0c0c59f030216da29ec04b1f9a1054301872a8013002495d451980124dd2284c0092579141600492b889f700248ac44f9801234aa25fc00924a512ee0048662897300248c444b78012476a09ec0090279047e004811e896b002491544b3801219aa255c0091e91128e00487d2893f00243a4449980121782014c0090051120e3ad85cf08ed11f623e8f070972404a23ec4b709763bda231c071223507ce0f992388257010c095441d808e464220dc611212d0ffe2ae8563005e36f21fcc00923764c5a1f8c625040a4c3a1f7c6210ddd0fb638c931286fb2b5419b8ad686bf171437742ab8012098c12f809314350a161b9836505dd05660288aed22d2437209bc009083a49a2085c7370e86308202dc6ad26910096012805b1d4211fc747405b890612147fd4025a0363ab424090008013016c085800907fd) (q (ReplayFast.packedGroup 6 0x48ae40dd8b0603720d8c1b10bc9122e1cc9322880b160c8e84033874600ca1efc5f720f5090e1b6824287b700048b2412b8bf604aa0cbc369032d0f3e33392588743114c88b4171872205c21c9c7171ebd0a6e3f2829a86270f2418943538bea3462167c353059d0c9e1d3932685fb168496f427987261f72132c3bf04f109461e1930c84870dec27d41af85921ae20d6c2c7025e40d20bac3a702e906ae38b935e82eb19c49e240b5874e0942011c0a10f11005600a801d874e06bc0d5867104ca47e43a44015802a008c00e80b1016a05d4982401d803a090c0d6840485d3054428941ad8e860076121801d092d009e14e80c911ad00769f38717079e0f7c00e839d0f3e0f6c8378557240a1a6c15793571909007600e832707be0f3c12181a1041a05442ef93a0803b0634193801d07be0f3c17481ad06964e84013869d09ae3a820d6c299055a009c26b85d5035a221c48988d70192251a0d6c1ad03621fcc39d889f12562e1c1988d430df9009e2458940803b0f7c1e78299048606b400a801d004e06ac01180f3120a0e8449285db0bba08340a882fd0bbf1a648fc45dd92aa06b40d881a1112e238c2ee8b8706620ccc6a189328bbb06c41d783b112664d7448c45db84860adc47143df829e0f7a2eac8f70e76242a245c73b13090f7e24583cf02aa01fc14c824307be083417485d501f6176c4bd84d9011a259a2edc4d709aa02344b445d585d2090c3b4876d0bb6175449288f32442220a2edc97b111e23f42ba93da8bab1dac3f187690eda090c29f887d0bb6175444b45db835a06c40d088871a864ce444245d5873a1e7c8458877110217362cf89c28a7f0e34670448b879e055403f82990486053c1ef820d10f6238c46e88cf0aea0e3426b86e687bf06c40d590fc879f05e401b83278486238c469873b11d5090e0cd824285b706544574243833e479c3a483270e8e0ba416d85cd002a009c2ef88871242090c36c8125129a04243628e4684870f3c1b382db110e1d243a3894123ce23dc75f8783100e1dac2bf82e90b0e1c5c2ed85d50bbe008c1ef894708ee090c3cb84e10b7224ec2b584ed12c21bbc4a886e10bb9090e26781ab1f0a090c4698e6f19ee0ab448943cf85b6221c3a487471282479c47b8ebf0f06201c2bf82e90b0e426432983de864f479c16d87490b0e1c5c0d881ab0746202484c8727260a194c174832705de0f3c47b8887128215fc75f8783100e0f7e2458946879f0f7c3e143278d76041c0cf8195110e23dc4a687ef128222bc2bf83911ae241bc3c083ad10321e8c8e9905b0b5a262a174c6db0ec90b6e0d681b1079e0d841d182db06621be419383250baa177c37442dba3ce0f3c1d182e907020f443a487ad032a0b6c1eb87df0fc241043b686c7069e05e415687470bc21b6c670816f0f32245429f92d68d8f479c0ca87490fea1b1c15693570e721e6c44f890b123a031438947f5a3ce0ba43a48179248e39aa3d6c3cf06c21eb436347f3876a0ec448e47ad8baa06b42ef81b1068a0c9c19286e982761bba1e7d1e7079e05e437482a111911ba63a491e7079e4c142f086db1ce1178639c889e879f06542c390990d361a6438b83d123ce1c9c3f7906f260a17542e6801d0bbe178436c80dd0b7a15643a687ad0fe6052c37483cf055a1b1a3f9d3a10d8d1eb62e6801502aa054423387ac8bc3161c84c869b0d324c142ea8015003a009c0118809274e1fcc0aa92510eb64f7c2f047f38baa005400e8027036206ac01182ef029e49449d0875b27be23623f7c55f0fde1a6c2de44e989d24c023f8c68d0d360a423e1c1af03560e7412e80368f3f058438b87c28f1317bc06290628f0b480c2de477f8e7e239a37cc339066e247a37ac2650d360972373c6db206e05ba36dc09f24791b46273826e8d9f1a2434f46bd8f161db490e42dd85ba1df2355c7390e7e26b22eec4191d3d14960948524880b1ce44d343f38b224cf216dc3b3075e22b2115cf0d1ed20b6c79c41a3813e05a20bcc1a306960fcc0d18331006e05340bc822b124224bc44382bd26e62534202849792aa1cdc4b04405925e24842ea85df032a22bc0ff89510b5a08f637890b684570054011817901620fcc3a18739113e08ac47a8905075e065411e88a484570a8411541798346066c0a8840502f23d343a1873f134105e62e680150bbe008c36a83a90b2a1dfc0bc440583460fcc01b818d033605442e680150bbe008c490892f12aa22bc0ff8951080a1b5436c83a90b2a47e489190c302f110167a6868287e70d140d143c789a60fca174c2a10d79068e0d681b1035646ec0a7814b080a068c1748d950dd20d8447782ef0d560d843a1873f0e72269c367892b0f3e1e2419c809f1cd50c262d68d888347068c47a83af0e8624140ca819b114a4cd443e823d870e1cfc484874711fa474c48041a385420e140a5814f035a06ac0d19335078e0ebc19b8f471aea34e469d8f711f2239ac18487df047a1f521e3c2a1110a08ae04f8e708347066c1e382a1070a1fbc2ea81ad002a068c2ef81ab00460ebc19b85dd1e263d1c6ba8d391a763dc47c88d3d0dea03f401c83090fbe1f54114822b047a08fc8988e6b1f763ed40bb80b5092e14b2202d1bb011a052c2ea81ab029e4cfc01b85df036223dc49d86d1125e1b6c373840506c20bbc37889611242) (ReplayFast.packedGroup 6 0x26a2389c64b2131199615e833526e509260448249010a00a209ec5b1027a062a2d0c231045e470a08bc4070051043e1d4820d021e045c01444cd8bfa1b62054c4dd01510c461888737062216840b381990e72255a261c1c91319121e2d3898c8623059c4d485a109861d0c243858f135e258c8fc8f4d031e4f9c0ee8653118e261c486815d0b3e15c41f283eb07d2135c0518311232a332c6bd44878e86168426183e507d60fa44d78963133647e47a6856f27ce194c35d898709fe206c40384d7090d0f9e2cd84cd07cd168645081670e6e2262188c57107ca0fa4188820c898706640b384c30e821ccc4b144c38e7e255a1f3c3e707d22754261453d8752165429e820d009e332c20a85ff0b41148e22d900e86230274188848882cf067c3cd81951162148c389857b02b6059c39345238f36067c4b185230f361c4a291c15b0f361f0c3a4819f129e1d944a1858112ba1d7c2d183eb07ce1b843cd85230eaa21c42c183c10e5e19f426f93050cde0d94391869f0cca0b6c31d88d48e931eec3cd87488f87056c2bf819f0ecb1eec3cd89530e220fac1f383e90b461b8440f41678f36059c49e84d112911c9e4a483eb07ce0fa43b280c70b520d6c39347bb833e1e6c4b1879b02ce067c49e8309128613540cf879b0612250c3e18889032222c43dd89488f871e6c38887c30b4e25223e1c57f07ca0fac1f4815b01421e023ddc3c10ec91e6e3cd81670e7225c23cdc1950f351ed69e88a588f371e6c39c88c68f371e6c39c89928f5b16b485b479b89a21e6a3d5c42b14b2171400784108f3f1044202479b87661d923cbc62d05f11e26207840d001e45aa3b2c0c70ec913c62e384768863103c206800f08610716206939d0c061c8a0b3c4e109e2059c3cd84f10f2e059c3cf88c3032222720b3c79709e20fac1f4815b02ce06544618587118e1c440e288b70b7a19e42ac855b0b2e16b445387ab0f6a22ea0e2c78909e207123d1c5870b791e7e2c391528f331b1413747978f121cd43cc879f0f1213c40ca88b7038b1e5c0e2479f89e216148a988c68f331e24278879903221cd446347998f3222823cdc19b10f11e6639a8788891b201c2464797899e22e23c4c19f09e21d7e0ca88b089e313c43af8788838b0f941f493010afe07123b2c3e707d216a43cb475f89e2264c1d985a90ebe13c43b280c724f21e2c3c7876d0eae1e6c4c38d89260a19bc3a3855b07520e8c962809d114224b462c899a8ebf13c41f383e909961d7c4c980c70f2f26cc93c44f18f3e16ac1f383e909e2132c26d8975018e1e5a278c79f0b560f04388815d0f461e644ba92790f1613c40cd857b11211e663d187650b561c440ae83eb07d219e43d6879912061ed62bd914d1ae11eb63d185ab07821c440ae92790f1613c42bd87390e251e8e3b287a30cf2161c2de85ad0ab615640cd819f0f561ce44a747ab880239b4432814f27a248923d1c79f033e1ce44a1479f8b561c443b2815d07d60fa48f3879f018e240c3cc857f229a48723cfc5ab0e220574906878b0f1e13c43ab857f0f321e6e1f383e9099e13123ccc19b11291e5e26288130f2648323c0d19309111d963c0873f0eca1e260cf89628ecb0f042d5870f02ba0fac1f4819f12921c4c2c087648f0326440ae83eb07d216a43c089af0e220f040cd819f0b7222744ae9279070e1e2c8e9876d0fae26042bd85e1132d1e060cd819f113a25741d9838723a626043b1c5850ec51dfe1c391d28ecb15343c992788ebf16a42d589928e93067c4a9472b88e6047a393cf3f0fb51c4e0cd819f11111bf65bb874316ee1cf439b8c3e8dd308b41b182c704be1754024802889e30fa41f587d6815310042c5811b19c600dc89e84f109de0e6c05480150c7211a2178c2f126311aae1528d468937126c9ce45d98ce6048a13cc29d045249843da82788acf08cc0034519807e066c7aa4509904a1eac8814015802a176225ec0150acd0aae00a82aa8977005471944b9802a4a4225bc0150a3112d600a8508872700541c944b3802a12ea251c0150971127e00a84b6827b005409e411f802a047a24cc01509690e6e00a84b285fb005441342db802a128a123c015093d067600a849880530054014417980ca43320bac8390e4d02e623682fc806f0f742b08e6c803b16b43a64015806e067c05c801502f200741cd8246806f02e400a817902ea0b6a00ac015006e1dfc469403791ce02e401b819d09791a0e1d186d885b71c4c39540b98172005435540b98dfa02e415482af11ee251c4b0868312aa1ba48ef877d2082072416d468381720abc00a86828dfb02e400a82af0e5502e605c82b3002a1dfc05c82b3056a234a05cc6fd056e005447380b9033e1bf600a86fd0e571aac4ad46fd802a0a6434186fd1ccd1c4e355873112c11bf637e86ab11ee25840ca8229115e073c3c787bb08f6251a37ec9130e6a247237cc5830ebd1ba60cd8886833b067405c46e7879a06aa2c8c5910e55192635386490d511b6e0e380088087088c021821c854701bc021860505451b1e16392068bcb01ac10b89b68bc3156c2ac8865133e39b22eec5bd02a23b9a2edc57d08da15322eac2a920d916861d493ca8abb17dc2fa8722804f134c01343dd8b160f72292c7190ab909561dc852483e700040f9410982120952193c2b5064d13ee0008c80892f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcaa0d8c3cf0361224e27986f0912318b4998484580da01c48ee44d389a613644228731189506be27981ae911f11bc8e3832a8d8f15442a7884b238e14d209fc13f0d8d06be37581ae90db12ac1554123824621b412f432d911e0314196488f95420324536413d8042004c9aa813c911b4ad4131488b9c323a840758fce91131c643338196910f0ad40b54885832605aa441d18b0a652206153822d07324784091487f8a823e4c29c482b94a21ccc52745458d4e192434442e78b3e0b9c2f7432d818e2eca137c6790df905ae0b5867910f905ae137874310fa19c40b6880923f215b408584d70e6e285c6198c2b0b3616dc416882f0eda20140b5426f8e8621f4415867123f2074c35d816d0b1a1cdc50b8c33179609bc2a2832c90fb16d437e432d8aea0cb243dc4a303a121e60b58c2a90eb2fa45f283f717c5125e24b8875150d125e06380c914c90746154822d073e074412f92c90d4218cc0e3849690ef15448fd47e9873e490a1d7c62d0c42119a1aac4ed0a6601ec85b41cb876a0ebc540416b8aea056c2cd8ce1014211b40b5835503961fa2389c29f17010e4e389839290eb03145cb487198662f2c8f48a168f2f04d42d890930f2e14d2373c22d0dcd21b60248f5487130e241c38a3c90d71abc2994837906e02ac0144869869646b2432c46708c217e420a485f9d52387c06f8f0090af06f4159903e90a72ec40638a6a90a342145e486c1178921361d2815f06fe4bbc11686888cef19dc891484b8aa245b2424c651033919de8f290908ccf19dc333819c906f20dc01441df8dda1bac0ef43bb876a0efc1dd484589b2134c626483f89a6135c62b48399b3a45bc2884837895644ca35cc4d909a6135c6204041808208322eac4f30d7104c609c8130821f19c42ea4007800e043a419c2c7035520c623b85d70b9e1bc212ec22d05520972415c4d309ae305a411c737138904c609880288feb1cdc39e8aae8ee70ad43aac3c323991d063a08737164d1d063af801703ba163415a867107ce19e43fa839d26561dcc1b6825f037a1d5439b8c5f09ae1d042db859d18e230043328bda903f0ee43bfc38d23a51d5639b8a368e8320bc3b6853f0e6e2f6a1f3c199002d0f7606c8662868f0f641a391ae814b3a847e780e11df9005e3af83dd23ce005c33784df05124c141c083a310460f9c3a390c5013a100440f80a50eaa1d0415087390efd1d063a08b3b16ea1e2c3b68c58903f2d4c5088a8b184a30b461c87e5a45a07223cdc1e1068a4d221f3c75f07ba161c00b866f0e46137c8f38747218a012c30184130d921e6c14c83e709461a923cdc75f07ba005c3a38d890b2e0274411879b014a1ce440f475593ca1f949758754903f31a45548c4f018e4b8a3cdca8b184a30e460780c707824b8a3bfc83116f1005e3af83dd23ce207c411879b002e0a840528b6713ca296c3bf8b6e802f2a2c61280c7002d1e6e411875f07ba479c40f879b1066029439c882a9067306c5458c250eca30e2418ca3717b62094638401798362d4c5088a8b002e30e2415cc5f18d22aa45bc80a3099e4c22413c0c70675209619c8d7126e61db41ab8c96904706541ee481f83360f7240dc4e52329206619c8d748e570ce41eb43dd87ba30d439c8c7a87bb1d0c1ee4497892e0a421eec737187100de95383dd006e4f4439540ada0ce02d430283a70cde1754024822d02c202b41e6916f0356354c35884a310030f3c0ce47fb8f5e0e0c1d8822905a64d8a3fbc0fd001b04b43bc800c8feb15d42b88a228fe730e43718bea87cf0f9c3f947db8fb62de23f9cb31053e2d4a3afc7f3033e1d7c61b873918f905be1c6816e8fe71d7c3eecc790e6e31f2011c4d700451d7e3ee819f0ebd1e963198f4a8ebf1f743d2875f0e6a06546c484df014a066c3f98a368ebf1cd462f819b146e4c043be9041032a02943af47a598721fd42c28195151630946c484df0782156c0cd927914221e2c3b691df1a2e2d4c04e87a48feb065454583c11836066c508839523a630923f9c75f0f161db468b91df013a2de43f7c67325e5092631f82ad049248d23f2c33913f11f8e153834911651f7639e873118f51f6e3718b448faf281451b47c3a5ae1eee86792208f371e6c05180a113c91e6e5b3809f14451d9626780c7090d1d063a08a5a8ebf2aa493c8c6888671c642194755937e49e451540a5876a0ecc554400d814a00322e1c0a50b851d3e052874e8993029426447498dc62fe23a0cb7903922dba393c3631b29195623584b0815b0f340b08673073e08b4154919903a234fc0cb80ad0946415432a46e9a072345a261d20d091b37bc07a4487a0c648321f5c6d71fb50fa626b85b687cf0a8456243e589661ba21f1c59503b90c4635d910482cf180c20640a582ce1cdc052867d091a121c188857527ce261c1f38992814b121c24693e70622059c2ba83e507d61cdc4c380a50c26481435d858d1336130c27f82b50326205c35288c7105e132c1f140a58622059c2ba83e507d2194c33880a489870c440b3857507ca0fac4c3899b121a13fc40e8ebe891b059c39b873d135d121e0b3874302ce1cdc4b140a5921a029475f848d0f05059e0b3848712ae1ce44d4448782ce0c4424385810afe268c9f3897c890f059c1f483eb13521c44188815b090e15343c98193098622fa243c167090e) (ReplayFast.packedGroup 6 0x66400d87728adf15bc0c0812911e623da3e1c7c3145123de00d819911eb1bfc39b87c38b3e1f0c5b648f3803606649f3859f06021f0c456462b8e6e18aa39ec73d0e6e31da2f3c7370bcd15be0c0812910f215ba3b9ca61138a009c550456f803615bc9f387f48adf295c0cc89bb004e2a5a0c0c0170ade0604094810b00361734457456f8e8621e426cc7371521095626c82e6830346f443e412982521cdc5c2412990f20a9c478874103320e5c40493e70f3615bc2cf873713ea135c2db882f0eda3afc59a877309422e441dc812904aa060426b8ba691e31cdc53642a78e860a9a2b7c5750ade27c2477c33f02761bb419586310a7121e643c874303260a9a408c811244123b62e88dda90f321e43a1819311c923ae39b8b4091d31cdc4ff48e78142027c59c48e58e6e2f2a021c21d00864dba471c63d257d1fce37087f290f31d0c0c988e30aea16d439b88e5003648a437e8679246e042c61984d70b6e20b4417876d100a21e2472c8e3115e009c0f348e38326063445c48e18dca2fea46fc6e5180d237626c85b691b70cdc5de48d98fb61b945a448d798be1b945fb422f845e44ca46ac65325e5234e1b18f5c91a3004c0078144919f4f7470c48cd809e1042465d2b127ad0ba60a8935305d1232630f86428c8b191450948c786da0dcc1a28324918716340b647fb8b1a1c8c35286cd0d92128a3ecc8c10eb51a3e1b1868e858f0b1c08991e28cab2bf493a8c10821315ec08e810909ce027440a86550fb108ee1c587c704761d2a257cae1057a2bba205c4af0962102c23980288a871db49ed81690a861fea40ec33915c101361d4859523fa013225fc36b06e60b1425f47d18fa2033208ecc59103a0422088c111023a00a23dfd04123ed1e6627387988af3139c2bc4265a3721efc13243c58b0614521a3c6cb09310c4e461842a832f126484c4123845a0f1415a83990e2e0f8c0ee8671021e074c78b85570246065c9a18bff06260d1a462c4110022003c24148c38b962302419c22d079220ca460c629117f11bc148424f849e0a1245ec09f168522ee39b8a9a8fa3410c6a443d987b22832180c7d10e660c0245cc737142d17b639b85ec86a30d4467048b786e60d9417942cf859e4d8a45ac3f508c122ce39b8a6083c70ab434381e2915f1cdc3a18b58915b1cdc4f1488983c20882443c3c91de906de09381b6910b028c4ee45d98d0e176209bc001026d22063a18a90879f0f3c50b48378e8630aa3f1c743142d1f4639b8a3c8f371cdc5d547418e7a1cdc5dd46ff8e6e28a2355c73716d918ae39e8c068bdb1cf45f0459d814626d22cdc59b0b3a2a822f3c73d18dd176e51780cd1389176631c86a68a471c3c2ed410d8076043223ac59908e9060e15b818289a70f243cd42a3889e148a0fbc1f70545072e1d981ca821f0e9c08744a180361d02248c22d0d550a6e1c2829a851f179c14744758ade17b21fcc5750b6d0f7e1d883b5076629b21eccebf169d0f3e75f8b5885970fdc77742b181460a7467b42a78e6e2e7a11bd3cf173d079e39b8c2a83ab11d411b404d83aa0134024820c808300fc0204137845a04da0c1c08d0c82079a0b5cefb204d01e6375934880631d446d0825e803705ac0c182b10062176400d81931e9601dc1654031856205ac0c182a7114e22141e7848b078a0a9c11683990fa200c434380790eaa146c29c83ff21d64a62165c48b029a0e6415387550fc60f14116853907fe07ac165401b89160f14153822d07321f44018862b00f222243f18755176a146c29c801b05970b2c98d837e879f066496087a50fc62202158c16b07324cbc0c142318e6e27d20c1c183046219e444941bf9dc6039c7004183846205ac15881830ce64cca0c1c16b07320ac499582310cf2064c1a6819901b20f841b5836d06de0dc41d681bf07b219cc68a932510ae027405584d302621bfc1e788af0d421244250849d07f213cc2b585970fea22b419d8183208220b441b8ec507be3c2c38192c6906f4e8c2db46ff8326134c1a6874f269a4d4445686ff0d22079c9d585388dff225c78086ff1dfd0f660a5814f010a0f62228c14b029e0f6690388368463221c0b5823107321d541ec88b31126077433881d3254a15442a786a50c72114445a48b38b6a138c352867111250f660b5819301b20d34459864107b122ce118816b110e064c0cc85b5107e138c35286710ae622cc3fa48b5a66214ca459c7370e7a0b9c5dd48b1814205ba457c6a504b6198a456c737065922ae18b922e91271cdc39e8b2c8d73224c29c4231846205ac0c980d885c718fc0ce423182d60e64443875505c6187c345874f0d121a44118826304be012435c88ab13a24c7a455c83f26151ae632082110d724c2a171c16b03260b8c1ecc737065a3f1a171c16b110e0e643aa88a70e9e0f649a6834907321d540cc814d0a7218a434484b304624bbc9a28262832f065c1cc82e307c122a697381d28e9f41c431390be8187030c05f874e8e4b4264392858d244d0f9616b8f1e83cf0d34111413783ce0f9409b837e82470a9c11683990245229e02a925b0ca649da1f2c2c903d20f92452c6c51549228e0648a4a837313b40dc48a18bea4aaa211c4230c4214e244fc373020a12aa41fc737107d227627984a49137172483948998e6e2eca44bcee91f6e039470548958dda)) (q (ReplayFast.packedGroup 6 0x48e00d819b0332309a085c22d079210cc25182a9045a0f24219892503d204dc259825e8047147c262401f90a603240628a9e8037007c3a1801a803f0634085401b84aa0c0400f810b0246006c01188ae8247074c338816105520b92011c01b04aa0c0440491bd277e008a085c7430215007e3a1801f10f2042e085801b09b1042e09184d70036007c2da86fd054e46f4085412384aa0c048de801b003e042c2b88123115e074c338816d0cea1b2c8fc855705ce21ec094412384aa048c8fc8653060246f400d810b014605c2180c01b003e0a9e3a188e484ab006c43e4231818e373c300878e824743c400dc23127ce048c12a801f121621e41a481990036166445d84d710460fe44598327037a245212ac123003e064c48b412384624f9c091880912160664510801f025220fc173412384624f9c00f8255024605b4094856d05ce135c39b8bd084ab066412a8231073a007c47492210efa41042f78129265e248212ac01f11d508c600f823104aa242c43c87f484ab095400f8231072e0d2478b81290bde4104416801b115a066418085750b624824434889284ab007c118839706923c5c094801b0f7606641804231803e17b2013cb991699007e00f8027046222bc25081d30ce205b435d91f90b1a1d0c12a4231803e08c408580a3004e0a9c8fc8653003e05c60b88571223a0c3c1e342a7803e08c408585710045079e156858d0ff61c8c27186cd0d92190424f4023804648843b6882f03cd08c600f80270512008c910876d105e15d40f3c3c702e106066e792ff17dd007e00f802702464f9c0cc8833069a064c41f859b03020fe42b7418b818e12346e740278b6a1bf40cc802710fa007c1cc82a90942064c3aa86bc804f21f41808193003e0abc45687f50bce15d490e877d2082167c0638dcf02fe18ac093875506861c9c449401f803e0a9c01384a10b3208c439d838307620a7c0f381d30ce205b433c86bb23f2153c2b6858d066628d43288a2909ce0b9c23a85b7138a041c4178835102e1f9c27f81dd07ae0fdc4ed8a07066228741e58133011a4e2c0c54333853e1b4462e84d7014205bc0648c668463009c2508599003e079c0e9867102da19e435d91f90ada163411883330da2282c1f4882d214a46e45064333941e306429f877d214a46e461142558e6e08c650b86d11865079e00f887c83bb0ccc4914027803e0a9c00f88af0b6a1bf401382890216173439b818d1101009e00f88af0046009c0b8c8370e76079a011c8b90e761f8a00fc199003e08c400f8023056e064c4788573073a0d341f083ad04aa1e6c3bf88988047247c00fc57304aa07742b9802304aa06641ce801f056e0d340c983e1075a02dc0b886ff0daa0a742e680a31cd60cd448e41718aea05c4355853f0efa41042f788b282e30a74114809f1cd632ac0b840238ae6095401181dd849607741f181d30ada1aec250859903261ccc26b93eb0a7e0b9c41147338dfe1b4439b8c5c8047066412a8193122a17bc011878b053a1db40c0853f15710eee1dd87d68047008c0c046d58e6e27aa011c02311e915ce3a0819903261ccc2b983990942007c35ec7f503fe18aa2b9c2550ae61b543fa83010d7a17ba399c19304aa066441585ef0f161db439e873313b214fc58a473d8bde1e2c3b68573122622c458b46d592360b342f7878b0eda1cf439986d516d51cf62f7878b0eda4f543e14255833209522d8c59911b909569f383010e8209540c987f484ab17bc3c5876d23d21cf42ba82cd0bde1e2c3b685b104aa48220b7d03902dd091645e8244924b0aa483a48e38b8a137447149238706415a490c73715c9247e39b8ad2923b1cdc540491b94c21ccc52f491986c6499a48bc73714f1245639b8a509227276c39989d8916b1b843728bee87771b843728a06876f0eec5cf83b717dd162e20b88b48817162c20549118792448211bd3cd046d0e4e2ad83928bbb160c2ee42c787660b1a419c39d1e2d048e9f381228dcf058c419416182c21b9a117c1291705006e166801a815702ac1174825870e209247dc3a726950e4e2a9839282eb1c640ba46d593d214fc59f45b188024f240b78107013a1b548df85fd0b611b568df8e6d09de1b52442c42f0a71077e0ef832a848b2214500405d80ba4dfc12288fa80bb3e2402e8fd6921f3e847ff90bb1eb107be03a81ee8173031c05c488982a208323b0c34511111b761b08760877b41ec88242c787820ef45cf412f825e0b1a0c2c2bd066a0612080c12502c604021ecc3d9182d16c697a89bc8b2313b42d881350a6a42dc31681610e2e151c23882db1c5a3b143cb84a50dba0d842c8465189ae28a2121c2430ca1243602592f28f771eec968490b872e0d2478b490985422aea483c2a1138d16762ce938f14ad07be28d81ef0c4a119a47fc51b11fe07ba2cdc59f0b3524169d986429207273419b89ce879f0f3c61048bd814222f2480c51b198d23fe317853890231b8457943f990220fe247ec43f201d23e67148df10a42385a0dfce09037e4c2a47bc55123d923ce7b085212015236637088d88ee7401c2908f588d731ae429a456f8e6e2b020c0c73713b5006e250801b030204a443c875f03324f9c9ec856f25ae1e2c3b6877324421cdc5bc477393ca1734511456f8e6e2aa200dc1810ade21e4094801b0ae2135c173401b8e6e) (ReplayFast.packedGroup 6 0x6c63a462b80362a4a2f7c01b138117b600d8a988bcf006c53a45df803630ea2eac01b1839173600d8c108b6f006c59e45b580362f1a2d8c01b17b9167e00d8bde8b37006c5a3459980362dea2cbc01b14b9165600d8b708aeb006c5b4457380362d522b8c01b15c115be00d8ace8adb006c55e455780362bba2a5c01b165114f600d89e68a3f006c50944ff803628ea273c01b1431136600d8a2489af006c4fd44d380362c8225bc01b13ad128600d8b12891b006c63544338036309a1fcc01b16350f1e00d8bae8753006c5cd439780362a721a4c01b15550cce00d8c508653006c61e431d80362ab2173c01b18c50b2e00d8c7e8577006c5dc42a780362df2144c01b18a5097e00d8c488403006c62141e580362e820d1c01b16bd04761c881a280b728540508c1e80930f2415280490f7a08b49a380b3094610cc02d82590d1607841a2821c80b70d1402d40798dae175202dc491268e0a94024822d20be02cc25183c91aa608c4164884d0f7a10cc1cc826125860b240f083c9041e1a44320821100b601e481a91b70ea21d7c0f286fd27ea01545048bc1181a33b408e40558e7201520f2c6fd27ea051c3ca81e510a20a9c16c84c7040203bc0758e0a816719b49ad404983be01241b1849126ba1e9202ac73f18a901262488093054a08b402a825f009202ca02ac6530cda015408542878c661f02118c7190e36067210fc21f138e028c4e9421f813e028455c420d86c23e3a103c2b310ae4bc482f416b82d629cc3608a7683cb0c74713416b8d862292026c04d02d505d60cd8006809b1aec4108efb2051001e37e801b009a001c0a6888902ea19048bc4175a3f23d341d4859503be029c1f390e12246489c8d18247051214e494f875a809b1bf40038155029a0cc40c681df014e0f9c02688891e9a47e40f291230d9243840ba90bd093105d6641869b093214e40ba862f043d07967a6800711120ea42ca814d03be029c1f392272346091c29c81e50eb60a2494f41e5803616547a692270752468c12380a707ce001c0a691f90bfa1b6427985370b2e222404e81df066206341448175068a079410382a11461081e00d8c2f151a2fb460e8c270aee08c20f2c01b05760e3c9bb83d70fbe4104103417580360b3c1c7937702be0f5c3ef90410e724bdc1f44173893a46a20afc01b255d046e467811b203211147ff411b88924f1a020c01b178e1b1461740078dfa006c05383e71e9a47e42fe815f177e0c3c09d8289000e055c020808d0cee1232003c01b23f2057c32f80a707ce2efc09d830f1e9a17f41d48595031a05cc08d92270db2091c35884d3243e0cac19481e506da0364003415f9e9a47e42fe80a707ce057c0a5814f041a05d424690e12245081e39c801b07f105d60af808d0941057e7a691f90bfa077c02683a90b2a063405383e702be0a2425b84d7028e08348709123244e1b6410386970bbe190c165821b06660d241738283050e05d2103cf4d014e0f9c8fc820d21c2448c91384d7040e1a6c1e3420783be013405383e7044a0c041cb820689af47e432f82891e9a17f40ef804d0752165405383e702ae046c89b9227048e14e423784e3078e177c9f043c7878e0cca25bc4b70c821282263cdf91f6e03b473544b7a3f2197c14483a9014e0f9c263869b217a11a425b853c898f077c026822509430b3c39c83e2891b489c36c86ad223214e223ac01b0a950fe6556818118d90fa600d8a4c87c7006c59543c7919e3fb42238fe0874b0be445f439782721d6a1c7c01b26cd0d266fc8fb3088a3eda199c01b064e3042165c653013a3e5419982cb00360ce499b433385961ce400d8bb916fa32246a4432780361ce4629430f8036207457e430180362c22165c01b185e2e6c5468c11183a031426a82ca85cf225c07480f11bb9077e0cc81de85cb0b9459186c315bd0b9636086c515c50b3e00d8afc8577006c60e8a8d184e1d9461e4295a47606720efc19b260e1bf2079c295068a079430281de814f006c053819b01e50a9e39f82a683831cd458f40a78336029a0c2c7072051048e09187310e722bfa091cb2d0e7e2c02087c0c70309029e00d80a703324cdc5e340a78332029a05cc57d0f161e3c8238757071e4b4c26340a7814e02d638e86fc814f063405380b501721ce415d40b98e72006c0918a8d00360f0461392790f1e1d5c1448c1d0172195205ac01b1751029e0c6801b014e30f45568b7d06724ddc97c40a78036048c0af83a5045a31fc5568f4d0ce20aa405a810f03fe2ffc0e080a70216301215dc01b17da07fc54641238336048a153c73917c1048e00d8123054e03cc11742a7831a0a9a158c01b266d0a9e0cc82a70246058400d9256854f048c1588161054d0ac6091816100362cf453a8bdd25a20a243c78bcf0ed60ac45ea42a780364c1c5ee4161803603ca091c18d02461cfc0cd819902c1095600d82ba82c3006c98a81238336058409181e980361ce45dc4161833605820b8c29f07624a5c96841618036048c1d8838302e22aac14f816082e3048c00d83b102e24c1c1448a5d153247e4051865324261ebc3f0881882e30a7c1d8838302c34b4482087df0e5504de3d782ce8247066400d81370512048a094c01b18d9048e0918199003604a409bc19b187504a600d819b151a30745cd80cd0f1e4c1c3b582b116a9))) (q (q (ReplayFast.packedGroup 6 0x15541aa911484e309c45f1819f0d8109c639c8bf284cb104471c840e84ab413c30182fd01b611c4208424b873a1d520d9c19907320ad43aa8193036508fe0d98235806a1c740c986fc836706cc0f384fe836706cc113c1e7063906ce0d986ab03cf1cc401a41b38e6e0c340b080350e1e1c741ca873110861bf415e86c3110249e48e9878b05ce1db43e3874b23be0b7c11382a703660c3a0eec4b70ae20fe43bf84a083070fa406383f8817701dc8a740ad8e620aea03cc13b0dd60b2485b8078806b00d405680bb02c204d41d3867103be060c15a824b0c2623ec1b683e10d760cc425b8571095e0b842694183806a02b405d8161026a077c0e9818305321c9c11688fa83a7074c2da838709ad074e1c1838d0a3d060e05680bb02c204d40ef8182839b099419441838e7a15c42ab84a1096e0b3c40c8ce0826b05842b684a1076a066425b85570ae2064c1f483b90efe0fe205dc03527ce1e5401a80ad01764f9c0d040bba7ce05840ba80bb026a0fcc35d84b70ae2134c3358556826b02ec9f381610e7a05d43378591069e1ccc12a86f3205e35b46b5867902be09c40e683d71efe1f7c0e9823f095e1f5205dd3e7059d02b601a818303ba05840f380ad055a063433793e703a60ac400d83f30d760b3405d81350d921b3424f84a3046a0b8a09ac6f303a6208c1508fdc81774f9c0c681e7079a02b40e982b100360fcc35d82cd260a0d9404f82ad026e164405d92ed01a2208c1508fbd1cf204d40aa907d0ea619040a042cd826e09542c882cd1ae20b84411876d06ae09aa166c79b0ce909c61c7851f071a16d209ac1350b224bb429c41e7831a19e49f3816108ea04dc1d882b10036056c1c681e707ae1f8439c823b8576150c15341e7876211d435e843306520ea44498573057a19fc38887c483bb00d40c193e704dd074e2b98739054d03261e380c90e31060e0b08183039f06640ba4183806a073c0b081a1073a0d3415b883307c20db40ee824b0ce2098c0e986330e4a468c3ae868903064b720eec1a1056e0d3405b84d901b2079c7178e6b078e0774064c0c9072d079e06c81e7045e0f1c718422f8b2e0a7438c41e783ba0a742cd83350b6d07763658335045d073e01a8193039e0b340ba81dd0baa10cc43d851f014214fc3be8783214a201c9968653065246e40f383a883bb08ec44b81dd05421ce427f82a70cca19c40f386508477225c0ee829f03d107760ee87390fc21db441541cf832605841584035806a073c2ef41d789ba02343e541cf8e720b2a01ac54b0d620d3415b8193069205741dc819902c21b442d8838d0cca0af419a81ff0caa1f74276803509161664165882f013e1b8c2d581d70eda073c67081691f7a1b54083889b0779075e43787cd03ad073e0b085b1071a1db43e3874b047633848b9810706221b5201ac1610b620cd415e83490dfe0b2c1dc86e30b56073c01a878d0f221f3c43982709133083414648978e721aaa449c43301920ea20afc15f059d136641884d90ae90f1e06280c7078d0ac615885b48a87056c1c1809f0a8522261a08d9491031cc4094453f82c214fc2da487d855241e243dc1611045122623684cf0911204646091188feb4e7c3fa88111c2d21e637088de8fb723643ed48698d8a28ca1afc5c906bd214e4769100909b1cc418e48438e62167a1dac175026e0b3c25b82a1170e0ed41f144d98146027c26c47bd84721ef241fc1fb27691e7e17f879e906f307c3988c20904b20c441240279062009c04f8a0a904b1ce45e8823718ba2db44128a2885ff10140279048838f3a6480884851ff106a617f81c703510efe3988a1480ab0154609873118290b8e31d82e287630ec41d483bf06510ec61da83b1057520d6117829f0b6920c605080a30a7920be388870f059520b61c382bb0b3e194414f83b1268120ae27f930105cd208e2da851f0d7a199432f4821808a210a40ec745081e01140ab4819a0c2248a40bc4b701421282408c43d1c411fd622488fc8fe73e947d885211e851d068d282f70bfe1d023f3c6e5102101ee86b807b2449168619f925e86f30de42d045e98b0e17a23f1c04b1a351f5e7d0900304e63bc213ac2751c011f0e7008fcb08823f523e0c7f3116a30e23a4c6e10e9115be29588310ad507c60f892fe8a7b14f44ef873913d514f60cf853c855f0abc15b856e8f7b197404f8a288f77137c354437786ee0004177479b8dc61942395c56f01920fe2187c399056a4c0a003c007034104de09b8161061e0ce42cf430f8e7204de09b8161061d04de09b824982c21caa09bc331026e09bc067c3c903c20ab4099935d259e231c16480cf23fe0924251426f8f2a068209bc3290f2a05842da851f075204dc19485b5071a10cc06485a70cfe018c13785d4826f0ea41df851f02b61c442b98475013e08a409b87b908f711ec219479582c205d23a1c5f90bfe1aa23a0c04f082916562a5873107c5033606685948c8b116c022841284cf18c4133401b80361912257c01b095d1cf600d936a8e77006c5ec430d80360c3239bc01b26c91cce00d933a8e57006c5df47278036436a38dc01b25c11c6600d8a688dff006c5db46d580363182368c01b14711b2e00d8b8e8d83006c5f846bd80362fb2358c01b18051aae00d8c048cef006c551467580362ff232fc01b185d195600d8c728ca3) (ReplayFast.packedGroup 6 0x405480f8377200900b62c1802c886f4e2489f834e817716b405d91dc886b1dcc7fc441f886a18da1fec43507f90fee21a83fa883310d420f4055888e01521fbc4d500a90f462688054879b111402a43b7888601521ccc44100a90e4e21f805486ff10f402a437b887601521bcc43900a90dde21b8054861f112402a40f3827203ca0c0c1c903010086010900e850719741e6421384260c3a0d4c39f035109d61bd837884b315a41c940b3856602ca12ad3e3076d09261b4837683eb17e432241098bd20582054c15b021100de054803683e708c425c4191846214120c4c7311855061e39c873f18c9045608f81150e721cfc5dd411f8e721cfc63741158e7204543e8873f155d045639f8b7e822744d48c1811a81af17e446640bb8b0616b43d684ed209218b4289875b001e0952057c05504ea07ec3e14099a16e13b44414097a1321a0c391407d802e48143af40219ec6148481440098012228c5204009818a031c565400580020144834846f089600140fa86070c62118c0f9807d0012198c0108415012e077c06b8541025e00a404c80bb015e217408940bb80a20084303841520d218c4231846f089607cc00480bb0cc5044e2b5818901b1035e834863100fa02ec05781570226047c25a80990a16007406b40af828e061c057858301af06cc0d040af8a2a469c05740bb89da442a04bc0210c0e014420a800120d218c4231846f089600140f980090cc601f476e923302c2061c00e8097015f2d8406d40978c2e442a010c46f089600842c980af012e0582057c1cf0043181c028846f0896008476e81611ee6025e00e85bc80430004028906908de10043188463089600140fa81f300120a2433181bd0176008404b8099024a02bc47b866704b21adc1bf93ab06ae04da057c44b0cc618c403e80af01ae14bc0ab40d7894a15ac155858507324e2c0d040bb8c62118c225866300fa035406b81e1049102be225910b0cc5002602890690c6201f4303800107a2024c01483f700124aa405784a70c9e1d32057c4f509ee02ec400400980a20f441fb8495095201f404980290c62181c05781151dba00248bf8161240e04140c880bb09ee0a0c42443f78dee077c7aa401d8c6201f400e43d180a241a40f9863108c611bc22581be8513131c14493a882ef05dc05b43cd8f7a2db21dec73918ad0c76473831c871f1ce4560438395720a8457b433389da43dc2b5411b823611a402a43278b0e058216fc0010ea2467c2478546857b106402a40ad815a1bfa15dc89d073509260ca819304910a2607880eb1cfd08d60ca8234816b02d401a415982b209820f8cb1f0e722be20f2c4670fea01520d1c2cf019f0d140674169a7860152083c3f700a9028e0cc853c80ab01540518c1500aa028c0838bc105761aec2e682891012304c60582df1b1215640909104820f028c02a85cd064e304c08385af1816169c15d86bb00aa028c2e682890b061c440d182bd02b636242de8723181233b42658653238215fc236881a820f028c02a8c0b014601540d182bd064e304c15d86bb05122a0c0f28c0920ce2d2c04f838d0b9a07c43c5876d02d2041c88285591b110c9e15d86bb0512028c02a85cd03460af460582df1b1215642d7910503e2041c8ea42df8b4e068c15e858105761aec02a80a30b9a0a242c1871102b63024676931d08da1e0c3c3854d100e13948f9848885770aec02a80a305120b7c6098a8303ca30242e681a3057a19e45a58c0b0722027c0f8878b0eda05a40838af50372303c37084eb17260ab4180c4df0cde1fea0dcc5ad09da037476b81b885bf0b7c0d182bd0b020e5405180550b9a302c6c484df0b5e07c43c5876d208e345c390809d11a90b7e0518055034633b415e85cd1816345c3be9041032a07c2144c0a300aa1734144819515050aee02a80a3032a1732144c0a300aa05ec144878b03e2302a144c0a300aa30340d182bd0af617343b6921d05bd09c633984df2189097e2d6907105750806050932c8147067c0d182bd0146027c1c8825f0f161db468b8ce106664f9c100425f833e0a240cf819304be18aa0ffc3b923a5068e0cc81a283e301540e48a82834701540cd85cc814706cc0d140558e720c046228271076601540f884cb189a0a84051930883e31ce40f88c5503fe040c1934301864e1ce418481fe83e31ce40ff83270b5a09c402a8d89189a31142be8657014607c2138c739064e065454a4055864e0f4413891e700a909c639c8b62830b09c437d818484e3409c380903283cb09c40f282df8e7201548f38b4a84e307940d188c304e107962d582df0f160e0c39c92d70b9a0794180827703cd0e0e39c819b057a0e441e0819f23a6302a16fc76d1d7e0af416f87390332173216fc76d1d7e0b7a138c7310665097e0e4825e83ff0a240ca8c4f071e305454a8383057a0ef41e6827103fe11c21e6c38f182a2a546278383057a0ef45868345079a0ce4238cbcd237a01521e6cc15070e0ecc144817117460ab41e690410fbe35d402a91e716c50f3690b92d924950ef61c383b3188a474c626438f833e0a221c1c19b05110db62068413121a36221abc55122850cd62d68784863b20c44fb4311893245420eec71b03ba0fa2187c36106c607f475c430d91964a3a16fc19b05790b361d983370f7e491215ec4e7033e282439c8a1c8577)) (q (ReplayFast.packedGroup 6 0x7a40e0838c82b30564074806300da00c40438f4b02aa1aec784415980c601b401880871e96055435d80a3036e0a640a78f9708b6145c17288b705ea458c12b82f306d64c440048efc80db018c05181b7033600c4270829900da1d1c0e28159147e07fc57c89cf15fe2ad4959818083ff0a845608735157d05663398159210d0716051806305322ac406c86730cc602ac843826111ee021c0a5814f002a367436d810480db018c05181b7033601b40e581c1147e29448f3834c83830a8407a89db0a7a479c1ca40f581ea0e0c58b91e703fd03d61c391d3163e24248f384c680db028c03181b7033600c427081e915f22bdc4e782b523ce133c05084b90de63aa2018c06d01d203bc07a803100c6419471b406d81ea01b401880630532419405240f580da00c414c80e1111503ce17c866281c303c40778dd480db070403180a3036e066c018806d01ea137c0e286910d2e097412f80e101e63f9c9058e171c2237dc7128e2300d21422131c3d50f4103ce14c851b22fa0a446f28ddf1bb209b4079425f9baa09760758fe71d1e45f412f41c580da098c12e81c484c701b4131851b0532496c7f38c9b1bee16e42dd91b700ee0be42e58e2516c218b42b58e290a521cb46f8830b15e5098e0e28e1106f2385a12fc37b1d31097607580551d1d071675580eb1c4107060319065014606dc0cd803100da0a6426f81c11562097c40883f1043e08ba0e0c0a309be018c83281b7033600c403680f523ce070434681c504ba134a0e2c69720ca4e4c38a87f1001209a20e0c0a323ce018c8328155053209849c9871509a200240a7826904c204ac1cf826306e611c2036c06d20ca1352036c4df096a07042c3806d038912d625a84df0532098481d92c12529097612e836110f9135614c92491da601bc12f8261096b137c3a8425f85322ac414884df043e018207ac4b500623f9c07a825f096a00c40db80a3261e0fc431785550296005c01081d301c21f9c78544d3801238dc0f4829f159202844e440f58146137c25a84cb0062028c0db819b00c60a6403680f501c2002414884d100c103d605181b70336018c07a44d18fe208b444c425f814606dc25a825f1562479c26f80630012132c0cd80f484bf146c14c87d906260a442d6840506aa1ab412f44b5817a132c05181b70336018c26f806d01eb07a407a89db072b1cd44ec40f5839603d458b81ff8e6a2c5207ac387260202842bf877d0f064104852876b100e03d40ff8a4b14a211b424485a706f613120ffd1d3241a2c7a0f4caf9139e291c57f8ae715ee0e540ff41c1947e070457c89cf15ce2bdc6d281fe83830a840e58909120e4e548e98ab880db20248f38a3f03d201b415081cb1212241c3bf8ab880db2be44e78ae7103e2bda018c0a30336018c01887a50062018c96080a309be0a640518031033641f40318f4b00ee01b40f2867304e21a942fc88c880db00fc9744031814606dc0cd80630062055401f93f3011e18cc26f806d23ce12d406381c115f1131e39a8b1c896b291c1c6ca51069b1cd4527406d80da01bc77e8ed91dd63b2c1e8830315d50a7677e8ef706fe3c0a134cef11dee0de478140f381e6041c564403184d2028c0cd8063006218cc26f8e088063002407282990fb200c470441c183822c72018c4df114e02dc1168031176a0d847088e1706f23884348869703a24ada134c0a30336378c0788efd09be18cc13482779de201541bd8f0300a63bda134c457105217143ad8f0307323bda018c22d093a00c43198361176908be75581d39d1e0de474c41b7833e028e0e980a3033208fa051c0a3045e074c0d980630532066412580ad04d209dc25a82cb054e477c3be875520820d8c1b288891a8e1afc0db426983a60a641258594845f074c031871907d20d3441980cd909a0d22051c1d30366018c134822f053a03343c580a3053a074c0d981610b6e0e343b68ce10aea4f9c2cc8731054d12d625b85ef04ee13fa1f3c59f0d860b2a053c0a707cd11d6960866287970e7c97242038406083c2e9438f8e622e721a3c34702110b9617281e9071e1b1457d438fa3ce0b46150838e83d32b5c15091e71565074e031826e827b08cc11680b081e72bec14f8acc80c7065425a819300c607a41d44063896a064c0b08835031a1c9c23a8299053e147c03180170f32197c46186fc80c7147c0b081d3112610cc11f83290796050c2d3867f027a0b4403185d50ce61cc42ef83a70b22419c43691a301e512d60ca84b489731f0415087da896b064c25a80cf016912d60c981610532057c11684af91f61bf2253c6d90d5e14da252c5ad0a8d127e1ab803c89170af43af447388de086a238c1190ba22412234c73905ce479c0c344678e722db215bcf571fca14847fa41db83b6405215ac4e102050abe0cf81dd83260adc15a856d03ba0fa415780c50332119c8d984b688cf410490683e283bb07749f382b70a95118e04f81cf0da107760c98199056e067c157816103b9112e23980b083231a140c8444988961124544444b8e722a9a224c19f0ced111e154820d10f9076e0ed9032888b290c56d89cb087a2b72221c9b901422a120b1c16502c60052220c04504c905fe2a8884b238e00f2011c02302fd10fe39f8a2c887b028406384cf01ea1d9c3b490410eda0d461a8927888770114016840e8873) (ReplayFast.packedGroup 6 0x1ce45b940fb8996056c03f826d0afe02d402493db0efa1e0c820876b01f60a6408282a110220a4490d8c2b17ce081493690ab024e005c04485ad23ba308c207810703a63a420c6c739182d027e4188b65013e287a0b6c5db13e9056e0cf8129899602d49f38161014606cc0ad816d02520a9c063905905e5056604f815882db132c05a93e702c21cc40adc1b3014612341658599018e118c2434159839e006a07bc15901ee27bc5c59301066e1db439f87e117621ecc8f38b2e81ef031414f84e9140603dc41891e7087d03de14f80c50766057419d80f70a921d6439f829b145a479c29e415997ea287c5d28387018a0a7c166822908d22d9209bc587032d04761528202819f064c09b80cf0e720b3a067c1370dfa068c2c6816d10120ac439c80cf07620ea42b98229031a006c04f815b0716028c38881590f721db43d7936305a604720acc5730452028c23d41378dfa068c2c6816d101204dc19482a702b2063400d83e3019e0ec4135823b0b3d0c8e410810085c3077412541a3832601060b08175047e05840ba801b0146068c09b82b10646197c19483a9008247a4170877d06ba1edc23d432382c205d40d1813700361ce441641a384de033c1f18739034609ba180c2af0146058439d83ea85e7066400d42f18dae40520e7c19b02c2073a173c361239d06d68008f8920223c140da8faa803f0cb4398801e85bb38347f0837b1fc90b4600f873f092d0aae802901506f6389a14acffb1c320dec805413382663f2a145c467169909b61de8c1684d3233428581cd8b8a073400c875a84bf30642bd8a0a84af1ce455742519c460e4c808423582ca00a2113c0551de2037c74741ff90d227f20f7d02320220e6471141eb9c4607a680080552045079e8d2844d0441077e711900106f640420edc3cd200107362e3840908ed07161c383850a7906c60d885510b06163c0a181a08363060c2a7855102ea04ec29a81430342161c029937b02ae0d1409141438f2e050a0c8c33d04220bd20c1c1610b06154409d854f0a6e0c9c2dd8585067e20740c8811b0be214d447781830362071423781d8838b0cfc477819505820d841e48321120a498c05b83dc83833f0c7e783cd1c0106c609d833f058211bc0ec82f106c2082c482419182c204ec0bf41838b12058200dc01b047e05bc368873109fd05be157824a82bf19f4a01413585ba4872099ce0106f63f0a05ccfd51f860de47e540b589c6012605a84e103660abc02484dd0172092c09a40b9816a13840d9815f09ba01240cc819309b2132c0c180f70ed220140c840b589c21e5427084dd0092205c27081610092137405a84a1076a15b205ac4e10092057c26e8161099612842b884b70afe05bc395822d055212ba024c4e109ba012405c81b103821c7401a82fb026e136405b864102be49d41a28e6b1d06068434a869b02663a1c74283b11c96191c306801b0bc6107c41e883b108e412c32c865b213e2e1c05a41c189c202e437e41b1817213843ca418f8c8e170a05cc2af017209440af82af0092137405b84e109b2190473980b906821c3473540b989ba138432082af047e063c11381610d7e1cdc01a871d108622040f380c7017249e2024c4e10366012205cc2e707ce02e2068c4b3052902d62ea8433039a0ea2024c04909c202d2024c4e100920e9c37e404989ba13840d8804901a207149a681c102c222a40b641c58b8a171c34441c189c21bf2068c2b30c82138435086710df901261599347045a0124248868d0dce034415541b189c2077c0d041918ada12841fc92610a95057e27080a282b30ca415082a6827b036c9c2410581ea00cc0318a3f02be04f458083c10336273c8ef81050ef904f607a80330e622d62082d04124f22be207ac033054208d2019c2d101ea018c51f815f156201ac14c8afb16022bfc0cd83c10066273c56b8af90efe0c041c140f580c628fc0af8ab51602066c4e787e515f102ae2c188ab2091021e03680e900ef23cc810406d9e163b2c2908ef680d7021c03680ab014600c437985ad00d601da045c2d51e5d01de031810480d71bcc035807300ee0ebc35c408781461384018406d814600c4270806d053200c470480a31562479c03193810156066c12a86f311361d3c04381c103d1021e0ac81b10b8101b60188e090116021c0b1806d0156028c0cd8299027a2ed4379889b06d616b407a82910c4e1a140c8858502b2112c0f94191853202ac0188e09010e028c37982b5011601b40cd813d176a0eb403181c482b3022c043845081eb0c8c47f40ab81ea02ac0318073020b3d2c03640f58062028c27080ab02963822055c0a300c600c427080ab01b200247048155085a18e487984550a72005c15b80f5014609c455840ab814600c4270806d0336018c14c85d906ae0cd400b81911c120554043808b02b2053c3a6813d03b60adc5da939906d60d841d68105005202ac05b81c123ce07a2055c0ab1cda4c1472486d68323028c01884e1066a005c14c85d900da066c03180930f4a4b047a581eb221602c43b188e300d607bc0c881ff251107be0a880311c1207bc47c80f11e5a3e9c8108f6110aa402a0c8c55f0322500a0ffc40108c201dc04981fe81eb018c051819b2732240c051819b00c601b405b91e703d20f4c07a42358e6a2b020ffc23501a906461458190838b)))) (q (q (q (ReplayFast.packedGroup 6 0x3c475380eb1c3903c607880ef1bad0b2e73b8fd101da3812160c04f109d0ad60bf80da856318b49c1804c854f3f947f483771fc10a967e58fcf06ee3f0a04dc09b1ff63fe41bf8ffe8137026c80583792031026e1bb83b7201d006e04d801a853f0b9400d40f781ee006a14dd09b003509ee220801a84f34fdc00d4271893e006a137c271003509ae15a801a807b00f400d402d805a006a132c43b003509668a5801a8497129400d40ab8156006a00ec01d003502ee05d801a847f0c2400d423ba13a006a114d149003508261e2801a84071d8c00d41f386ae006a0eec36d0035075e132801a83a71e7c00d41b9866a006a081c103003506ce3dd801a83631e8c00d41a38a32006a0d0d1510035067e37c801a8337177400d41998e8e006a030c0610035065e824801a832b431400d41939b12006a0c3d1e70035060e7b9801a82ff16b400d417b8b06006a0bac5af003505be0cf801a82d7065400d416989be006a0b0c4db003505662de801a828716ec00d41378b12006a094c5870035049e2c2801a82333f0c02a8e0081bb037400d41118c460e92080c01b0b0620e2041c0830035033e0aa870d1fe903262e28412815b1cc454740a388ca05a201ace0107263f2a00dc111006a04a400d4035815a2134067401b8192006c01a92750192049c2ca4035814603240938035003604440ee83d1000e0c4c2458fc88193073c11f4035910200d4093848c815b064c088401b8222064c09b80cf015a028c08c859701b203241cb82790bda0584067871d022207742f386c31dca1b5c08c85970332056400d86e907d2075c1e840cf806a0bec0938100815b02b438c871d019e00d209bc17b01b204440ee83c701463b8a093c2e1022104660d9811182c205d40d08175019e08fa080c349019e1ac2066c3d1104d026e27a803c808f061c41b402b80ba009414540078056001c276809b008e138c1f98143019a218a023c09b000e04ec2d687ad27ee0bfc202819f08de471c08c924f06ea454416f8d8908de101417f917b02fd00ae09d8007013604040238155111e14e4376803d0ac2053c0d1807f033e16b40ca81cf035e36242208311005605ac4288187023e1cfc21e81fe805704ec0aa888f0a721bb404d8007035e147417d8ff300563f6c34a869d0d36048c0fe8209118e18244244109a00a40541bc902680571c348028f691e6e4054813803b00ce03f40958697025a3e34816802b0eed04060e780cf034205bc066c1290199011e084809b0b76067c0e780070276044402383450202049c04084df0d3a07ec05782e50555049e093875b0dda234c8f58122824f05a424d813682030c6c97d40478b5a04ec0ab8047020200f40b485610ac60c8a080c46f112a1d6a023c13b02ae16b40ca809b010200f42b085630202362434e804725823f9c05741118212026c2dd819f0b5a001c0d7813b067e168447781110eb636240b2803d0a724ee42b081690d221a7434b81d5015e07cc1718353020904260ca81cf000e04ec093815126f6042430c80d9003e3c22093c19f0136001c0d7813b02ae0d140938697026f454409141278b5a003c093819f02d210a41888122824f3624207409b8276026c09385ad0336037419a849f0b7a1bb48e3858503061d6c0d8800f26f6099408d41278136033c137409b800e06bc09d83c30686067c0d9812709da0abc1f09147123211bc42d86ed0a9e156c28885150e8623340a7839b013610740df412782de0c0207dcfed06fe3f9205ccfe500834054385900e800f02e40678041067e0d0c0034041817203ec02081dd02c2092c36b40fb8172033c09d80fb08de14e48ee86eb0dda153c0938197073a09ea07dc0b902761a3c19586eb0dda03ec8ee854f032e049e09d91dd0a9e1bac2768161062e1f24093851281f704ec19586ed0dd60dd434780b9019e223c0ab81210a1e143407d871704b214b207dc7c926a2046c11083e9025224c205cc13b0b5a02e407d90b723ba067c37586ed08de1d6c007811902ae0484347813726a21f240bfc2210245046627685ad027642dc2c1833f05d205440dc802c81f702e409d80fb067e0d148d192272152046429c82fd02d1046636b8587244e468c2d6846f023214dc46984f3099a426208cc75b0032161c38b85ad048e0d9c2968d8908ed03ee05c813b02ae066c0cf913701f605a408d846f0b760cac376875b26f60bac176931904420dbc1b8852d04b2048a07dc0fb02321a5c24f411988de014c311832b26f61bac0e985f081f716b407d846f00a60cac9bd909b0be103ee2fb85390a6a1bac2f88551012d02e62d6813b02fe16f40aa888f0a724fdc37580b901f6157434b809681f716b46c480b90276055444785390dda1bac9fb819b0b5a05fc2de8195103a074c24c813723ce468c1b18361016e0c941018d9520ca08a411740b9827616b40aa888f0a6a15942b185610a721bb437593f7033e066c0bf85bd029e065485085f1027a1b5c2e385fd0582046426f8361073e076405b82031b2a419408280b9227608a471b80b501f6047c54342298b3a02d47e342038d12456c10986a083a70e8c09b41a3867e053c30582f506c21c540ec4127829e05a207dc46f19ba011407d81d31d3503ee2608e9506f23ad205ac0b7016a056c063809f00c203ec5068739145d03ee0ad80fb169e) (ReplayFast.packedGroup 6 0x562005ce811fd2038c77540038296010c480814f027e001c00a816305f601bc084818302aa073c0b7851d0a7200f436f915b0c5e0c8418f86eb09ca15842b180b50016000c7f28f2100ce18540b0c0fd01ff42b420c40b58466159c149824d016e05841cd8228801708cc13e8f4f020a0c640d5829f0dae3da2001c233012201bc001805f00ce3bdc13e8fcb020a0c640d5829f05e1000e17d810d1e56185420c87f90ffa1fb41ac8779025a002c00180ff016a3c3c2f9908907fa11e42bb81bb1e6e140484a88150bfa0afc0c78f3283773c3c35d82d705ea06ec11c80b7063a390a05ac3db0169043601d80fd025a1ddc3bc877109921ff408685bf034a10647c181f720290426021814b02aa053c28e8fe11eb23c9c07e81c30402240400381bd1ff204240339003025a18543bc87fd0831042610080430b6604220dec14b008608044808007037a115422985b304ce01e435142018296010c0aa8fe10386053c7938f5901fa14747d08065025a1dec3d4890f085e3d6428e91391ff1070e7ac82fb060624047d041bd9afa053c793814b1eb205547f08d79008614740de814308a6001c0cb851b0a5a3e8430d9006837b04240a58ef102aa3f84021814f039e01e47fd81bd01c63a3a0ded00300e235f47938f591af2147401f80b913a23ffc3068705200e149c44f81bd212e3e820decca70a360c8418f813f049a13e2084cef102aa3f8402181bd007e04240e189d10e1a3ffa0e1c14b04e1042601f814f1e4e052c7ac81551fc2010c28e8ccd1ff20424021806f0092023a0dece8f01c63fec02483a11ff2053c793814b1eb205547f080430a3a001c4808109a2723e82078c2670d4502e605880b7012a08a205ac04908bd02260088019011d010e11f808d000e02140a5817f008618ec3ad86b8808702d40788143029e023404481d70306001c042814b02aa02e438b804302121d6c913804c8087061c0bf85390d724bb431787230d36010a084c143011a02140448109032e08d429641978ac2065a084c4f5032d02e60a7808d0112075c05a808502aa060c36b820701723ffc7f0870b200902e636b80b902120de43848fec816b053c046808903ae060c0a58155039e02d40de829b04021fa40e1420785621d6a0dec0b501e2053c0468089000e02140a58155039e1a5c34d81bd038702dc418818b9d561c3474040f9816e11242ce81071d1d02d6042808901e2053c0468007029605540e7816b02de01fc0e186970d36082c0de828b016a2a6c39c8a84816b132c03f83b9016a02f4136818b0b5203e401340b59f8e02d406380c5174906f6336824f037a0e7c10392db05de12fc43f420b899629ec5fa80c717ee130c7e38245160a081a100c21105ea17c444241c38536011a0bbc33911b503ce5388449150a29ec33589ba81e3023407840e181c2188c06e80f3175a4ec2079c0e10c460804321810300f205fc07982b302b2064c0bb8025008d03ce10580e10c460804321800700f203cc42b9263045a1502079c20b01c2188c1008643097601e40e7817f044a070c07980b7016221dc0b240f381c2188c10580f2844b0d2c239420b885e0382100c007113608040a681b8840341fc0a381b881c30894070907f029a09c2070c103044a080416180dd00f2073c0bf82bb051218841f685f10de21ae432184f3029a052c09c8503241e0bd412d802904160a540998165016e0382144c17f05110aee08182c302fe18e435c8231029a052c09c846104b60a260f9853284b705fc29585f105ea46940b2880c844b051c1384201827609c20ffc2b300090706615833917ad0596093816520d506be1008803101641043c38350833f05fc165419782fe471c3b7413d885e09c203cc10302de01e409e808d0245060e2768258827b01e4078c14b02fe1b1c0ac40ab8306056203cc0ab0bfe05ac0bf80790d32064c06e82ce800b088c002822480f302ac03c816f02fe03740ac8193058246940ab813b03ca03ac076c103024503ae1108225055a1502055c17f0236064c06e8699020601e40b781cf0156011c075800703820fdc03582950c76462c237875b02ae498c9bd40eb820605bc08d8641024502ae0bf811b0326037434c8103016e42e4144870901d501e60b781cf02fe05540a8814d020607fc07880790bea1a64320819f040606e413890a121ae02ac25980b7020a39c44188046815706e40bf8203035e3e8c35a834f073e0bdc12d806b008e39c40558fc101da37ea055c481111501e60aa814d03fe03c40bf811b03ca17fc212823100f205041cd8fd3057501e60aa814d03fe03c408d85ff04620794081815102d605bc0e7817f00f20d2c19f851b015602dc7d1867b15da32d425e864b0c9a04f40cb939b082a4b0414b82b90c9102ae0bf84b3073e13cc16285372662065c3a0407982aa046c2ff81ff029a03c4081815102d605fc03c8345059a12cc15984f30a6e02ac167cfcd08ea1052166c1031f461bc40dc407982aa05340ff80f1023617fc118810302de073c0bf834f00f212cc0ce80b70756193465a8315037107fe0aa81ff01ba046c0bf8193273907fe0038103029a05540b781cf02fe17d434c868b01ba06e40c9883f214221841a582cd10a21cfc39c81ff180e31dc3328be0859b407c71383cd20090b2e093815881e3108c85e40eb8596)) (q (ReplayFast.packedGroup 6 0x1663c4846f1f5605cc756817f0a3a36cc6d88127091e15ac2968529205e3d9418581790f4e1de402c80df1e663c1402780c905f103c631a81e881d3047c0c48c28819b1d7c094807c8107020c75040c381f63fa2060c0351f9d02fe0bd8127235102e67508e8f06ee3a6205ac74911c1029639c8aa081233f5470083991f95022e71490290732405a00dc01b1fc9022608c8fd481073a641bf8eaa80d30174034406f839e20c2034c2610515019e1488217055201a2021c03100e2049c0ac819502ea05fc34c8e3f00ce010c037900b1f9603a477b4071824e12b42ad815880df0ddc15e8127006205540a5814f054e01dc79686210de60d7c37791410c861acc2888439032213f416c8bd2808700c40338043024e05640ca826f0ab61a64345866f047600fc8a2812702b2156c11d81751c7e0a4415e816f1f861f5c08f838f046d01a60e793f280cf0654337875e80cb07cc0a7825880873fdc093803102b206542ad81750d3208ec71f8fbf01d23bb2018c295006238441bb8e16808305bc00b40398c421a7401c902100720abc310869d03e6020c00b863b0d32189430f8fb1202e40c415e839306ee38a480381551a3a17944db81cf0296064c9798f0b27a20cac005827305522e2a01cc6210d3a07cc041863b055e005c01c900b07a22c6201cc2bd163100c614a8393079a3fe200dcfed06f23f8200ac3c9035a0764092400d833a128c121400387ca022a000c14b0086000401d82790a7200f400d85630aca13cc0018031001a00e400a8fa5054624048ad832104661c2c9ac90148073003400180010296010c01d800712023e92006c031000600040a58043007609e40fa804502aa053c0b5800d1e220104974919f209e0bd47a18fa91db23db407e81a500720b54677879d0186290a006c0310296010c000803b007a13cc2b285630a7209e40fa801b008a053c28e84fb00de24048ad8321011e00a417d823301224d640328f631e623e1c03380fd034a00e4006406580ca1c2c79b40658c1e01943858f6880cb019c0b040318296010c000803b0062000c0a5804302aa001c4808f9e8083052c0218001007600c622c82708007010c000803b029605540a7800300623f9201dc04500e2113c0474031808a05fc28e8031011e211403881f5209e0102018c44f05463d6c20d8f2a800700040228043029605540a7851d082e01a430e827903ea000c7b1803b08b2106403c87ff00623d9201dcf57082e09e40b78007233e413c11582f506f9000e000861d00d20114021814f02d61474001830300761064210800725d244e475e80c7148900ee18191b4800700040a5841704f207d430e806902aa053c28e8fed0006116420c80790ffe3fbc018c8410bc6107a001c1f51fda09ec1bf81691fd10006021814b02aa0424001806505f602d401d800106f202241818fed0d3a00c47dc40899ec61a740188f4e800300ec0aa814b0002019405a800b000602941818d0d1a1602247ad40a5807605540a5800100ca02d400580031ac635840448fe4807702d403280030212052c0aa814f0a3a114c22e801b002a024401d8f5b06063f9201dc1a700d2187420c87f900760c0c052403b9e423d5c01d80fd099102d6001800102aa3e7c05a845d017d02d6000806502aa3e7c0a58f43060e3ec46978d2d05f6000c084804301123e941bc8fa90d3a00c47cc408982860222032c0030002010c0a58155029e073c0b5851d00ca3c447a18f9f01fa02d400380b9017f1c347d440b588a611747d28fa90c1e019c07f40658006052c28e8065016a114c7ad80690c3a46d420c40b58006052c03281551eae000402181cf02d6001c05c80a58e1a3d8a044c1970a5901960d38003000204240a78183008605540e7816b02de147403280a5000e02d407e8089025a1dec3d480b90182419453e80bf0199030683280c1019b3bac85d8f02817b16a406640b980fe05a434e869120ca0a447ec8a6313da2e2c21e8b88816b3c8405a81690d3a21d41ea8f18816b1c3479840a580ca069c0018109029605540a7851d08a6117400d8015012202247908f2b1e62187420c90c72175022601d87f68007052c001813d00bf01e434f400ba75a0c0c1828f6a80133c0c2178ef68007000c03c80010212053c0a5816b027a411402f8009039e002c0cf9272801702f405280e901c639c2004c003020601e40008109029e060c0a58155039e05ac0b78693050209c40ca805f00e244549398015004a002c0c5813f058605dc07186d710a2407a001c079008605540e7816b02fe000c34981590aa60a0400480110ace0aa405c405f9db23af477e8f051e0600ec23f8611051d00260048fc68007052c021805f01110006021814b1202001c000913b0006017e03c827108aa1aa2015c2610055000e021814b120201240034001829e052c0218901027e001c00a809102c60bec08481550a3a000479a8ff11ece00ec07e800308a614e4809862f00ce0432001c51d00f2407481585eb08fe0fec3f58775025a017c0338f072026115407840018296010c48080070006114c0dc814f0296010c480813f000e0054001845300f20754318845503060554375819d016a1c5c00082490dae182205ac14b00862404375831f0006001c2298079029e04fc00a8ca7079218c422a8163039e05fc07880b50aa6) (ReplayFast.packedGroup 6 0x2962003c673000244948c1869e800305fc0c981cf0002005400c816703f6001c206889b03090066016816f0212005401680b709da0004003817f003200bc85b8099029a062a016c17b01ba13b400080150ea2001c0bf8275005a08240e981470b8a14d485b83ff0eb603c431983670de900b60bf84ed02f609d406e8751226e180c016882900221bd41b3836901f60ccc2b780ba805f44dc016801102f64cc42e784771a9900662768015000e05fc10481d3028e17242e2823c800300bc14c8015007a05fc00c8001014611bc02a8053025205ac0e7816f030e05a4055800700d6088c0a6834b009e009c03086a10cd2011c2538184809f072c150873908ce14f45b98b410efe2982017c015007a006400080a308de014c094816b039e05bc0c38169099602ac003807901121c8c84c829b0d2a1aec913836106ca0be414b8255005e013c07b88250179013e0278027092e121a017c0f901e5006605580190dae00549c1803d0002028c3ad813902de001c0bf8a7f0a6e13cc369860502460d2c07540198002005401e805302d20154051800702860614017862d0a5a1d6c00c84770bae1bc2023c02f0c5a14b43ad8019243100f600080530d2e02ac0bf8047028600f42ae8723012e1abc3568532807b011c055817f007a17dc2f8886b0da500f6029814302d605bc00a80470d2e01640e7869d02d2132c05582ab0e3e00f4272808118622a3c6148c1f00b615dc083815d08da16a46bd878081030054055805302d21a5c34e8047028600f427980af000e0f5416e814d262614e201ec05905561c7c0b5816f015e001c0bf8533007a0fb409c814d272e15ac5b0808107aa0b72040ca8f1852031c7844047802a014c0e78169010218cc311869d0d2e05bc0b580e1053605f40b480810c661a4434e811122fa03b452980810c6645f402380e91062031c12e8dcc81db05a4023883105a238ba070c053028605ac0b78015039e05a4040863300321a4434e8111231645f434b80590156001c0bf937b02ae0cc41a7820f0c7e098425d80e101da1c8c04b909923461abc1b391c281db05ac0b781cf0dae1f4c145853d05a2028471e40e18d2e1aec0d0811510a1014e0558015000e073c07680010062014c8c5862305f205bc070937b02ae0d3c10a81be81db000408d40ab82f613b42888015000e05fc05580990d5a4c4a055c17b09da14440c18015000e05fc07680ab00021c5c02a856b028e224490f40ed830609e40a480a28157060c090817b09da14444768015000e05fc88c875b00aa046c00c813906aa05a41ff907b09e214b203cc01500f24e7434b869b0111017e6148a15151e10f460f404f952230ac9d780bc802b00540a6804904e2105c0bf819302de03740e7826b009e017c0748047018e16a4267846d098a203c409876d0f2606040e4833f10e1017e0278015029a0124138841702fe064c135816f076603a40239279018e16a4267846d1365013e0b7816b04d6013c028c73f04ad013e1358a8f0e622a4200ac04902de005432080ec802b0004024810300f2073c0f2811b002a055c09d8531009e02ac02f840700a203ac025804d0dae429c0d4821f031502ae02481e50a62046c301804c80bf05fc02480aa809f012400081e50a5242f408d817f0282100c098823102c9005602481f302fe064c0a3817f0a6e0004024811b01ba013c85e84150b8e226c00a805f0d1209fc02480790d51017e024805e802b01e40e780150d9d04d63018049075e1ab485081030ddd04b675887071d55046608c81e5023610c40b7816b039e061400b93d7061a012c3149383244e1a7c0c3833f0ca604b40848eb2825b1b8437288d7077602d40d78a8082330794883811b086205bc8d2804d03ce4f5c3018ccb061a208429282b10c52489c0b5818703621a9c1d1828511a2157c44382b881fb03f41e880a582de029408c816b150d029608c816b014904660e7816f02321ce4506411982de06340e7811902de0fdc13580170afe0fdc0c385ab0e720f645a7877d026a41045cb90ab024b2f9c93a8af8823f0d1c14d411982de03a2086c4ef0d5a082207ec3d107ee315a001c0031fd5015664c8dad00aa35e2037c3d101d1016603780fd00b20e4c80d405980b201bc128900c81fb01bc02c82511c3501be02c81ef00b2077c07e845702de05a43a8869d00ba0984037828a82130a0c39c802681fb115c75640db857a03a202cc05907ea07ac8c1817f0c460be4029805901b603f407fc69d252903f602980fd039e18ca07ec0590c460be4029918302fe05a406dc0fd02b2036c95140fd87ea076c71140db826e049c31940c9801e00648fc86790161016602c902301b6032402c80ff1b62460c029800f2762092c24780dc81b703240b4810901f9032602c80ff01fa36c406490090c46014c17c80db1de504260ed8ffc81b7073c31980df1d2503263d5817f0192075c008800f0eb6120c2e2840d01b6074a07fcdbb1b0217e425d40fd80b2384c71585f90c4603f45d6841081fb049c2fc8c9f1b62460c029817f001e104c125848f02b1016602c8e2281f7180c0b384110022003c3d58483056903c631691d701921d6c00781d680b3016407840c984d21d1202cc30f203601643d585cb093a3c1406f8eac80b30c3c80d8db31b6205fc02c817b09da15ac24781cd1189))) (q (q (ReplayFast.packedGroup 6 0x1a7434b80a702d201ac0998fd71f863f2c14382bd1ce21214587400982de0004001800723061a743488697014e05a400b801f0422081400480b700d220c40e38e711d5a3abc0128e648013001c0b78017003e081410880010006460c34e86910d2e18d40b48239030e09840d1816b00120b447714009836a0b4478380091db2009632382bd03f1007e0008003000e460c34e80a702d204cc031801b01b2061c7f382d10c6609dc6f1401782de0004001800723061a743488697014e05a400b81330036061c08e934701d20b7437982bd0e06405a00dc0b704ba385c6ea82bd013d005e053816b042208141488eb70ba6068c1e4805d00d21bcc46c88311d65005683292c10266041413091692559002e93b80b7045a074436e888c800f000400180a702d2001c3d58a590c66475c89a800b1c521c04710400b8b96089c78180df1d55001e0008041000e000400180a7001605bc0aa801b02d2094c15e80e9030e02dc084822e8017001c000800302d20114208860306be0612003c16b0002001c00b82af036e0242003c0a30002000c053816900160af480780070e021c34383808b1fca40541af86f3067e20a44298e99030e087a003c0030146002c15e900f02d2000400387010115002e001801502d2028c3a88001000e022c05a86e100150056525815b03e1002e3b0834501b20cb421640078ea20d7c37988cd0ec20d149658156800705bc0008007000605540a6800b2306046c52c842b224a1eac007869f033247bc0cd88ed2466048a009cc8d15d9002e001815503ca00c4000816f002e002c0fd80fd005d002e001815503ca00040b78017000e064c979869902aa030400a81e5006205ac33180ef258200bc9d8400382de000c00580130002219c52c842b230644d46fa800f0b8a07fc11081570826048476e40138002005c003801f0026066401281e5029601bc03b40258016007c0f2804500060214009800106be104c379812f0052001c0b58025055a07f406c91330296231a012c00b003e0794022801300020d7c2098003010a1bcc0978007081619cc3308493004a087431781e10a8900960f280450826049c9b68121021a067431386a68027002c00f81e5008a004c0018001014e001c208860301663e5c1e8809e803f002c0018001002e001c2fc80250d320ab40ee816b02f603640ac92f301ae03f4016801e804b001c0098025111603bc01a40258026002c0018001002e085c0fa814b029e00b403b80ef00ad004e0058003000e0054041821121ea085c00940159d423a641c98dd48027002c0018001002e001c10d821d03ea052c0a7802d02a63a62005c0030002001c089809b00620a9c10b8211040a02e415280070136002c7c2824100e2402c7d3802b0d16098c80e400b81de0a92001c0010026044c00980030002005c0538007013600c4038814b0172087c0108015065610d43f9848100162ba2010c62503da190c15488a0802b000c0038013013601c41e886210c8617d40128b0e8027000c00a8021000e000401d8d1d1a364354009800f10421884312861f007205ac0a28911274a198a01dc1e50106011497480e305390086003819900de000a00ac0010076475c86b804d226e37d40ab40038002005c00180210002475c86b8007007600044338a59085637d42e5800f0b8a055c20981210a0e040400a885e8043001c0008017000600840cc8122804305ac01e81e5029e008201ec0011a364354008800f10421884312861f0072234448880d3003f013c77e400382d6000400b80a7000e044c04d803100e201fc0a5814f00ee188432185fb0bee41fc7c280030889006684c81a12282246200ac22106561f9a003c015000e006404d814f003e00860f98264803f0054003803f0032026c05f90e1007a0004053816b1c7e00849e8801f05521aa200fc0150032001c000809b017e4384053803f007a05ac71f802127a2061c00f829c8043052c14e800100fa05ac04780430e5206cc34f8213055a430419680210dc2033a021c14f000201f40b5804302aa052c14e80010186011c88080210e0a033a023c1e3003d010e0f98208807b000400380190136005401f904f082617242e286ef02aa013200cc015007e001c00c93b10086005401f8019000e00040538633011e4d8410880cb02de02dc0c3875f24e602549a184ab029e00f41e882bd201500f601f93b1042e0a9410c82a70c7e18ec1088187228a011c345885705ce0a3401e4047807e4ec41538187228a019c06883cb007b1b5c21c885105ae1c4a00cc015003234740324019802a000401e8019029e00b201ec0070952010a00cc0150296001c00a803d02de00040bd807d0032015a01ec217007243540ca40198002001c00a816b1c7e021c00b4015803200040038031017e438403e8015009607949d8816b0bf212540b7802f007a011c0168efd009e014c2e884ef0c86082415686c9018203a415e80e51c29014e251800d0c4a00e4148404fa7ca0cb2023c02f226e4dc201ec16b0bf2000405380930f623d2c03980770de601d41ba868f02160362017c151029a01dc016c10d07dd006600080070062438400a804b03ca4ec4053816f00de061c1f987b10162006430f80390d49006603781e505b607543498e090181005601887e303c9001e00080a70f6a000405380070c66) (ReplayFast.packedGroup 5 0x2a3c54485e10361001e0b5816f000e2a4452a81870159001e093800302de003c0e7804902ba16940038a1718562d6493c81870ce61e2c61f8d17013a4a9c2588c3308d615e2003c16f039e001c29e8187077d001e00786e10e221694003809d1a2e0024093800f000601240b781870cde46f459b803701522d42004c00f0b4a000c024816f18522d5c93c84eb0f222e7443982a902be1cba003c003009205bc0cc873104061fbc5ab40058006012400581b1030e0044003808d0c820024156811b003a0014009923e800f000c005818700221ce402481b10ab605ac0e78001001a4b0483e81990506006408f910b0036008431e80070bae3a040aa886505b6066a00cc187000605ac96081cf20fa012431c818b02aa0ebc75987011d550036001800b030e004439c80490362156c0f9816f039e006400d86870d3e19bc05b82830ace062c0aa8151029a046c0f2800d086e109c08b401b8006002c0c380110e7201240d8855b001e000408f92b1251e008400d91010c06001c36493a7082a1a7c0cc80c9229e07940aa814b056d006e001804900024a3c9588187039e06841f993a7016e0a0c0cd818a8033000c0b7800b030e03d40088739009206c42ad8129000218f431c811f000e175c00c802100361bcc8a08247079206841b2868b0d320a4a00dc003009206c42ad863d0c72001c08f800f02de000400d8155069e05341e482c9065e441c03b80e711f1006e001800f0092007c15b8ff508aa006a010c33915c9007e0018639023e01240b78001029601ec0df869300363fd4810847d0381006e3818e0d01ce3fa200cc129001e000477186990d26068484c914106c20d9414b9107002f01b40a689f31e15004639c816b02de08dc19680d900220ae4771401182d6003c06c832d000605bc11b83df039e07143208fc706620d2c1eb87df0fc24104925816d14c229b42a18a7880171ce40e78389001e005c0b580030032190439f8011177603140b883310015004600186410092023408d8009001e005c93a82ad00220d2c00240198e7e2cb200bc16b00a100560018049011a19040048345000a046a008c879180e1a045f0400f80020102006c0030092046c0008119026a04b2005c0d91f8d00260018049011a14ea003c4990019000e0018001000e1a5c0668003000e05a40048d1b002205ac00780d508ae347407f400982d605bc00480010006001c8c1869d0d221a5c0538169002e04cc00f801b001600542234017802e000c003814302de002400091830d3a1a5c0538169050e05540a58019004a0414130820d00424c64095402581b63f2a00bc16f0012000400180072306)) (q (ReplayFast.packedGroup 4 0xc0b781cf0092028400680c7014a30a4008c187016e3a82006d20d0f161e3c3b688050eae15fc00780a10b4a05ac001816f039e01240068c2900be133c236848900fe162c262400d99c20e040b781cf0252061c84c83d90ca606ba005c00f0b4a000c0b781cf275e308461f857f030e30ac5ac83cf018e133c3c1860110b2190401940098b4a05740e7871d0e624ebc6108d170efa1e1c82090a501d2031c267846d0046148a000c00f000605bc0e78005142e1b840038a0b009200043988a15030e283401380b7099e1d947548299006600543794007800605bc003800500120f0416383b917de49d4580400986b605ac0b7800f1522168c056800302de003c0e7816b1372049c0248008800f049c002816b000605bc00781cf0092001c54889b90e22168c3988a8f0013061c33791bd006e29bc0548a88800f001c3be9041000a05ac007800302de492c93c90ab024a125a003c005000605bc00781cf0092000400382390012002c50b8a0d0dc2031c3988a15033219bc1f991bd032a00dc91391010f623c2a005c005001208e4001804902de477c1c88d71001630c42f0819280170014001816f001e073c02480010362066433783f3237a06542f093d1244e44043d88c230e9a031c00b400982d6000c0b781cf009226e48ef83911ae2) (q (ReplayFast.packedGroup 1 0x42000c007000a000c0b7800f039e0004004800b0dc2003460f8187182e2d340e484eb0f162e543b6921d04be20245e1810f17ca49d457b400d8016) (ReplayFast.packedGroup 0 0xb7816b000a00045488007150a073c2218a87099e02b400181cf0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29822 : (runProg 6 (evenMask 217) (s29822,get4 s29822 0) p29822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h64 h72 h76 h80 h103 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R (R Z7749 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z1023,Z5129,Z1023,Z1023⟩,⟨Z1749,(R Z5697 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R (R Z6822 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z148 8),Z4134,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1184,(R Z5257 u127 127),Z1184,Z1184⟩,⟨Z1937,Z5883,Z1937,Z1937⟩,⟨(R Z2809 u56 56),(R (R Z6985 u44 44) u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4338 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1367,(R (R Z5372 u20 20) u127 127),Z1367,Z1367⟩,⟨(R Z2159 u44 44),Z6244,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7150,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4615,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,(R Z5513 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z6552,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3454,(R (R Z7524 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R (R Z7801 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1039,Z5158,Z1039,Z1039⟩,⟨Z1791,(R Z5724 u127 127),Z1791,Z1791⟩,⟨(R u113 Z2603 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4187 u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1215 8),(R (R Z5291 u103 103) u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1965,Z6016,Z1965,Z1965⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7009 u44 44) u108 108),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u76 Z501 76),Z4426,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1404,(R Z5398 u20 20),Z1404,Z1404⟩,⟨Z2209,Z6404,Z2209,Z2209⟩,⟨Z3183,(R (R Z7241 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4702,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1532 93),Z5546,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),Z6606,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3498,(R (R Z7590 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R Z5194 u20 20),Z1107,Z1107⟩,⟨Z1828,(R Z5753 u103 103),Z1828,Z1828⟩,⟨(R u120 Z2673 120),Z6909,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u8 Z304 8),Z4236,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u93 Z1281 93),(R (R Z5326 u20 20) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,Z6088,Z1996,Z1996⟩,⟨(R u60 Z2958 60),Z7056,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z556,Z4518,Z556,Z556⟩,⟨Z1444,(R Z5442 u127 127),Z1444,Z1444⟩,⟨(R u45 Z2299 45),Z6456,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3280 64),Z7324,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z922,Z5068,Z922,Z922⟩,⟨(R u29 Z1569 29),Z5598,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2501 49),Z6668,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3545,Z7644,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1144,(R Z5221 u127 127),Z1144,Z1144⟩,⟨(R Z1866 u108 108),Z5809,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2763 120),Z6962,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4288 u20 20),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1330,(R Z5347 u20 20),Z1330,Z1330⟩,⟨(R u120 Z2073 120),Z6138,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3005 60),Z7110,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4550 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z5471,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z6506 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R (R Z7370 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z967,Z5092,Z967,Z967⟩,⟨(R Z1654 u128 128),(R Z5652 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),Z6740,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,(R (R Z7690 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,Z7754,(R u1 Z11 1)⟩,⟨Z1027,Z5138,Z1027,Z1027⟩,⟨Z1755,Z5708,Z1755,Z1755⟩,⟨Z2574,Z6830,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z181 76),Z4147,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1193,Z5261,Z1193,Z1193⟩,⟨Z1946,Z5958,Z1946,Z1946⟩,⟨(R (R Z2839 u103 103) u127 127),Z6990,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z478,Z4362,Z478,Z478⟩,⟨Z1374,(R Z5377 u20 20),Z1374,Z1374⟩,⟨Z2179,Z6264,Z2179,Z2179⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z7155 u44 44) u108 108),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4620 u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1504 29),Z5523,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z6570,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3460,(R (R Z7547 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R (R Z7821 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R Z5164 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,(R Z5730 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z4198,Z282,Z282⟩,⟨(R u120 Z1231 120),(R Z5302 u127 127),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1969,Z6052,Z1969,Z1969⟩,⟨(R (R u120 Z2892 120) u128 128),Z7014,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z531,Z4464,Z531,Z531⟩,⟨Z1409,(R Z5410 u20 20),Z1409,Z1409⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨(R Z3208 u128 128),Z7257,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4707 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),Z5554,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2397 45),Z6620,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3505,(R (R Z7612 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,(R Z5198 u20 20),Z1116,Z1116⟩,⟨Z1837,(R Z5763 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6920,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4254 u20 20),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1293 93),(R Z5331 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,Z6108,Z2002,Z2002⟩,⟨Z2978,Z7060,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z593 76),(R Z4523 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1451 76),(R Z5453 u127 127),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2304 45),(R (R Z6466 u44 44) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3320,Z7333,Z3320,Z3320⟩⟩,⟨⟨Z927,(R Z5074 u20 20),Z927,Z927⟩,⟨(R u93 Z1590 93),Z5606,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6696,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,Z7652,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z5230,Z1148,Z1148⟩,⟨(R Z1870 u108 108),(R (R Z5827 u103 103) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2771 120),Z6966,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4308 u20 20),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1348,(R Z5354 u20 20),Z1348,Z1348⟩,⟨(R u45 Z2089 45),Z6148,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3018,Z7120,Z3018,Z3018⟩⟩,⟨⟨(R Z692 u16 16),Z4570,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),Z5476,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6520,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3393,(R (R Z7380 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z980,Z5100,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5656,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6755,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R (R Z7705 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R Z7777 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z1031,Z5142,Z1031,Z1031⟩,⟨Z1761,Z5712,Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z4155,Z194,Z194⟩,⟨Z1197,(R Z5267 u127 127),Z1197,Z1197⟩,⟨Z1954,Z5988,Z1954,Z1954⟩,⟨(R u120 Z2872 120),Z6995,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4370,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1384,(R Z5383 u20 20),Z1384,Z1384⟩,⟨(R Z2183 u108 108),Z6280,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7220 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4643 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),(R Z5531 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z6580,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3465,Z7567,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R (R Z7828 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z5173,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,Z5736,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6890,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4211,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1238,(R Z5313 u20 20),Z1238,Z1238⟩,⟨Z1974,Z6064,Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R (R Z7019 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z542 76),Z4492,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z7272 u44 44) u108 108),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4732 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5564 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R (R Z6634 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3530,(R (R Z7616 u44 44) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,(R (R Z5207 u20 20) u127 127),Z1133,Z1133⟩,⟨Z1850,Z5781,Z1850,Z1850⟩,⟨Z2731,Z6927,Z2731,Z2731⟩⟩,⟨⟨Z343,(R Z4266 u20 20),Z343,Z343⟩,⟨Z1310,(R Z5338 u20 20),Z1310,Z1310⟩,⟨(R u8 Z2037 8),Z6122,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2991,Z7095,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4530,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1468 29),Z5457,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6476,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,Z7338,Z3328,Z3328⟩⟩,⟨⟨Z932,(R Z5078 u20 20),Z932,Z932⟩,⟨Z1606,(R Z5624 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6720,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3582,Z7664,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,Z5238,Z1161,Z1161⟩,⟨(R u109 Z1905 109),(R Z5842 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2775 120),(R (R Z6975 u44 44) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u8 Z372 8),Z4316,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1355,(R Z5361 u20 20),Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6160,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7130 u44 44) u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z696,(R Z4587 u127 127),Z696,Z696⟩,⟨(R u93 Z1492 93),(R Z5483 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6534,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,Z7501,Z3413,Z3413⟩⟩,⟨⟨Z988,Z5108,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5667,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6772 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,(R (R Z7714 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R Z7797 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1035,Z5152,Z1035,Z1035⟩,⟨Z1770,Z5718,Z1770,Z1770⟩,⟨(R u49 Z2589 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4171,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z5280,Z1201,Z1201⟩,⟨Z1961,(R (R Z6002 u44 44) u108 108),Z1961,Z1961⟩,⟨(R u120 Z2879 120),(R (R Z7002 u44 44) u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4402,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1394,(R (R Z5391 u20 20) u103 103),Z1394,Z1394⟩,⟨Z2187,Z6366,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7231 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4668,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1528 93),Z5536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6592,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3491,(R (R Z7571 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5185,Z1095,Z1095⟩,⟨Z1821,(R Z5742 u127 127),Z1821,Z1821⟩,⟨(R u120 Z2660 120),Z6895,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z298,(R Z4223 u103 103),Z298,Z298⟩,⟨(R Z1248 u72 72),(R Z5318 u20 20),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1984,(R (R Z6074 u44 44) u108 108),Z1984,Z1984⟩,⟨Z2942,Z7028,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z547 76),(R Z4512 u127 127),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u60 Z1426 60),Z5434,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2239 u108 108),Z6449,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R (R Z7313 u44 44) u108 108),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R Z907 u20 20),Z5062,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5580 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2470 80),(R (R Z6648 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3538,(R (R Z7636 u44 44) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,(R Z5214 u103 103),Z1139,Z1139⟩,⟨Z1857,Z5797,Z1857,Z1857⟩,⟨(R Z2755 u56 56),Z6954,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4274 u20 20),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,(R Z5342 u20 20),Z1323,Z1323⟩,⟨(R u8 Z2048 8),Z6130,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2996 u124 124),(R (R Z7100 u44 44) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨(R u29 Z1475 29),(R Z5463 u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6488,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R (R Z7355 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z957 u20 20),(R Z5086 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1638 80),Z5633,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2516 113),Z6735,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,(R (R Z7669 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1173,(R Z5246 u127 127),Z1173,Z1173⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨Z2780,Z6980,Z2780,Z2780⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4328,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1359,(R (R Z5365 u20 20) u103 103),Z1359,Z1359⟩,⟨Z2136,Z6196,Z2136,Z2136⟩,⟨(R Z3051 u127 127),Z7139,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z722,Z4593,Z722,Z722⟩,⟨(R u93 Z1496 93),(R Z5498 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R (R Z6542 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3427,Z7509,Z3427,Z3427⟩⟩,⟨⟨Z1019,Z5121,Z1019,Z1019⟩,⟨Z1733,(R Z5681 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z6818,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,(R (R Z7734 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R (R Z7750 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z1024,(R Z5130 u103 103),Z1024,Z1024⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6823,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4138,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1186,Z5258,Z1186,Z1186⟩,⟨Z1940,Z5907,Z1940,Z1940⟩,⟨(R Z2810 u56 56),Z6986,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4339 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R Z5373 u20 20),Z1368,Z1368⟩,⟨(R Z2162 u44 44),Z6248,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z7152 u44 44) u108 108),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4616,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6556,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R (R Z7532 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z7818 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1040,Z5159,Z1040,Z1040⟩,⟨Z1799,(R Z5725 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4188 u127 127),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5293,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1966,Z6020,Z1966,Z1966⟩,⟨(R u120 Z2889 120),Z7010,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z504,Z4430,Z504,Z504⟩,⟨Z1406,(R Z5401 u20 20),Z1406,Z1406⟩,⟨(R Z2210 u44 44),Z6408,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3205 u128 128),Z7248,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z830,Z4703,Z830,Z830⟩,⟨(R u93 Z1533 93),(R Z5550 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z6608,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3500,Z7597,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5195 u20 20),Z1108,Z1108⟩,⟨Z1830,Z5756,Z1830,Z1830⟩,⟨(R Z2678 u124 124),(R (R Z6910 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z305 8),Z4247,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1286 93),(R Z5328 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1998,Z6092,Z1998,Z1998⟩,⟨(R u60 Z2959 60),Z7057,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z557,Z4519,Z557,Z557⟩,⟨(R u76 Z1445 76),Z5445,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2300 45),Z6458,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z7325 u44 44) u108 108),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z923,Z5071,Z923,Z923⟩,⟨(R u93 Z1580 93),Z5599,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R (R Z7645 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1145,Z5223,Z1145,Z1145⟩,⟨Z1867,(R Z5810 u127 127),Z1867,Z1867⟩,⟨(R u120 Z2764 120),Z6963,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4294 u20 20),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1335,(R Z5350 u20 20),Z1335,Z1335⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6142 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z3006 60),(R (R Z7111 u44 44) u108 108),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4551 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5472 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R (R Z7377 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z969,(R Z5094 u103 103),Z969,Z969⟩,⟨Z1659,Z5653,Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3617,Z7691,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,(R (R Z7769 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z1028,Z5139,Z1028,Z1028⟩,⟨Z1756,(R Z5709 u103 103),Z1756,Z1756⟩,⟨Z2575,Z6831,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z182 76),Z4148,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1194,Z5262,Z1194,Z1194⟩,⟨Z1948,Z5964,Z1948,Z1948⟩,⟨(R u120 Z2867 120),Z6992,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4366 u127 127),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1380,(R Z5380 u20 20),Z1380,Z1380⟩,⟨Z2180,(R (R Z6266 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u60 Z3067 60),(R (R Z7156 u44 44) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z776,(R Z4626 u103 103),Z776,Z776⟩,⟨(R u29 Z1505 29),(R Z5524 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z6572,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,(R (R Z7548 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7823 u44 44) u108 108),Z35⟩,⟨(R u29 Z1050 29),(R Z5166 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1812 u103 103),(R (R Z5731 u103 103) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),Z6869,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z4202,Z283,Z283⟩,⟨Z1232,Z5305,Z1232,Z1232⟩,⟨Z1971,Z6055,Z1971,Z1971⟩,⟨Z2916,(R (R Z7016 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R Z533 u12 12),(R Z4466 u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1410,(R (R Z5411 u20 20) u127 127),Z1410,Z1410⟩,⟨Z2231,Z6418,Z2231,Z2231⟩,⟨Z3209,(R (R Z7258 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4708 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,(R Z5558 u127 127),Z1552,Z1552⟩,⟨(R u45 Z2398 45),Z6624,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3506,(R (R Z7613 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,(R (R Z5200 u20 20) u103 103),Z1119,Z1119⟩,⟨Z1845,(R Z5766 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2713 113),Z6921,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,(R Z4258 u20 20),Z314,Z314⟩,⟨Z1304,(R (R Z5332 u20 20) u103 103),Z1304,Z1304⟩,⟨Z2030,Z6114,Z2030,Z2030⟩,⟨Z2979,(R (R Z7061 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4524 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1453 76),Z5454,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2307 45),(R (R Z6468 u44 44) u108 108),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3323,Z7334,Z3323,Z3323⟩⟩,⟨⟨Z928,(R Z5075 u20 20),Z928,Z928⟩,⟨(R u93 Z1591 93),(R Z5607 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6704,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,(R (R Z7653 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z5233,Z1154,Z1154⟩,⟨Z1871,(R Z5830 u103 103),Z1871,Z1871⟩,⟨(R u120 Z2772 120),Z6971,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4310 u20 20) u127 127),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1352,(R (R Z5355 u20 20) u103 103),Z1352,Z1352⟩,⟨(R u45 Z2090 45),Z6152,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3041,(R (R Z7121 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R Z693 u16 16),Z4582,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),Z5479,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6525,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3395,(R (R Z7381 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z983,(R Z5101 u127 127),Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5657,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6756,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7709,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R (R Z7778 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1032,Z5143,Z1032,Z1032⟩,⟨Z1762,Z5715,Z1762,Z1762⟩,⟨(R u49 Z2586 49),Z6843,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4156,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1198,Z5272,Z1198,Z1198⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨(R u120 Z2873 120),Z6996,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4378,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1388,(R Z5385 u20 20),Z1388,Z1388⟩,⟨(R Z2184 u108 108),Z6288,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7227,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4647 u103 103) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1509 29),Z5532,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z6584,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3467,Z7568,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7830 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z5176,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),(R Z5737 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6892,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z4212,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u120 Z1240 120),(R Z5314 u20 20),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1975,Z6068,Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R (R Z7020 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z544 76),Z4494,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1414,Z5426,Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z6436,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3267 64),(R (R Z7273 u44 44) u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z883,(R Z5057 u20 20),Z883,Z883⟩,⟨(R u29 Z1556 29),(R (R Z5565 u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6636 u44 44) u108 108),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3531,Z7633,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,⟨Z1134,Z5208,Z1134,Z1134⟩,⟨Z1851,(R Z5782 u127 127),Z1851,Z1851⟩,⟨Z2734,Z6947,Z2734,Z2734⟩⟩,⟨⟨(R Z347 u72 72),(R Z4270 u20 20),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1315,(R (R Z5339 u20 20) u127 127),Z1315,Z1315⟩,⟨(R u8 Z2039 8),Z6124,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2993 u124 124),Z7097,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4531,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1469 29),Z5458,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6478,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,Z7341,Z3331,Z3331⟩⟩,⟨⟨Z933,(R Z5079 u20 20),Z933,Z933⟩,⟨Z1611,(R Z5625 u103 103),Z1611,Z1611⟩,⟨(R u113 Z2513 113),Z6723,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3585,Z7665,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z5240,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5845,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2776 120),Z6976,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4318,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1356,(R (R Z5362 u20 20) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6164,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7132,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4588 u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),(R (R Z5487 u103 103) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6536,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,Z7503,Z3417,Z3417⟩⟩,⟨⟨Z1016,Z5110,Z1016,Z1016⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5671 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R (R Z7715 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R (R Z7798 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1036,Z5155,Z1036,Z1036⟩,⟨Z1772,Z5719,Z1772,Z1772⟩,⟨(R u49 Z2590 49),Z6858,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z4172,Z244,Z244⟩,⟨Z1203,(R Z5284 u127 127),Z1203,Z1203⟩,⟨Z1962,(R (R Z6004 u44 44) u108 108),Z1962,Z1962⟩,⟨(R u120 Z2882 120),Z7003,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4404,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1395,(R (R Z5392 u20 20) u103 103),Z1395,Z1395⟩,⟨(R Z2188 u108 108),(R (R Z6374 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7233,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4671 u127 127),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1529 93),Z5537,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2384 45),Z6596,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3493,Z7573,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,(R Z5186 u127 127),Z1096,Z1096⟩,⟨Z1822,Z5745,Z1822,Z1822⟩,⟨(R u120 Z2661 120),Z6896,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4227,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,(R (R Z5319 u20 20) u103 103),Z1254,Z1254⟩,⟨Z1987,(R (R Z6076 u44 44) u108 108),Z1987,Z1987⟩,⟨Z2946,Z7041,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),Z4514,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5437,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2240 u108 108),Z6451,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3274 64),Z7315,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z908,Z5064,Z908,Z908⟩,⟨(R u29 Z1566 29),(R Z5586 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2476 80),Z6656,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3540,Z7638,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3833,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z5216,Z1140,Z1140⟩,⟨Z1860,Z5800,Z1860,Z1860⟩,⟨(R Z2756 u56 56),Z6956,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4276 u20 20),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,(R Z5343 u20 20),Z1327,Z1327⟩,⟨Z2067,Z6132,Z2067,Z2067⟩,⟨Z2997,Z7107,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4546,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),Z5464,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z6496,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z7363 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5087 u20 20) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5642 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2517 113),Z6736,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,(R (R Z7670 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4126 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1175,Z5249,Z1175,Z1175⟩,⟨Z1925,(R Z5856 u127 127),Z1925,Z1925⟩,⟨Z2785,Z6982,Z2785,Z2785⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4329,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1360,(R Z5366 u20 20),Z1360,Z1360⟩,⟨Z2145,Z6200,Z2145,Z2145⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7143,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z724,Z4602,Z724,Z724⟩,⟨(R u93 Z1497 93),Z5501,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R (R Z6543 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3428,(R (R Z7515 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z1020,Z5122,Z1020,Z1020⟩,⟨Z1735,(R (R Z5686 u103 103) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6819,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,(R (R Z7741 u44 44) u108 108),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R (R Z7751 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z1025,Z5132,Z1025,Z1025⟩,⟨Z1751,(R Z5701 u127 127),Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6826,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4142,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1190,Z5259,Z1190,Z1190⟩,⟨Z1943,Z5954,Z1943,Z1943⟩,⟨(R u120 Z2817 120),Z6987,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z455,Z4350,Z455,Z455⟩,⟨Z1369,(R (R Z5374 u20 20) u103 103),Z1369,Z1369⟩,⟨Z2170,Z6256,Z2170,Z2170⟩,⟨(R u60 Z3061 60),(R (R Z7153 u44 44) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z750,(R Z4618 u127 127),Z750,Z750⟩,⟨(R u29 Z1502 29),(R Z5520 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R (R Z7539 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R (R Z7819 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1041,Z5160,Z1041,Z1041⟩,⟨Z1800,(R Z5726 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z4194,Z267,Z267⟩,⟨Z1228,Z5296,Z1228,Z1228⟩,⟨Z1967,Z6024,Z1967,Z1967⟩,⟨(R (R u120 Z2890 120) u128 128),Z7011,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z510,Z4450,Z510,Z510⟩,⟨Z1407,(R (R Z5402 u20 20) u127 127),Z1407,Z1407⟩,⟨(R Z2212 u44 44),Z6412,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3206 u128 128),Z7249,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5551 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z6614,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,(R (R Z7598 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R Z5196 u20 20),Z1111,Z1111⟩,⟨Z1831,(R Z5760 u127 127),Z1831,Z1831⟩,⟨Z2681,Z6912,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z308 8),(R Z4250 u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1287 93),(R Z5329 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,Z6096,Z1999,Z1999⟩,⟨(R u60 Z2962 60),Z7058,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z564,Z4520,Z564,Z564⟩,⟨(R u76 Z1447 76),Z5448,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2302 45),Z6460,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,Z7327,Z3318,Z3318⟩⟩,⟨⟨Z925,(R Z5072 u127 127),Z925,Z925⟩,⟨(R u93 Z1581 93),Z5601,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6680,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3553,Z7646,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,Z5224,Z1146,Z1146⟩,⟨(R Z1868 u108 108),(R Z5816 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2768,(R (R Z6964 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z359 8),(R Z4296 u20 20),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1342,(R (R Z5351 u20 20) u127 127),Z1342,Z1342⟩,⟨Z2083,(R (R Z6144 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u60 Z3009 60),Z7115,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4552 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5473 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6512,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R (R Z7378 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z970,Z5096,Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5654,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R (R Z7698 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z7771,(R u1 Z18 1)⟩,⟨Z1029,(R Z5140 u103 103),Z1029,Z1029⟩,⟨Z1759,Z5710,Z1759,Z1759⟩,⟨(R u49 Z2576 49),(R (R Z6832 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z187 76),Z4150,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1195,Z5263,Z1195,Z1195⟩,⟨Z1949,Z5980,Z1949,Z1949⟩,⟨(R u120 Z2869 120),Z6993,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4367 u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1382,(R (R Z5381 u20 20) u127 127),Z1382,Z1382⟩,⟨Z2181,(R (R Z6268 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7181 u44 44) u108 108),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4631 u103 103),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1506 29),Z5526,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R (R Z6574 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3463,(R (R Z7549 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R (R Z7824 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R Z5170 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),Z5732,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z6888,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z4206,Z292,Z292⟩,⟨(R u120 Z1234 120),(R Z5306 u127 127),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1972,Z6056,Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4467 u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1411,(R (R Z5417 u20 20) u127 127),Z1411,Z1411⟩,⟨Z2232,(R (R Z6422 u44 44) u108 108),Z2232,Z2232⟩,⟨(R u64 Z3216 64),(R (R Z7265 u44 44) u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4730 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R Z5560 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z6630 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3527,(R (R Z7614 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R Z5203 u20 20),Z1124,Z1124⟩,⟨Z1847,(R (R Z5767 u103 103) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z6924,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,(R Z4260 u20 20),Z320,Z320⟩,⟨Z1307,(R Z5333 u20 20),Z1307,Z1307⟩,⟨Z2032,Z6118,Z2032,Z2032⟩,⟨Z2989,Z7083,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4526,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1456 76),Z5455,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2312 45),Z6470,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3324,Z7335,Z3324,Z3324⟩⟩,⟨⟨Z930,(R Z5076 u20 20),Z930,Z930⟩,⟨(R u93 Z1593 93),(R Z5616 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z6713,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,(R Z5234 u127 127),Z1155,Z1155⟩,⟨(R u45 Z1873 45),(R (R Z5831 u103 103) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2773 120),Z6972,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4312 u20 20) u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1353,(R Z5357 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z6154,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3045,Z7128,Z3045,Z3045⟩⟩,⟨⟨(R Z694 u16 16),Z4584,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5480 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6527,Z2329,Z2329⟩,⟨Z3397,(R (R Z7494 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z985,Z5103,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5658,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6766,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R (R Z7712 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R (R Z7779 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z1033,Z5146,Z1033,Z1033⟩,⟨Z1763,(R Z5716 u127 127),Z1763,Z1763⟩,⟨(R u49 Z2587 49),Z6848,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4159 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1199,(R Z5276 u127 127),Z1199,Z1199⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,⟨(R u120 Z2876 120),Z6997,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z491,Z4386,Z491,Z491⟩,⟨Z1390,(R Z5388 u20 20),Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z6354,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7229,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4656,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1510 29),Z5533,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z6586,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3488,Z7569,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z5177 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨Z2628,Z6893,Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z4218,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u120 Z1242 120),(R Z5316 u20 20),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1976,Z6070,Z1976,Z1976⟩,⟨(R u113 Z2934 113),Z7023,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z545 76),Z4496,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u60 Z1417 60),(R Z5430 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2237 u108 108),Z6440,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3268 64),(R (R Z7274 u44 44) u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z905 u20 20),Z5058,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1557 29),Z5567,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R (R Z6640 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3533,Z7634,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1135,Z5211,Z1135,Z1135⟩,⟨Z1854,(R Z5788 u127 127),Z1854,Z1854⟩,⟨Z2742,Z6948,Z2742,Z2742⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4271 u20 20),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,(R Z5340 u20 20),Z1321,Z1321⟩,⟨(R u8 Z2043 8),Z6126,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2994 u124 124),Z7098,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4534,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1472 29),Z5459,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z6480,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,Z7344,Z3333,Z3333⟩⟩,⟨⟨Z934,(R (R Z5080 u20 20) u103 103),Z934,Z934⟩,⟨(R u64 Z1624 64),(R Z5627 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2514 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R (R Z7667 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1169,Z5242,Z1169,Z1169⟩,⟨(R u109 Z1917 109),(R Z5846 u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6977,Z2778,Z2778⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4322,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1357,(R Z5363 u20 20),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6184,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3049 u124 124),Z7137,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4591 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1494 93),Z5488,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6538,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,(R (R Z7505 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z1017,(R Z5114 u127 127),Z1017,Z1017⟩,⟨Z1712,(R Z5672 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6809,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R (R Z7716 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R (R Z7799 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1037,(R Z5156 u127 127),Z1037,Z1037⟩,⟨Z1788,Z5720,Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z6860,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z4183,Z247,Z247⟩,⟨(R u8 Z1204 8),(R Z5287 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨(R u120 Z2885 120),Z7004,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4418 u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1396,(R (R Z5395 u20 20) u103 103),Z1396,Z1396⟩,⟨Z2189,(R (R Z6376 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3158,Z7235,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z819 80),(R Z4672 u127 127),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),Z5540,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R (R Z6602 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3495,Z7576,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,(R Z5192 u127 127),Z1101,Z1101⟩,⟨Z1824,(R Z5746 u127 127),Z1824,Z1824⟩,⟨(R u120 Z2666 120),Z6898,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨(R u29 Z1255 29),(R Z5322 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1989,Z6080,Z1989,Z1989⟩,⟨(R u60 Z2947 60),(R (R Z7046 u44 44) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z551,Z4515,Z551,Z551⟩,⟨Z1441,Z5438,Z1441,Z1441⟩,⟨Z2241,Z6452,Z2241,Z2241⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7320,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z920,(R Z5065 u103 103),Z920,Z920⟩,⟨(R u29 Z1567 29),Z5589,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6660,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3542,Z7641,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,Z5217,Z1142,Z1142⟩,⟨Z1863,(R Z5801 u127 127),Z1863,Z1863⟩,⟨(R Z2757 u56 56),Z6959,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4278 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1328,(R (R Z5344 u20 20) u103 103),Z1328,Z1328⟩,⟨(R u120 Z2068 120),Z6134,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2998 u124 124),Z7108,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4547,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5465 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6500,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3341,Z7364,Z3341,Z3341⟩⟩,⟨⟨(R Z960 u20 20),Z5090,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1644 80),Z5645,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2518 113),Z6737,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R (R Z7671 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R Z5250 u103 103),Z1180,Z1180⟩,⟨Z1931,(R Z5862 u127 127),Z1931,Z1931⟩,⟨Z2787,Z6983,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4334,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R Z5368 u20 20),Z1362,Z1362⟩,⟨Z2156,(R (R Z6208 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u60 Z3054 60),(R (R Z7145 u44 44) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4603,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5502 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,Z7517,Z3451,Z3451⟩⟩,⟨⟨Z1021,Z5125,Z1021,Z1021⟩,⟨Z1736,Z5688,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6820,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3647,Z7743,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3675,(R (R Z7752 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z1026,(R Z5137 u127 127),Z1026,Z1026⟩,⟨Z1753,(R Z5707 u127 127),Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z6829,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4146,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1191,(R Z5260 u103 103),Z1191,Z1191⟩,⟨Z1945,Z5956,Z1945,Z1945⟩,⟨(R u120 Z2820 120),Z6988,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨Z1370,(R Z5375 u20 20),Z1370,Z1370⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7154 u44 44) u108 108),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4619 u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),Z5521,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z6564,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,(R (R Z7546 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R (R Z7820 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1042,Z5163,Z1042,Z1042⟩,⟨Z1801,(R Z5727 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2612 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z4195,Z281,Z281⟩,⟨Z1229,(R Z5297 u127 127),Z1229,Z1229⟩,⟨Z1968,Z6030,Z1968,Z1968⟩,⟨(R (R u120 Z2891 120) u128 128),Z7013,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨Z1408,(R (R Z5407 u20 20) u127 127),Z1408,Z1408⟩,⟨Z2229,Z6414,Z2229,Z2229⟩,⟨(R Z3207 u128 128),(R (R Z7250 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4706 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5552,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2396 45),Z6616,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3503,(R (R Z7605 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5197 u20 20),Z1114,Z1114⟩,⟨Z1834,(R Z5762 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6914,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4251 u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 Z1292 93),(R Z5330 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,Z6102,Z2001,Z2001⟩,⟨Z2965,Z7059,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4522 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1450,Z5449,Z1450,Z1450⟩,⟨(R u45 Z2303 45),Z6462,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,Z7332,Z3319,Z3319⟩⟩,⟨⟨Z926,(R Z5073 u20 20),Z926,Z926⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6692,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,Z7650,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,(R Z5227 u103 103),Z1147,Z1147⟩,⟨(R Z1869 u108 108),(R (R Z5822 u103 103) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,Z6965,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z360 8),(R Z4306 u20 20),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1347,(R Z5352 u20 20),Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6146,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3015,Z7119,Z3015,Z3015⟩⟩,⟨⟨Z671,Z4554,Z671,Z671⟩,⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6516,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3392,(R (R Z7379 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z979,Z5097,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5655 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6754,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,Z7699,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R (R Z7776 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z1030,Z5141,Z1030,Z1030⟩,⟨Z1760,Z5711,Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z6833,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4154,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1196,Z5266,Z1196,Z1196⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,⟨(R u120 Z2870 120),(R (R Z6994 u44 44) u108 108),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4368 u127 127),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1383,(R (R Z5382 u20 20) u103 103),Z1383,Z1383⟩,⟨Z2182,Z6272,Z2182,Z2182⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7208 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4632 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),Z5527,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3464,(R (R Z7550 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R (R Z7825 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R (R Z5171 u103 103) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),Z5733,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6889,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z4210,Z293,Z293⟩,⟨(R u120 Z1236 120),(R Z5312 u127 127),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1973,Z6060,Z1973,Z1973⟩,⟨(R u113 Z2927 113),(R (R Z7018 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4470,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1412,(R Z5423 u103 103),Z1412,Z1412⟩,⟨Z2233,(R (R Z6424 u44 44) u108 108),Z2233,Z2233⟩,⟨Z3237,Z7269,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4731 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5561 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z6632 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3528,(R (R Z7615 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5206 u20 20),Z1128,Z1128⟩,⟨Z1848,(R Z5778 u127 127),Z1848,Z1848⟩,⟨(R u113 Z2719 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,(R Z4262 u20 20),Z340,Z340⟩,⟨Z1309,(R Z5335 u20 20),Z1309,Z1309⟩,⟨(R u8 Z2034 8),Z6120,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2990,(R (R Z7088 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4527,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1461 u124 124),(R Z5456 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2313 109),Z6472,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R (R Z7336 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z931,(R Z5077 u20 20),Z931,Z931⟩,⟨(R Z1604 u127 127),Z5620,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2511 113),Z6719,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,(R (R Z7660 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z5236,Z1158,Z1158⟩,⟨(R u45 Z1885 45),(R (R Z5837 u103 103) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2774 120),Z6974,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u8 Z369 8),Z4314,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1354,(R Z5358 u20 20),Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z6156,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7129,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4586 u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5482 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6528,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3399,Z7496,Z3399,Z3399⟩⟩,⟨⟨Z986,(R Z5107 u103 103),Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5662 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6770,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R (R Z7713 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R (R Z7780 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1034,(R Z5147 u127 127),Z1034,Z1034⟩,⟨Z1765,(R Z5717 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4170,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R Z5277 u103 103),Z1200,Z1200⟩,⟨Z1960,Z5998,Z1960,Z1960⟩,⟨(R u120 Z2878 120),Z7001,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4392 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1393,(R (R Z5389 u20 20) u127 127),Z1393,Z1393⟩,⟨(R Z2186 u108 108),Z6362,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7230,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z813 80),Z4667,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1527 93),(R Z5534 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z6588,Z2382,Z2382⟩,⟨Z3489,Z7570,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R Z5182 u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1819,Z5741,Z1819,Z1819⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6894 u44 44) u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4219,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u120 Z1245 120),(R Z5317 u20 20),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1983,Z6072,Z1983,Z1983⟩,⟨(R u113 Z2939 113),Z7025,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4510 u127 127),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u60 Z1420 60),Z5432,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2238 u108 108),Z6444,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R (R Z7275 u44 44) u108 108),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R Z906 u20 20),Z5059,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z5579,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6644 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3536,Z7635,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,Z5213,Z1138,Z1138⟩,⟨Z1856,(R (R Z5795 u103 103) u127 127),Z1856,Z1856⟩,⟨Z2754,(R (R Z6952 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4272 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,(R Z5341 u20 20),Z1322,Z1322⟩,⟨(R u8 Z2045 8),Z6128,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2995 u124 124),Z7099,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4535,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1473 29),Z5462,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6484,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3335,(R (R Z7346 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z936,(R Z5083 u20 20),Z936,Z936⟩,⟨(R Z1627 u16 16),(R (R Z5631 u103 103) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),Z6728,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R (R Z7668 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,Z5245,Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R Z5852 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z6979,Z2779,Z2779⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4326,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1358,(R Z5364 u20 20),Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6186,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7138 u44 44) u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4592 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1495 93),Z5489,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6540,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3424,Z7507,Z3424,Z3424⟩⟩,⟨⟨Z1018,Z5118,Z1018,Z1018⟩,⟨Z1723,(R Z5679 u127 127),Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,Z7733,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R (R Z7800 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1038,(R Z5157 u103 103),Z1038,Z1038⟩,⟨Z1789,Z5723,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6861,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4186 u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1209 8),(R Z5290 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1964,Z6012,Z1964,Z1964⟩,⟨(R (R u120 Z2887 120) u128 128),Z7007,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u76 Z500 76),Z4422,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1401,(R (R (R Z5396 u20 20) u103 103) u127 127),Z1401,Z1401⟩,⟨Z2204,Z6386,Z2204,Z2204⟩,⟨(R u64 Z3169 64),Z7240,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4676,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5541 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z6604 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3496,(R (R Z7581 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,(R Z5193 u20 20),Z1102,Z1102⟩,⟨Z1825,(R Z5752 u127 127),Z1825,Z1825⟩,⟨(R u120 Z2667 120),Z6899,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u8 Z302 8),Z4235,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1278,(R Z5325 u20 20),Z1278,Z1278⟩,⟨Z1994,Z6084,Z1994,Z1994⟩,⟨(R u60 Z2949 60),Z7054,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z554,Z4516,Z554,Z554⟩,⟨(R u76 Z1442 76),Z5441,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2297 45),Z6454,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7323,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z921,Z5067,Z921,Z921⟩,⟨(R u29 Z1568 29),Z5593,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),Z6664,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3543,Z7643,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1143,Z5220,Z1143,Z1143⟩,⟨(R Z1865 u108 108),(R Z5806 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2762 120),Z6961,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4280 u20 20),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1329,(R Z5345 u20 20),Z1329,Z1329⟩,⟨(R u120 Z2070 120),Z6136,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2999,Z7109,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4548,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z5468,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6504,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,Z7368,Z3351,Z3351⟩⟩,⟨⟨Z962,Z5091,Z962,Z962⟩,⟨(R u80 Z1649 80),(R Z5646 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2519 113),Z6738,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,Z7688,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,⟨Z1181,Z5253,Z1181,Z1181⟩,⟨Z1936,(R Z5868 u127 127),Z1936,Z1936⟩,⟨Z2807,Z6984,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z420 1),Z4336,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1363,(R Z5371 u20 20),Z1363,Z1363⟩,⟨(R Z2157 u44 44),Z6228,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3056 60),Z7149,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4604,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5508 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6548,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,Z7520,Z3452,Z3452⟩⟩,⟨⟨Z1022,(R Z5126 u127 127),Z1022,Z1022⟩,⟨Z1737,Z5693,Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6821,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3649,(R (R Z7748 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29822 ok29822)
