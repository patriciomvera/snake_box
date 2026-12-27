import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s13298 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 16308953267) (lf 1071986469458493610) (lf 7379472335485979164702)) (node (lf 42334217805837) (lf 1564843) (lf 2007277) (lf 1605700)) (node (lf 954862087049461892) (lf 4899528713) (lf 10603749406) (lf 954862087049461892)) (node (lf 31338833174537) (lf 8120885321) (lf 117658348077086) (lf 31338833174537))) (node (node (lf 13221568645) (lf 9002857884217955877012) (lf 8523735087) (lf 1114120)) (node (lf 7527046286980976582788) (lf 4362592303) (lf 3490065) (lf 108864805060676)) (node (lf 1286173) (lf 13758980235) (lf 85770363232284) (lf 1286173)) (node (lf 828755251310133384) (lf 106994141370981130044981282) (lf 112161729380396) (lf 828755251310133384))) (node (node (lf 11208417415) (lf 135801968418983) (lf 16309182643) (lf 9076473702282449567758)) (node (lf 783713206245908618) (lf 175926223011896) (lf 3440961) (lf 783713206245908618)) (node (lf 10604478608) (lf 1728595) (lf 100065222246416) (lf 10604478608)) (node (lf 11068532865973856059428) (lf 15906676901) (lf 12080578612) (lf 11068532865973856059428))) (node (node (lf 900812294115631238) (lf 35737953542185) (lf 66528440148023) (lf 135249997512726)) (node (lf 12013723795) (lf 8412634141899923931268) (lf 3457393) (lf 12013723795)) (node (lf 8412526040113556504708) (lf 134154714497172) (lf 10469507100) (lf 8412526040113556504708)) (node (lf 96218744414351) (lf 66528037642281) (lf 1032256) (lf 96218744414351)))) (node (node (node (lf 1335429) (lf 101716973740197) (lf 62129722466349) (lf 783713204634501150)) (node (lf 112710479093899) (lf 4362575917) (lf 1720444884563509310) (lf 1949806)) (node (lf 10256777044238822162438) (lf 128106595147973) (lf 12215148598) (lf 10256777044238822162438)) (node (lf 57728185999397) (lf 189124053729352) (lf 94569274638376) (lf 57728185999397))) (node (node (lf 11074183301) (lf 65424767508519) (lf 16040935598) (lf 101164197019656)) (node (lf 3154255887) (lf 8523341879) (lf 3473693) (lf 127556637229126)) (node (lf 10537312397) (lf 12249124504285601153036) (lf 98963563241524) (lf 10537312397)) (node (lf 1044936279962468488) (lf 1925351) (lf 98967723868206) (lf 1044936279962468488))) (node (node (lf 40134926016521) (lf 7010591510958326464662) (lf 16443662549) (lf 127552879132686)) (node (lf 9346855575561) (lf 1614019) (lf 3260741) (lf 9346855575561)) (node (lf 1466531) (lf 14295916691) (lf 116557896908816) (lf 1466531)) (node (lf 103915460010125) (lf 16040927463) (lf 112162400469046) (lf 103915460010125))) (node (node (lf 13624254603) (lf 101717107974313) (lf 135805928259798) (lf 127554355527716)) (node (lf 1220629) (lf 127008023060679) (lf 3416479) (lf 1220629)) (node (lf 127005338443943) (lf 7986667591) (lf 117658213859356) (lf 127005338443943)) (node (lf 131403384938639) (lf 128108608430249) (lf 13691125836) (lf 131403384938639)))) (node (node (node (lf 1335435) (lf 134702591025317) (lf 15906676941) (lf 963882478899740748)) (node (lf 112711552868493) (lf 12685058221) (lf 3449251) (lf 108863999754296)) (node (lf 100615985488007) (lf 127556839325892) (lf 917539) (lf 100615985488007)) (node (lf 92919941079177) (lf 6241820701) (lf 112161460944936) (lf 92919941079177))) (node (node (lf 1543626759) (lf 101717107957911) (lf 202317723713640) (lf 108860778528776)) (node (lf 3154370575) (lf 12819292335) (lf 3490079) (lf 134155988795496)) (node (lf 1288081174635470870) (lf 130305886822541) (lf 10939727984) (lf 1288081174635470870)) (node (lf 11745468587) (lf 1925283) (lf 112161863598126) (lf 11745468587))) (node (node (lf 110512261111943) (lf 9076653869361651826838) (lf 16443547829) (lf 130851414065166)) (node (lf 79724190736521) (lf 97926681079912863791333380) (lf 3391835) (lf 79724190736521)) (node (lf 95119098552453) (lf 8929188018558074372242) (lf 9664708624) (lf 95119098552453)) (node (lf 1062952877763674276) (lf 16577847527) (lf 12214796342) (lf 1062952877763674276))) (node (node (lf 909820592747806859) (lf 516157) (lf 1112522164304265398) (lf 1359910)) (node (lf 99516339626131) (lf 1035937878814244998) (lf 3473791) (lf 99516339626131)) (node (lf 6715398561535624495238) (lf 118211661586583) (lf 92369580261406) (lf 6715398561535624495238)) (node (lf 1071961176664260750) (lf 1049465172316979368) (lf 14227996756) (lf 1071961176664260750)))) (node (node (node (lf 1409392645) (lf 6936804533563976614036) (lf 1957999) (lf 90169080578056)) (node (lf 112711552966797) (lf 1548461) (lf 3260681) (lf 134152767569976)) (node (lf 963857191810515078) (lf 127556839309448) (lf 1032227) (lf 963857191810515078)) (node (lf 101716168319113) (lf 1040479) (lf 95669054717996) (lf 101716168319113))) (node (node (lf 13355786375) (lf 101717107859607) (lf 16443662547) (lf 1146892)) (node (lf 96217938911367) (lf 1441187619047702584) (lf 3359035) (lf 9076897090125446414440)) (node (lf 104464276177038) (lf 129756131000460) (lf 92368640737296) (lf 104464276177038)) (node (lf 15772016811) (lf 16443580645) (lf 11677974574) (lf 15772016811))) (node (node (lf 110512261177481) (lf 66524279136309) (lf 66528440377399) (lf 101165136543766)) (node (lf 79724123619464) (lf 117111478853765) (lf 3260777) (lf 79724123619464)) (node (lf 6641602578041397330052) (lf 134704470319301) (lf 94568469331996) (lf 6641602578041397330052)) (node (lf 1062952877763625100) (lf 16577781927) (lf 14227767360) (lf 1062952877763625100))) (node (node (lf 24740957921293) (lf 1564861) (lf 8121131113) (lf 135251071254566)) (node (lf 117110136283269) (lf 4899528773) (lf 9664225296) (lf 117110136283269)) (node (lf 1384489) (lf 135254360342678) (lf 10603724830) (lf 1384489)) (node (lf 12282405043) (lf 16040960235) (lf 14362329174) (lf 12282405043))))) (node (node (node (node (lf 1106053) (lf 16308920467) (lf 1941613) (lf 7895981169550786134046)) (node (lf 95117487743115) (lf 1466539) (lf 1941693) (lf 1622086)) (node (lf 954862087519248516) (lf 7047028805) (lf 11275624488) (lf 954862087519248516)) (node (lf 57728185999399) (lf 8120868937) (lf 10604118046) (lf 57728185999399))) (node (node (lf 10000375941) (lf 9002857885867424645268) (lf 16040935654) (lf 127552476479496)) (node (lf 1171471) (lf 4362592287) (lf 3277079) (lf 8560181070686570725444)) (node (lf 1279055281468375052) (lf 15772246155) (lf 92366493474856) (lf 1279055281468375052)) (node (lf 1044936279962468516) (lf 1892581) (lf 11543642156) (lf 1044936279962468516))) (node (node (lf 13355901063) (lf 105015642742935) (lf 1108019665060905138) (lf 90169483231246)) (node (lf 783713206245908614) (lf 565315) (lf 3473729) (lf 783713206245908614)) (node (lf 1351843) (lf 7718215763) (lf 9664200720) (lf 1351843)) (node (lf 11068532865973856059404) (lf 16443547845) (lf 12080627764) (lf 11068532865973856059404))) (node (node (lf 900812294115631236) (lf 66524816023605) (lf 69826975031351) (lf 91270471270436)) (node (lf 14161207443) (lf 8412670170696942895236) (lf 3482023) (lf 14161207443)) (node (lf 1368103) (lf 1098995421161226388) (lf 109961632350236) (lf 1368103)) (node (lf 131403384971431) (lf 62129453998121) (lf 13422690376) (lf 131403384971431)))) (node (node (node (lf 1138823) (lf 99517816152213) (lf 15906726093) (lf 7896125284738862252062)) (node (lf 112711552835723) (lf 4362575901) (lf 1720444884026638398) (lf 1998964)) (node (lf 100615985488019) (lf 110514274869385) (lf 1335360) (lf 100615985488019)) (node (lf 57727112224777) (lf 1558297154291384394) (lf 98967321215016) (lf 57727112224777))) (node (node (lf 13221666949) (lf 65424767508503) (lf 16040902830) (lf 7305793433487435923464)) (node (lf 2080497675) (lf 4228243487) (lf 3490077) (lf 130855172161606)) (node (lf 12684861581) (lf 130305886871749) (lf 100066497790006) (lf 12684861581)) (node (lf 1044936279962452104) (lf 1990887) (lf 100067235512366) (lf 1044936279962452104))) (node (node (lf 9740205152082650513412) (lf 9076653869361651925158) (lf 16443662517) (lf 101164599672846)) (node (lf 149534722342924) (lf 1630403) (lf 3457357) (lf 149534722342924)) (node (lf 1351717) (lf 16309215443) (lf 117657408552976) (lf 1351717)) (node (lf 130304812884133) (lf 16577798375) (lf 116560447045686) (lf 130304812884133))) (node (node (lf 11476787339) (lf 12416630964) (lf 135805928259766) (lf 134151425392676)) (node (lf 46731190509587) (lf 118210990497927) (lf 3359103) (lf 46731190509587)) (node (lf 100616656707719) (lf 5839052823) (lf 10469900316) (lf 100616656707719)) (node (lf 855780147877691534) (lf 128108474212521) (lf 13691191372) (lf 855780147877691534)))) (node (node (node (lf 7158066364012550996100) (lf 103915996881045) (lf 15906676909) (lf 76974940848136)) (node (lf 95118293049477) (lf 12685058205) (lf 3482023) (lf 127555697705016)) (node (lf 118208171532423) (lf 110514207752328) (lf 1335408) (lf 118208171532423)) (node (lf 128104447402149) (lf 6241755165) (lf 11275206696) (lf 128104447402149))) (node (node (lf 9597689991) (lf 135802102669491) (lf 202317723697256) (lf 127552476479496)) (node (lf 96216999387275) (lf 12819292319) (lf 3457325) (lf 135255500439656)) (node (lf 1288081174635470862) (lf 129756131049668) (lf 8053981251) (lf 1288081174635470862)) (node (lf 11611234443) (lf 8929278100447367282850) (lf 117659421818926) (lf 11611234443))) (node (node (lf 92918464454789) (lf 9076653868811560468630) (lf 16443416757) (lf 135249460641806)) (node (lf 9731956877) (lf 117111747322053) (lf 3318163) (lf 9731956877)) (node (lf 125905692598437) (lf 1744981) (lf 7379472327789397770256) (lf 125905692598437)) (node (lf 1062944631225090188) (lf 16040911047) (lf 12214845494) (lf 1062944631225090188))) (node (node (lf 1155085) (lf 499755) (lf 8121147509) (lf 127554489745446)) (node (lf 117110136283283) (lf 8486466154191170060422) (lf 3506559) (lf 117110136283283)) (node (lf 8486285992611741450374) (lf 135804116066455) (lf 94568603549726) (lf 8486285992611741450374)) (node (lf 1071961176664227982) (lf 1049465172316979368) (lf 14228111444) (lf 1071961176664227982)))) (node (node (node (lf 9463472261) (lf 9002857885867424759972) (lf 8523751535) (lf 91268592222216)) (node (lf 6346382602072256233604) (lf 1548445) (lf 3293449) (lf 9003056044246666379320)) (node (lf 963870386419851410) (lf 1663051) (lf 1335422) (lf 963870386419851410)) (node (lf 128105521160357) (lf 778271) (lf 100067101294636) (lf 128105521160357))) (node (node (lf 10134610055) (lf 135802102669479) (lf 16443662515) (lf 101164465455116)) (node (lf 6420178585566483398790) (lf 1441187619047702584) (lf 3350935) (lf 6420178585566483398790)) (node (lf 1302685) (lf 5033746447) (lf 94567664025616) (lf 1302685)) (node (lf 15771984011) (lf 15638241477) (lf 100067638165556) (lf 15771984011))) (node (node (lf 756683911430455428) (lf 35737953558569) (lf 69827109511255) (lf 1228822)) (node (lf 1543675923) (lf 117111747289221) (lf 3309929) (lf 1543675923)) (node (lf 8412526040113757855906) (lf 134704470204565) (lf 95667980976156) (lf 8412526040113757855906)) (node (lf 61026049777679) (lf 15503777959) (lf 14362001472) (lf 61026049777679))) (node (node (lf 42333143965709) (lf 1548467) (lf 8121131065) (lf 1507384)) (node (lf 810733704834072708) (lf 57729259987013) (lf 10940022812) (lf 810733704834072708)) (node (lf 31338833174565) (lf 135254360244374) (lf 109961766567966) (lf 31338833174565)) (node (lf 12148170899) (lf 15906726091) (lf 983152) (lf 12148170899))))) (node (node (node (node (lf 1138821) (lf 8929043885775664726162) (lf 62129722712109) (lf 774706005379743774)) (node (lf 112709673787531) (lf 104466222563498) (lf 16376496316) (lf 1900648)) (node (lf 1237015) (lf 4899512329) (lf 11544059948) (lf 1237015)) (node (lf 57727112241161) (lf 189121772027976) (lf 10604183582) (lf 57727112241161))) (node (node (lf 11074117765) (lf 1499191) (lf 131407344877742) (lf 130851011411976)) (node (lf 25840603766799) (lf 8523358271) (lf 3375389) (lf 127556503011396)) (node (lf 1279072875734867988) (lf 1053954476615417994) (lf 95668451278894) (lf 1279072875734867988)) (node (lf 1044928033423917192) (lf 1925349) (lf 11543707692) (lf 1044928033423917192))) (node (node (lf 13356032135) (lf 135802505322663) (lf 2007157) (lf 91268994875406)) (node (lf 783713206178758790) (lf 581699) (lf 3506497) (lf 783713206178758790)) (node (lf 1368227) (lf 14430150867) (lf 109960827043856) (lf 1368227)) (node (lf 95119232770189) (lf 16443547813) (lf 12214337590) (lf 95119232770189))) (node (node (lf 9597722763) (lf 66524279119913) (lf 135805995245751) (lf 101166076067876)) (node (lf 14161436819) (lf 8412670172895966150788) (lf 3391859) (lf 14161436819)) (node (lf 100617059377319) (lf 134154714382484) (lf 112160655638556) (lf 100617059377319)) (node (lf 105015105872015) (lf 108807751488355205487591464) (lf 13422805064) (lf 105015105872015)))) (node (node (node (lf 1204359) (lf 134702322573477) (lf 15906726061) (lf 963857190132301854)) (node (lf 95117487743109) (lf 4094074909) (lf 3260675) (lf 2015350)) (node (lf 118208171532435) (lf 128106595147913) (lf 548928) (lf 118208171532435)) (node (lf 57728185999369) (lf 1728715) (lf 100066832859176) (lf 57728185999369))) (node (node (lf 13221798021) (lf 65424633258007) (lf 62129856946281) (lf 107761266884616)) (node (lf 25840603750407) (lf 8523341871) (lf 3359007) (lf 135253218738246)) (node (lf 103364630315148) (lf 112713566560397) (lf 100063074869302) (lf 103364630315148)) (node (lf 1400875) (lf 1892515) (lf 11677466670) (lf 1400875))) (node (node (lf 92918464454791) (lf 9076653869361651925142) (lf 134706483601589) (lf 9076689875064563744782)) (node (lf 149534722342920) (lf 1663171) (lf 3457359) (lf 149534722342920)) (node (lf 29140078370853) (lf 14430134419) (lf 9664593936) (lf 29140078370853)) (node (lf 130303739076749) (lf 15638257863) (lf 117659958689846) (lf 130303739076749))) (node (node (lf 13624270987) (lf 12416630952) (lf 135805928128694) (lf 101166210285606)) (node (lf 46731190509573) (lf 127007083520135) (lf 3383707) (lf 46731190509573)) (node (lf 100617059360903) (lf 7986667543) (lf 10469965852) (lf 100617059360903)) (node (lf 1071961176664260774) (lf 128108541542600) (lf 13691240524) (lf 1071961176664260774)))) (node (node (node (lf 1089541) (lf 134702859460773) (lf 130307497500845) (lf 78074452492296)) (node (lf 112710479093893) (lf 1548469) (lf 3514795) (lf 129754720993336)) (node (lf 118209782210711) (lf 1044945627757707400) (lf 917571) (lf 118209782210711)) (node (lf 101716168335497) (lf 8523604055) (lf 11275272232) (lf 101716168335497))) (node (node (lf 10134560903) (lf 105015777091735) (lf 13651122103080490516530) (lf 129751499767816)) (node (lf 96216999387271) (lf 12819226783) (lf 3457327) (lf 134156391448686)) (node (lf 10671546511) (lf 112713499443340) (lf 85771570872336) (lf 10671546511)) (node (lf 15772000427) (lf 1876069) (lf 11677859886) (lf 15772000427))) (node (node (lf 110510650499205) (lf 1515577) (lf 1103514964915290292) (lf 1212436)) (node (lf 9731956873) (lf 125907840344261) (lf 3514795) (lf 9731956873)) (node (lf 99517145063557) (lf 7852433477) (lf 86871887822876) (lf 99517145063557)) (node (lf 1062952877763674252) (lf 16040911015) (lf 13422362688) (lf 1062952877763674252))) (node (node (lf 24740957888523) (lf 516139) (lf 8121147497) (lf 130853024677926)) (node (lf 99516339626117) (lf 1035945575395639430) (lf 3539327) (lf 99516339626117)) (node (lf 8486322021408760414342) (lf 135254360342726) (lf 95668115193886) (lf 8486322021408760414342)) (node (lf 8781505959233624260750) (lf 128108541313192) (lf 14362214486) (lf 8781505959233624260750)))) (node (node (node (lf 10000343173) (lf 9002857885867424759956) (lf 69826572574767) (lf 101164197019656)) (node (lf 7526974222789667537028) (lf 1564735) (lf 3408145) (lf 9076843020541638803512)) (node (lf 963870385950048390) (lf 630859) (lf 1032259) (lf 963870385950048390)) (node (lf 128104447385737) (lf 8523603999) (lf 11543248940) (lf 128104447385737))) (node (node (lf 11208351879) (lf 135802102669463) (lf 16577880275) (lf 127552744914956)) (node (lf 711647915559436422) (lf 175926223028284) (lf 3375425) (lf 711647915559436422)) (node (lf 1302673) (lf 1504262754990112838) (lf 95667175669776) (lf 1302673)) (node (lf 8633859947400709554314) (lf 15638241445) (lf 12080119860) (lf 8633859947400709554314))) (node (node (lf 900799099506311300) (lf 66524816023607) (lf 69827109511223) (lf 135249997512726)) (node (lf 10134659219) (lf 8412670172896167502018) (lf 3285391) (lf 10134659219)) (node (lf 8412490009117514285188) (lf 134154714497220) (lf 98966515908636) (lf 8412490009117514285188)) (node (lf 11142328850567594852390) (lf 1908841) (lf 917568) (lf 11142328850567594852390))) (node (node (lf 42334217707533) (lf 1548459) (lf 8121032761) (lf 127555697705016)) (node (lf 954848892909928580) (lf 40136939708425) (lf 10469531676) (lf 954848892909928580)) (node (lf 22542605918217) (lf 1108003719927611542) (lf 112160789856286) (lf 22542605918217)) (node (lf 16308936883) (lf 15906726059) (lf 1032304) (lf 16308936883))))) (node (node (node (node (lf 1204357) (lf 93091568025198314593337380) (lf 62129722662957) (lf 7895990176750040891422)) (node (lf 95118293049483) (lf 4362575925) (lf 1720444884563640414) (lf 1933420)) (node (lf 47832447049751) (lf 7047028745) (lf 11678277678) (lf 47832447049751)) (node (lf 31338833158153) (lf 189124053745736) (lf 10604232734) (lf 31338833158153))) (node (node (lf 13221601413) (lf 31339772698647) (lf 131407344877742) (lf 134149546344456)) (node (lf 2080514063) (lf 4228309023) (lf 3391773) (lf 130855037943876)) (node (lf 1279072875734867980) (lf 1679437) (lf 95665028358190) (lf 1279072875734867980)) (node (lf 8560118005452542083208) (lf 1876131) (lf 11543756844) (lf 8560118005452542083208))) (node (node (lf 7305658333200028598407) (lf 135801968320663) (lf 66528306159701) (lf 1163278)) (node (lf 1187857) (lf 614467) (lf 3522881) (lf 1187857)) (node (lf 1400995) (lf 16309199059) (lf 112159850332176) (lf 1400995)) (node (lf 130303739125925) (lf 15369543845) (lf 109963377180726) (lf 130303739125925))) (node (node (lf 11476770955) (lf 66524816023593) (lf 135805189939383) (lf 1343524)) (node (lf 945853788350218387) (lf 1630279) (lf 3424633) (lf 945853788350218387)) (node (lf 96218610196615) (lf 1761367) (lf 116558702215196) (lf 96218610196615)) (node (lf 131404458746023) (lf 108807751488355205353373736) (lf 117661435084876) (lf 131404458746023)))) (node (node (node (lf 1204363) (lf 101716973625493) (lf 130307900154029) (lf 86869875294238)) (node (lf 112709673787525) (lf 4094009373) (lf 3326211) (lf 135255500439656)) (node (lf 118209782145171) (lf 128106595131529) (lf 13691543628) (lf 118209782145171)) (node (lf 101716168335525) (lf 1720522) (lf 11274813480) (lf 101716168335525))) (node (node (lf 1006706695) (lf 65424633159703) (lf 202317723713644) (lf 8560172030501967134728)) (node (lf 2080497671) (lf 8523341855) (lf 3473695) (lf 130857453863016)) (node (lf 1302559) (lf 130305886871693) (lf 7516741696) (lf 1302559)) (node (lf 3154485291) (lf 1990891) (lf 109962840309806) (lf 3154485291))) (node (node (lf 110510650499207) (lf 9076626847213796245654) (lf 16443547861) (lf 127552879132686)) (node (lf 149534722326536) (lf 1728707) (lf 3277145) (lf 149534722326536)) (node (lf 99517413531813) (lf 16309182611) (lf 9664659472) (lf 99517413531813)) (node (lf 846771849111306380) (lf 15638257831) (lf 12214730806) (lf 846771849111306380))) (node (node (lf 13624500363) (lf 12416614568) (lf 135805122822326) (lf 107763280150566)) (node (lf 46732801187861) (lf 963880284776317062) (lf 3408255) (lf 46732801187861)) (node (lf 127005875364007) (lf 135804116164807) (lf 10470015004) (lf 127005875364007)) (node (lf 1071952929991475342) (lf 128108541542568) (lf 117661971955796) (lf 1071952929991475342)))) (node (node (node (lf 1409359877) (lf 134702322458773) (lf 15906480301) (lf 78074452492296)) (node (lf 112711552835717) (lf 12684992669) (lf 3547567) (lf 130854232637496)) (node (lf 118209782145159) (lf 127556839325832) (lf 1335416) (lf 118209782145159)) (node (lf 128104447402121) (lf 6376054815) (lf 11275321384) (lf 128104447402121))) (node (node (lf 11208302727) (lf 135802505339063) (lf 16577896691) (lf 130851011411976)) (node (lf 96217938911371) (lf 1441187619047702584) (lf 3391797) (lf 135255903092846)) (node (lf 12819095695) (lf 129756131049612) (lf 86871082516496) (lf 12819095695)) (node (lf 11745452171) (lf 15906709733) (lf 11677925422) (lf 11745452171))) (node (node (lf 110512261111941) (lf 35737953558581) (lf 2023543) (lf 91269531746326)) (node (lf 9731940489) (lf 112713432342661) (lf 3342691) (lf 9731940489)) (node (lf 99517413499013) (lf 7852433429) (lf 92369446043676) (lf 99517413499013)) (node (lf 8707709974640019669132) (lf 16577781959) (lf 13690830912) (lf 8707709974640019669132))) (node (node (lf 42333143932939) (lf 1414164371881738282) (lf 8121147449) (lf 134151559610406)) (node (lf 117110136348821) (lf 1646665) (lf 10939924496) (lf 117110136348821)) (node (lf 8486322024707295297670) (lf 118211594469526) (lf 100066161770526) (lf 8486322024707295297670)) (node (lf 3691421747) (lf 128108407095464) (lf 14362280022) (lf 3691421747)))) (node (node (node (lf 11074084997) (lf 9002839869819446395028) (lf 7584210991) (lf 107761266884616)) (node (lf 7527046286980976582794) (lf 4362592311) (lf 3457297) (lf 9076897063737167347768)) (node (lf 963870386419851398) (lf 15772262603) (lf 85769423708188) (lf 963870386419851398)) (node (lf 128105521160329) (lf 843877) (lf 109962706092076) (lf 128105521160329))) (node (node (lf 13355835527) (lf 100617327796375) (lf 16577880243) (lf 7305586271203111387150)) (node (lf 783705509597364358) (lf 175926223028280) (lf 3408193) (lf 783705509597364358)) (node (lf 1286289) (lf 1504262754990112782) (lf 98965710602256) (lf 1286289)) (node (lf 1417261) (lf 15906676933) (lf 12080513076) (lf 1417261))) (node (node (lf 900812293645844612) (lf 66524279136297) (lf 66528440279095) (lf 108861718052886)) (node (lf 14161191059) (lf 7822338331541218279556) (lf 3375473) (lf 14161191059)) (node (lf 8412526037914533249156) (lf 117112082825364) (lf 100066027552796) (lf 8412526037914533249156)) (node (lf 11142328850567594852366) (lf 66528037642313) (lf 983104) (lf 11142328850567594852366))) (node (node (lf 42333143932933) (lf 1564851) (lf 13872496543863466164280) (lf 135252279214136)) (node (lf 954862087519248530) (lf 7047028807) (lf 10940039198) (lf 954862087519248530)) (node (lf 57727112241189) (lf 8120885333) (lf 116558836432926) (lf 57727112241189)) (node (lf 12282388627) (lf 16040943819) (lf 1032312) (lf 12282388627))))))
set_option maxRecDepth 524288 in
private def p13298 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf842194779868a0dda19fc31d067d06660cc87788f2b02440ea442f885e122a361c2af0d8612223c9c42109151e4624584cd067d1e3e23184888f1b0c941c7478b82ca07aa3c4c53d016214da3c3c01f02b91e1603280d3017d1d4e01f8752875f0eac1d7476b878e00b43b54041808208e40ba421780520f1410b815e85bf009c16f4783878e00b417242cd80d20b323a1c0d30e8513a601584e88edb064c3b6420f841e057a3c0c3b907d91dfe18f8400849b07e4126417387b605ca3bec0d700c11dee1e2815e8ef3007c02f477781220ce23bac03700bd1dce00d805c8ee30f241f6476f803e074a3b6c3cf077a1dae0ba817302be1b340ae4769878e057a3b3c28103a91d961e3815c85e300e41784763803e016a080c00f02011d86159824c8ebf0d3c21f80e68ebb06e41d9406780ce06f23aac3c90e7b0edc1f74735806a016a392c3d305e908c6118811c8d6310dc39a40f381e6039a265c06901390c361e5830c87e3132c33243e7871a0cd21f2c19707e10e7e1f3839f07c913a61ad849a89cb0c8403844e38506094a26bc3bf05c113463738734899719a40c1866281c71b3c07144c782861ac215fc28f057d12ee011875485930b24263448f8976123a24fc4e309951236271849e886b13a421a438b89d20e2a21ac4e508690e8626b83a0871713441c54001891a0002247c48f00010b2e01a874884470b2c1114177828a05da390c1430e790b36166872482070e6c081471782861c5a1a8c2c90e4102ee01e80ba837b051c0de4173828a05ca192c2cd064905860a1816082bf050c0af415b8286056a0aec14302b905c60a2817085bf0b2416f42e585920b92179c2cb05e508160a48204859f0b3c1a842e185920b8216ec2c905b91bce02286f28e1b0b2438641d9868a0dd20e9c1d304fa07623adc30b0e091d66010830b00bd1d5e01c87048eab04a407dc0fb001e026a3a9c3d30e091bf61df86fc8d9b0ac4366475186420cda3a7c05b000a02fa39ac3d108d11c7601a80d50e391bd636982b681c710e41c780e306a1091e0208145048e1cd2025c12901f5005e00b804a89db00fc17a44b9808a1bd213bc4ed097209da26ec3cd09b90c3621b846885e30b2c1e6830d05e1047e0a2811e8e9b007402d42e385920b8a3a5c38d06e91d2600d80d700b51bf616480270df908f611e826c8e8f04a40a0474586920e3a3a1c13501791bf619882e08de30cb41c744dd87761372122c36f071d09061208245050905d60a2817487e70f3418483bb07e5137618483ec814304a401180a0875f0ebc21244d3808a1bf2263c43707860eca24dc2c9098d0946269849a849f093c13f82508947000c08c427b89ba128a111c03f05e1087e111827b043d047e02286f08237047c006811a8e83098439f4159828600940ac473f8b82099c2de44b389c612ca39ec3c702c108de032809a846708dc119828482ef0acc15a81768d630b241e3816101e203dc009808905c91a5e158824888f311e434b86b08e770e8c1d284248d6311e4349469788f61ac234ac6930d2e10b434a46998152107c32844b5896a077a23cc47d08f21a62237c4370dc911b623683ab08dd1a1e3438689085a1a1239cc4810e651cde0a2873587b205da399c68b08f21a12230c46108b6174a398c06501391cbe1a384428e4703ec1b040bd80ca02f2347c7230d1d1cb60a381b300251a7e23c847d0d3d1cae0fc82848e5300ac07e44e7828a0f541d9449187920fba168c49109cd0b0e16182d08e4f152c2a081070a6d10e621c838e8143037407e409f813e0014050444985a60cd2081c2ab016204ca07fc44f08920eca031c0ff000e040a030c06300060182392c3ff06491a3e33e84770d1d1c8e23e84750cfd1c861dd82dc8e3f0d641c740bb80d6078405d471d826a046400780bc8e370804142471983f2092a38bc2950532058238ac2890d7d1c4e1648143005a004a388c345071d1c3e0d881ce8e1b0f1c01682e08e170f3438247098052085c08044cf89ba133a383c06d01790bbe16582ee8e0b0b2c178470387a60f6c0f646fd85961bf2380c41903e11b2624984ae899b1b2426646ff87f2108a37ec3db05e11bee2bc813b0ac11be60a881ce8def06c40f842f585960bd237ac2cb07b60bd2379c14507b605da305c13b0c151bc61ed81748927124c26646ef880610ca217c4df085d1bb61e886e708d51bae1e884228dd306c40f643f787960fb21fac3f507460fda373c3ab075e108a372c3d108d51b8e20d848709d710c426fc4eb09da137a370c0f905b60d92270c49309c1121e1cc841b090d1b7e0a3814905091b760d881d48d7f106c35f46db86420e3a36cc299082e121236bc03b01791b56249849f01951b4e25f84a789d2129a250c4c50196125624a84a08da3053c14881ce896f12fc27484b68d9f0b34167838e8d9b07e4365c1b105220a12263c3c305c510ae24e8270885310a41d4842a8187029c36240c18182002c06142b989ea0ae424bc497098d12d625a848a8d93138c27844b589e2069e27184b482ab05540d346c7897a12b627684ac8d8b0e6c20d82af09161b0e09984d589e612c626a84b08d8313b427546bf854a0e6424584ab857a127627584ed09790b0624a84aa857f01e409380cb094e13a424e4271858209c415f46bd883e10c235dc31f0665) (ReplayFast.packedGroup 6 0x1dfa227c411089e121243cc49704e11bd614586f481fb003c07e4127851e049a37ac6f5024d21de0058003013519ce198867290eb06ec2004823852a121206fc0df01f90d260a1882281e70d24079487380e621c614581269047051c0e841818c420604338481d8d8e20ca24ec49d0f550836148820c88a30a54228848483fb07ec0fe881c90230a4c380821d0436050c40743bf82860efa047c08f002503ce0fd80f28ffb0f043c347fb85221ff21dfc14503410b761df82dc8ce70efc3fd458d8b1a165412e858e830b0a0c13e82208307060c3368673031a186a0c1c1850c46060c30e4185830a060433e403d807600f4411480385261b7c40182848dab153c12e8540819b033413844958d8212b40d882b10929056e3e386d3106505663b2815b02b20ce2364c0bb048110861cc80a908410a5e14b86d4814b0ab4052433f8d920cfa210c421067d0406002810084970ac40b282af073a1a5c408824a90df0a64142486d87861152435c06d06491f463e287d090d31174325447182ca0ac42384867832607ba432c16510c70ac437442b9854a0ae2430c40d0845217e14586be90bb080c14243b1875a0ec42114361868e0d8242dc6c10f391f761438858840f0a2c3ee41f783ee095c10341a3828605140d14859854a098c15d4857897a1b043cd48158566205242ac78b05061a5a07dc02301f521461e0885090a707fc142415f877a057a0c5c18b0cf9214600f815e8f270ef40e9428d855a1e4a077c28d072203bc09247eb853e0aea24ac2af09291da615387ea896f00b43b44207856e12dc1034831800e003402d401183aa0744012877a80130044004809c8c9720c425e46298c7618a4064864a909f0a943ce41c1851207020e1c2890385213614f845d07321ed63da8270839b0a540e6848490970874014821a8fbf0aa43ef84a490930e741578130908f0a5422984848f9f0abc3e746e388ba1b8a422c1b701121392421c2d306bd122e05386c285730ae42454841828e05140f6483f868a0b4c1ae479f8f3e07ba41ec1110216004a41dc2a9073a1e3c11681309073008c012821e906f07c40f5817587aa05d2250c4a104e118e63108647019218e207ac29301e920d61a6838e90670a2415e47ed83f21fb20e6c21b07820732418c6c10f1d20be15282bc905b00cc02d41df855a02a40ef4815822a04e23cfc3d908d50b0616084f28cd306243394663903e006c40a46198c3219a43cf862286fb0d341be46198c3206140c5866290570444085872c90430d5c23f479187321e42106c283041a0742104c2910412208230cc61902fe186a414c2e50f06009c0e74827879e0fba408c457020a2042412c45b0d85201e157839d100e1eba238c2af08e1208e0fc82489043071c142481f8036016a40ec2cf071d0e561cb82af072a041c40342ab85562032105c20b05091d3e019874e823b00d408e4471836207ac37480a3083211c43e7481b806a00cc09c4819806a1cd4003811c902f00dc0ba481580160272406c41d014a11c626a87ae87a30f4423844af8fee029c25747dd901a1f723c9c3990f25204e15187f690231e3c403c4d502611c060a48802892b1ebc38087ce814b0e7405240cd892a033236ac099025912be36a84ae8f7b02e440340f581ea1ef2259c4b30951203e07880f50025203636982bc90171b1c15e475d850609f43ae4809850609f410d4807816e004a402c1fd0885073610d821d0052057207bc29101ee04b40e6821e900707ec00946cb85221b2c36f81fd0765200616987e906b913163e98220892b125426241bd863e0c840de47ff804e0c623aec6df0eba0a1211bc025046d04ce3698270814b029409947fd850a1b7c0da83b28e5b1b3c39647fb804e0b923fcc319062200e417a4171806e05c23fbc0a7073604ca3fac34706b91fce0da877e8fe30a8c09947ef852e02640ea47ed85660a123f5c107072e04c23f4c38d06651d860fc87608fcf053c0d547e583620742263c02b098d1e9615687a48d870e74361423181c208c23e3c28f0f8d1e3e1ce878e872b0aa41ca469f88ea1a7a3b2c02d0ec91c8601687208f8f0e4c3e347e38e1a1bf40e7478f855e122234bc1650d2d0e561ca878e8fc30e443dc47df873a12b43608131045612223eec3930fb91e2e158878a8fbb01ec09347db86560e3a30ac6430c8a05f430a47d987f21f5e1e984228fab00ec06240bd81a602f23e9c025078207340ae47d187a2109a3e7c39d02651f3601e80c48f971b1c15d4173808a05ca3e4c4b30985181e3e480a90c0d1f2605285b289cf0fe4273476b82ae073a1f2c3cf07c905a61ed80450ed5059e0b3816905e91f1e04081268f8b0ffc1c74113821a044c0094451889611441d947c387560e8c22a47c186320c4c1e682f48f7f04b427483388f7b025409647bb871a0de23dcc28f00f2049a0f9c16503df07cc14081ee8f6f059412741df8842077a3dac49d09111ece1a680e68f6310743d7c2af073a122a21ec0df087a0b3a380c0a30e01056e1e0815a86530c74194442f854a106c1cc842e8f5b0a943cdc3950f351eae15284888f3b0e643ce4083811a020a3d4c39b055e1e723d3c14f04311e9620e848a8107020c00947a383f20872171c3bf05c51e861c683368f3f05f4339479d8836122a3cdc45b09111e661e0815e8f2f)) (q (ReplayFast.packedGroup 6 0x73a296c5b50b7215d419f85b08a530c1c181862c8a4f030c2bc45258622008418b452387ae0f2c18b4521877a0fb2121c1b10485147e07f84848a270d2c207450f8daa150a216c6330c6e10b431a448f84061eca200c3ff10d5095e20082570b89100612b8400822f045c08780128803174413185ba84b310040ae425784b2095a129c1f904a5103e20a840f02b9116617483e90621114615a8450888f134c3a986e888870d2c2214093801e0d343c64087810e024a21ac1ff10dd0e860a786d103a61204404434382de1492162c5f50bb60b142b4828b0d7e17e218dc2d306250b162ed854b068604ec16285f90742152c04c84170a060cdc303831b09bd0e8606187150c050a6e14d86d90132105c3df43438bea176c2a583430bf20a9428743438a960d0c30880c30c150d0e2a5813b0bf2160419fc0a70736221c20d833e84f7144c0ae40938126004a084c0eb091e0e84223834308b210d2000c10904f6000228ec26b0cf51456209840d02b9143e2b482070bcd1336325867c89670f7c1d642c5854a0a8c3064001858a0002247c2c5091d0e8616283a088430c441eb87f884eb1084266828c81630e6c20f80b1067e040a0e1c15b081202043e382750966070a286c2a509561e92285c2a3103a040a13bc2af095a1b0441d8276849707e4134824a8a0706c4369450187260abc1df87df10e113f6145882e872f06dc11741078516041c1cb86f689f70d2c40244f98542081a04ac089012a004a27bc35d0669131622986d8867b0f5c11142c7804200e402e42c5898a1404163850d0276148428f82a505890b1e286828b0a3a1afc28a42c58f3a13341cc82c5058e106c19e44c58a3a143427b84c510be145227bc2af058e029c26f852f0a6613543fb86c30a4e12b422b845d097a14b43ee82b10a521964442852289bf106c3c844c589fa04fc27c449389260cf2228c1c702710ece4238453098908ee3a0858a847308e411d87ba8763102c0ae43ad8862137c3d7425984ba09642de42578b82095c2ef43a789d61e720c8c4430e5e0e3419b878282db06443364009801205b21a4c0090ce5023e004808e841f002410742c98012114214ec009101d08be004883c838f00243de41138012044a041c0090105068e00482c881ff002407f415d80120eca009c009002505160e3815c828700b433b4009828600241d68179074d050e004814502860526342866702fe19c20a3c0c501b100261d88009027e13da004c1430a06051c1178299039e0d2400481a304aa0524437829d00e6142c27d83bf0a1d12d615684b48dbf0d141bc4243856a21ba0a9c1530fc908fe121823f05091a8e0ff87b28cff01143b6435b86b61c2233bc2110ef509060e481c5048119b600f87748caf220c333416d856206c40f5816d0532195c42980828caf0a6415881b10e36195a0fbc28703ed19ae18288888cbb00dc440422b829208aa298c01d0e69012e011804a8a370a043ae432f865e2042289c40f0fe507de14f81f68a13097442645078402110a10bc6d9082e026414b821703a5141614c84170f290efe1c986f4874f0e9c1f741a3875a0e9c0d183bf00b20fb2215c42b0f6113fe152807a8763142c1d886df0a0e0ad4158850904e212f4360851b09fe14143c74507876204ec1d886df053a144c28d8507101a13fa295c2950fd9149615882528763142c27d828b0a360ec435f85308763031c27d828b0a360a9415e84bd0d820ec40a08145028e05241cc884f0a4a122415a81f508ae117409a82530a55145e14583930249142628b825d0a11196613486a28a4b213c14685248a0b145c22e8508845f142c28282890ffa144a0edc1db0ce108a63258668844f197411382290cb1089e11782270cd9197633f82270cb9189e335867702fa189a332c6650c3a05f43364349882e0a641a447fd8d7e146a36fc29b0dbd1c661e684ec8d47059438c462f83e2139c0f5462b8d462224317862a8f9707c442087bc8017002c001809c8def1f2c098407b872601ec37a46d3882e1fba33cc1b910f503de22980f7108d04361a6810d06f1128e0d884a28caf06c437b84a383d61b7425181ce887f0a2c369866882e308e40b841c7838e072c142422b879610fc1d942278456089c33c42298cba08a432b47b98eca1ff419c413382661ee2339c3f907a60eca1e1c2d7012a0cd2013c0270ce60b941e1848490230fec03483248d9f1b3c40847fb8d9e1fea228c6cf08a11c06367870090071b3c401480f8d9e203a41ec6cf10791ef636787bc8d971b3c365475d8d9e1d72273c6cf09cd044e367811281071b3c04140ff8d9e03fa1d9c6cf0765004e36780128eb700e43ad404b81ba012a40bc3cf032e205a047c6cf010a023a2c5c58f0b2a098c2c544a38d9e0f042734007800e128a26ac28d09aa040a442c26704e119f614587ea8cd30a2c44243f187e219f40bd86688cfb19b40bf867c911b0a8c419485985420af20a6c14d0cc9215e152828710ae2162369c6d30249222e15784ae8d470c0418383050d4518be17c82ff0c5d222617c86308f4f07e414887a6910f029c3e74885854a0aea3ffc01b0ffd220e34281890cf5083e1eb82c881a3034440f40298052083a1f3c3cd03510d8e1f383628fd709743f548818322207a1aec38d06b921fe06b833890fb02440e9487b8816) (q (ReplayFast.packedGroup 6 0xb340e380e5071d02760d8815305b20ad414c8703028e06c40a98299090a1b7407f871f064602720abc141056a06c414c8311063200e40ab87530cc61d8c0eb84810b8211e42ef85ff0ada153c11d84fe82af0ad40d8829900ae1c0c05a81478fb2145442e8642816b06c436e81d10cba024e39881ea801306c40058299027a051c0b68083001220a416c80b507d2024c0cc8515068e0e3c0d681568127218404940b587de209c24883a903de02cc05a83250e8a004a0abc32f01b1024e14c815709090026041829902da162c00483ee81070a6420983b90909002614c816d062606c40048199081a020c04980d30df1024e04180b3016a1c640498012810703640f7804502ce024c041419983621b740e880d310cd002602f829902da162c18981b100121f6414c848503a2053c3738454801306c414c873b0dba074442380d3033600243a1416d81aa035c02c86dd0bce209c3aa81ee82a70a6441480270a5d051e0d8829902a6051c185816d03321654342818d0ea619ea0ccc685039e10640cc41cf87c2155c2cb858f0ae20a2c1ce847d057105b618581b10532017c414816d0bbe17fc2b6858508e217441ca85010bee01cc1a286dd01b206b6059860282db05b40ccc7390d0d05b61e9873302af0d643e280fe828f06c414c8525062e035406b8059009e051a0a9c1b105320c4418c803901aa035c02c8055028f002436e81cf0f321d4c41b848104fe11e410e85df0bfe15b42ca85d101d20e4c12d843e801b17842b784f90aa1002e005800d0402127c0a3815307be0e0434282c506a213741dd83f703b1054e2ef856d09f2153a0a3c3030d02055c1e682f90d050036005813d001a054c1d18147011a035c170854a82d71a941828632828f0e8c09e829902d6182c17081b3000600840a3416b85320c0c1fa83cf07920f340b580d5033e0674026805303b60e840e786350a6616a20b5c66b0d420c043164153827a003414c815301ae152c30586fd0a3e0b7a0abc29907da1e04209848482a705ac303800d02ae054a0b5c2990e1a0a9c0e984810a2a0d8416e415782ae06b414181b5084a1a1c24085150446036401c82f30886119439b81db04ed055e14c81d5039e1204109822301b200e40b6819903b605aa0a9c62b01aa054c0da8425083e0bea0a9c29903aa073c206816d084a076c17782fa801b17542b185e50af616bc145839d0a19002e006800b0401017e14c805e80170a640d8860b02820ad40a983ab0746055c00587730e0618ac1e783c90dd1055e0d882b510de0a6430586dd039e18bc05b84470c0603940e3801f02a20fd43154153856a0a640d8860b02ae002c3b9870502a618aa100c5d50ac61794369854482af06c443782990dba14bc20685150d960804251415387ea0fb402fc41302a5003614c868f001a0fd41e783c903de21940d880d3039e1b440cd8742801b1a3c09e82990362182c006807301a6035c004872f0c56171a006c2990362182c36e81cf0eba1d4c00682b10d9a002442884470e7d003600681570e8500361d483ab00be1cbc00684e280bf1cfc02f8741006a1b94113475d853206c40e786d102a2128c004843509c51d0e12b867a8d1f0a640d8860b0d1e104c20683ed08461d0a3a9c26f0c9209b2217c5df085e17fa3a1c13d05321d0c03980d301ae00240f785c709a618aa3a1c1b1039e1d0406c82230e7d1d0606a816d03dd1a3e14c81b10c160a6436e8073027a034c06b80090a96171a113c26d0e7e05b434782270ba11cfe06c862b01461794362857a8b8f17542b185e50af614042e3473b89021fd428a443583620ac421a441f883e0bbe20d85b8801b003404982ee8e5f0f4c2d5c4d303dd162e18c83cd062509962c5823b0e7e09942ef449f8b5a16e4152849e8b5316b42db85b90b52215c2d944a98006031213bc5ad0aea156c2db85b90b560a2c33e82770979127e2d6853d040e156a194c4a9093e0ca2396c13b0ad51cae09d85868e1304ec2be46f7827614da37ac13b0b051b5609e85828da70a941034673852a114c339429d853a04b2351c22f08a119ce13487a28ce30a443f64397872e1fb2336c4bd095a204a32cc41b100d192e2ee85fb0b9e19f42b5464985621caa271c0b3016a004a200c16509c61e2a1d9c8350025076e34481db0c8d091e123837486bf16e40818586854f00ac1af404780a2011a083c2a7020d0b1e14a83b2828b0f040a24213875e1002105c2130415034618582c6806700cc068419583621e2a0b8c19502e119161588658807700ec3a14643856a1f2a31ac1b3036a0c92308c2a110651476191887485f71aac35782fb0d4d128e12b851c88031cec1a442cd8dce100416684a28c1b0f341ba45c19036087a28fc1b50a3d00762e0801d00b5182e38687e303a1181e2f383ec82ff190c324817f0c89180e206878c8bcf0edc3c9421f8e9a1d8c10f44e9862e0c4c1dd849089af0b2c3b78734831b0634310405d868a00742e0805c86bf135c2748484803b008400e835e8b8300d401c8778862b03fc17483e9062916f6232815c8a0f0d2c2834247848e0dda1f3c4d307cd16ee053857482d711e42db404785d605ac0234521821e1a8a1f3c3e70341141e2328506834306a429081a08303060433d454b8d020c1431043038d0a0c0c3404533906a1cb2297c1d50782) (ReplayFast.packedGroup 6 0x97422e87b4843311f41c441998dfe0662109c08f001102363fc82eb0621001611786d680070014001808d018901c60388152841b146c0f8420784f21d9a081c2a30516040a100c2010d3e1a6c23b86b884031114239869f08f61a720fec2230b5507d6214869883bb0b4c41f8059062a19e41fc86ba83b717bc08a85ca83ab07fc3514119806a04620e8c33109c9073e20b8776838f02440b5c41705321b72023c0470af100461418010811b02340b541678116059a0d7c1af10250536130814c8387112419c848106b90706330836b0d5902061448080835f1b1c44641ad83f21a5a0c6c18d0d09021e2fb80870bf102ce2b987150b0d02160db80b30642021403840b587460e9405a41998d76108a04ec461013a17fa0c9c03700b503d607a880282db09a442a416b83620a443b54127836e1392052c0a50f1101d62bc87690b89006620b887c80030a3c0938075024a00640004167836613920b1c52902d5056e31982ff0c61055e00284a882a70154027801281bb037439441039016040a005c45d0fd612f4360800a823b20d4047410980b2036207fc31f01fd03c6229883e81db114c07c82db06c503ae0dc86ea81cb03b408440db889613ea000c0eb000102d620882c8816306bc30887c9038102b6158840081530db423f40a5815216ea04ec4630ba1021e22e85cc8103099c15d407f893a19f2023c0470bc101f609d856e809301242cb407b84b61742005c3990f550026004800b0bba17f415285a30bd201ec0ad856a80f7002c2fe800b0b4617a409d8583027e153403e888a80ef16fc12585928017002c2eb859d081201dc2a1807d00f615841c983290f8d01ee00580770a86175c09d8579067e178203bc00b0bae1674204813f0ac20e4c3e380810651002e0058077027e04ec03d85a70b0e1544151807d095d01ee09d807b0e2a15ca03dc715018614ea005c00b00ef168438a85ec8017002c006c6bf0e2a0a2c2ac400b8b4e070c2b740098012002c00685930bba16d42f485fb110a17f425e84ad00ee15ac09f854d014a1bd203bc5b50bf617742c98885097a1b04150879b097e129c25682670a2213e41df85170a9a01fc03b86d510921f3c3c780db015a1174000400d801a04fc004807b01ca16c203dc13f00f602c439582750ded012602485e480f704fc29e8087025e14b2006c00b001200342d6858f0bc2107415685df07c20e9a006c00b0012027405a80f1001a01ec08e813d0b090476150884f09ea125c15e88850516155a006c00d01ef04f42c340f1816202d62ad885f0b71002e004800b0b6a17a405a85fd027e09d42a640b58bba16d42b584f90a9a1b5426a85fc8017002400585b1016a04fc072c5470bda0aac384400b8012002c2f085ad008e15e409e82750a85011e26a85ac8017002c09f80e5008e1bdc13a8087827615d2023c00b027e03940978047055614b2023c39d054a0a642a7853d083a1ec4215850d100e13c412a826304ba09cc08281a70a7e15040ee84b5029e03dc0fc81630146086c2a4821904921204078828106fe075c1628087008e12cc2a240e58b7202c4395400b8016127c006807b8d7e09d414585348017002c214802588361a22005c56f0b720a2c15082bd097a12b409e835e8013009400580090a9a164c2ee85fd054a17a42fd8885040e12f42b584ad0276204c2c14009801600242eb85ed0b2217ac15280e48013002c0128009027601ec2a185270bc101ee09d807b054a04742c280e50ae1047609d807b01860a942a7853901cb2214049c85b097901ee2ff85870aa2165c33688848017009400585e90bba15342fd82990bfa0a940d8809300f615ac09d858308e2173c22e848a8127098c12e85bf0c92173a005c0e50276002c2eb85ed0afa17ac23880930b9213d412e887880170394012811d0276002c29385428017047409d82a502ae059c0a9839d063a106c3d4800b09e20b9c24941678a9e030c2c2400b88361b14061880701460414005872682af0654051831d09bd054e2848576823b0a640d885e10bfe04740a9826304ba170c32485d282a70f74138867b0986066c27086ef0fc90476342873308ea11f4240868d0cf61a1c119846e812711c43c7845d0b91009609f813d004a04742ee85fd0ad6160c2c985fb04ce19a425e86c1092a1e3c22e85ce804b04f409f80250bfa024c2c1414788ba133208ec13f01cb002405ac5d7013b17b442f8564812717ec23885cf10d2192a012c13d027e00242eb85ed0aca15f41cc828b08e2106c15c85c904ba17aa005c37706f60d2c372879e801306c4005800902820ad404e808301260094413849103d900960d8829907d200940a9848105b20392049c0830362050415a886f0532024c1f78753104e12441d583a90796162c1e681f5106204d405b80b906f6093c1928205043e114c0fe409383620ad4437829907d2009420685150456217438d844101261f6430180050c85024e189837500ae0474228402583621f9436e80250326024a04ec1b102820a640ab809d0ea602d4201848108f210ba072c40d082606c414c85150d960d1c42e8722816b0a6424280b5004e1e0c0eb40b585b2211c38f877b0996074a008c20d002102760d882b510de0a6402f815305b2027418b80b5028e190c00780e50c05051e0d882b510de0a6443083ab0c5e)))) (q (q (ReplayFast.packedGroup 6 0x188403484dd0d0101b626484cf00d9021e04e8086811309e40b1406f804e10ca036c2f7070901ae17b82c280d30c14049406587c6024a029c3830125012e1c08092807b0c04049403b85fa024a018c2f9012500b61838092804f0f7c04940018722000200bc3cb07dd003e01683c7008a0f6c3ad802700761bcc00780d9002e0b9401881c50482072411f86df05e900c601d8721078e00b400b8027001e0b941ed875b01b21bcc02284b9068a00c40098069071d00c608780f2802f009c1ed875b001e03640228031011d003e1ed83c7005a19fc007804b00ca0114013803b0de6014c172803d07f6057417a83250a0e1194037844d0f76005c0b0403d807a0e3a032c6870a99014e17a804d02ba0c7c41a80130376074428e404d8a0e119421c87bb0642045a025c03b07b6109c025803b0de6009c1ed8045063e0fe43e2833705ea0d3440a80950281012e1e3802d00760f6c02282e5084e1f1401ec34505e900ee0168027007600241ed804506620cac093804d002500ee004802d0cfe003c013803b03ce078c022803d0fde211407a8720807b0f6c02282f5005a19fc0078027007600f419b838f106a0dc40478451028100f618f842280770f6c3ad80450d0e153406c8213001200c6196804c804f003c016867f004e07a401886870a9a138c01383c7005a19fc0228169031e003c0f481650062078402587830efe0f6c0ae82f5007a079442e82030d0e0d2c0a5813f0de200ec0c88445042a16fc2ee81f70b9d00ee1b9875f0076018a01ec54d0a1e1a52018c3db09da012c3c183db006100ee0fd820b0f6500c6195838f069609d2013c04b0f0605a40c7802d07b60f1c379802700620cac01d8245007a1d841c7851302c100f601d804b0f0600c406087cd00d614143c1832b048a0f6c39080db04e900ee1ed84ec80630f1c0258783004e0f6c27686f307b601143c2802f8f420cdc1bc831f0b79009e37983db004e043c2764027805a1bcc02283c7002601ac38b823e801f003c0044017839608fa007c02d07b61d6c00b8639018e05a40c780450cfe052c01780270fce040c149800f00d61d44096813b0062100c1ad81e50de61b2410085df0b4a02c42db4027805e00b426982d3078e05a40c780170cf605840138101052d00c6149820b025900be1e3802d07b61d6c00b8639018e0114017872100620e3c17a831f06421c1c0ae8013017e04dc09a848f03c2082a018c3db0eb6005c31c838d006220d42764031805e1c8401683db0eb6005c31c8169031e01140098031026e04d405b82f50de60dbc1264031818e0502017c3db0eb605a40c780170cf618e40638045029e009c035806d071e1e8420781cb08820a140bb8140804f0f6c3ad8639018e011405f816504ad005e063802d07b601141e3801700ca004c0048027046e1bc41a6834f04ee09ea013c02d002e00241968331008a019400980c707b60f1c04c84c70e421c0401d87b301ce04ec13b834f0176096200bc4d3007a00b42698647004e196c01883db0eb618840b4818f0cf619fc342847d05ee05e43c186f1005e0e7c26c84db099e09441c3801706ce0db432a843d0d1900be0168783065a05a4013802f0cb619fc063818f008a1a1c05080530112025436788350d620b141b6868c814300b41e380270f06058404c8053818e0f6c022814102ee04e2026c83505e9012e269803d85a60022017c3310011009e1ed875b0c4205a40c7802d07b61d6c269867b018e0bdc0bc867f0d0a191c23e802f004e195400b8499099e08641c3835306ae0d9c3c1868b065a038a013c1290142012c16987e7013d0066029804d0025000e001813d0012105c0e781c710fa10a41278687061e0672008c25b02c5000e00181cf0011000e001826101b1000e0cd813d027e0a6411180030022097c0ab8019082e071c28286d9066e1d4410387d5050606d43e187cd0492068c0d9401985ca1e0c04181aa80230a6404880268007088c09e819b0532000c10f801900220b943c180270826074a008c13d000604fc20b81c70db2024419b8751040e1f5400880c5007a148c0d9c7bb036500660a787e70106006417242238446131400442238446034c12fc4b703a6105c004422381a604f40cd813f0012105c0e3850505a61d44103828307ce1f343ea82490ef211b40d9c223013a1a320abc1510e1e055a0cdc19b0db200220cdc26103361414004419b81b204f40d881b3018a00fc110848103a6066c0a1416382c60c640494011853212040e9820700220f143bd844b0ff506760ce83f480f7163412f807b0bbd097e133825f0b89088618b815b82b6024a0a2c1450441040e149829c812717542f285e3054a040c049428f85b6044a049c563012613f2081c0090206030c09d829b0e2a1802081c29b02061c542a9410380120a3c1508121027a040c0e3859e85431c542f14291872221ca147c13f0ac50a063a8811284ff0cec1c5427980b6018401c831080bf06c4148814f00be18bc3f24277807e1c920f5c72f0ead03ae0f580eb03dd09d620883b084d309a43d342618122002212dc3ef0b160fd2081c5d50b5e15ec0818562849f17f42da84d50b0508ee20a822a84670ffc19b422b85aa0ce20adc15b060e0c043544227844207e413642238bb616042b481030b65087e171849b0909087609f856a8437) (q (ReplayFast.packedGroup 6 0xf540cc807500120b5437380d707aa139c119815c80eb0094004816304420b5c16a83db0972011403a807d075e0d2c02681e90de204240ba407d869205741ff811d066d01d625c802500121a1c198832b01b220d42718046806305e40574025800600c401283c90012108c37f83ff01a60cda018c025079210640188047027a04fc03e80cb011e108c05986e70372201c3d782af0f16041427984f50dca0dec2588497019a01d42ed40cd80be0af2065c0cb001101f60048031004a01f4065c309018901f601280310012124416a83b710fe0c4a01ec003016500960128004806301f4023803d0062106c002403180621aaa01ec3cd03f900c601e80310c6e1a9c06a83bb07ca07ba062c3c90331011e047813f027a031402383990a1a13541458554818b16b438a80030b3101de1fa807707d902e6333866502f6061c30d40b787e221440c140af82c61d9430c40a98cde05f430f403f807e1c1a053c02d0c41021e1fa807707ed020619b87a106721eec18f820f06ed01f61fa80770ee101e6427841b09d501de1dd83eb00ee065c269803a80ef01dc1f583a300f21d5c0d0407987760fac34080310d0500ee01d862d007a1a8203bc19f07760fac034403b8c4200ec3414073844e09ba037c13f0ab1017e14582890ab101262818008803310dc4364001800a00642e780010bba04ec2b585fb0516002a00cc001027a000439685fb0bba0a9414580190bea12ac3d640198a9a00641cc85dd0002045402484bd0d821eac14684570b6a1b7c2f880ef0fc216fc36685a2809313f42ee40198bf60e6400085dd094a129c36084bf0f561eb41468669110a115c2fa85b504aa164c08a87b68003017c2d18019044a160c024800506ce0e6c2ee8511049e06bc2a6813f0ad617ec03784bd097e12b436084a710921f3c3d58105015e115c36f80010be101be2ee82a301021f7403b405f8032160c00285dd000615342fd8887049e12b423884bd110a164a00cc5cf0bf6160c00285dd028e1174361856b027e0062024c0050bea17ec2c185dd10ae116c41285bf049e0e5400c85cf043a092c11482670b2500662c180a70a9900162ff805f0032161c03985b9016e01bc2f0808f0aa201f40518009000a169c12186cd0362105c14c81d50b86025c13181d7019a0544024400580be00642c380730b7202dc2f0808f0aa201f409d856f014601e415f84a10722098c13380e30be6170c2cb800501f219ca039c5e100de00642c3813b0ade0a2c42c84c309c2033c2fe406f8bfa01bc2f0808f0aa200642c3807d027615bc02f80a3001202dc05c8087094201cc03c85a70362105c14c843506721c4c0eb408780fa00642c385e104aa098c13380e30b86165c08a8295018901f600c858700fa178414585d3053e02a404382b68153023c2a8805f0152028c00484c3091a032c039807902d6169a067c0270d7902a62fe806f883e10a4344405f8152017c12a80190b0e17842ff825d04c6099c2e985c30b2e0acc40a8295027201bc062c1f90c8a05941cb884b00ae0c340aa40a98032161c05488150bf2012c2ff40a98bc2017c2e9808784ba17fa02fc05f00df16e42fe808f03ea154202fc06f0b4e002436c80190b0e0ad4121813901c210ec043805f032a0812043c0190b0e0ad409c806f0b4e090c0d880090db211142ff8299082e178404785510bfa09c426082d102ce165c3a984d707c218a423f809703aa044c043406f8bfa17840478551051206fc00c8587001201bc09d82710ade12fc26180790266129c2468123072203a42f980bf0bfe009c06786930c7600f443b870b0d2101be2fe80a90bc2023c2a882890032161c004813b04e215bc25f84c300f204cc25384e102460e4407485f30bfe02fc0378027080610c4423841904d607cc20f40bf85a6210c1b280ab89021fa2054c5e1011e154414480190b0e002405485d30566205409c813b022209c42b784bf00f204cc2538123072203a42f9867b04de0a54229884704620b1c07681448153089403d408f81ee006600c85a7000604bc0a085fd025e00642d380090a06029405f40198bfa178400480db027e15bc1cd80c50b7206fc15185ff106612f425f84ad094e1fc409880a3020a038c00c85c301de17cc047859702b209bc0a6408f815202ac33d808f0d0902ae0ee82d300b20c4c2c584b9033207ba054c3dd004e0b4c02c8162803303142dc85e105460e6c41984bd095a04c408280e30fe202ac05780a309820b4426184e1097e129c00480db027e15bc14480a90ba6041c2fc80e50b2e006401381dd02120a442f94019801202d407185e1027e15bc00c85f30dbe03c41fb8684803302141c88871024a01cc410810901b2115c0f5837d0031039614a84a70bc20a2428c879707c2100c2038405090a211c22285f308fe0e4422f822d01ca0492054c295020a038c051813f0ade1464112816d0b2e1e5c1f08403090a211c22285f301520002071c5e104aa098c133825d0b86165c0d685d281b717840d78550818b142c2f040bf818210a420f865081771c542b040b3816615e2058c1c106da0da432f40a181420db41b4863e814319341b58640813b02640a0407b84da01ec33d40958c2600b431e4093836e06c404d408f811e0fd40cf8621007a1a0a047c3cd011e0fcc3ab80698c4201a4340408f833e) (ReplayFast.packedGroup 6 0x13c430281a70a0600f4304402f800a00bc000402581620dec0224013804a058c11082d706e21b6c0094025806a010a005c163071e1f6c378831f0016025401280370fae10b2005c00b007d013e005805c809b002c0494047801603ea022c00b0589010600580d0805f030c017403d83be00ba01dc7e1005d00e634c802e806f032401740338bbe15b442f8004805f00bc004402d80160d1402e802c80630b4c41f845901fe1c42017c00b00621534002802f006614dc3628503014900be017800b0a9a1c54005853a8067006c018c02f0276002c29a800b0516153435f8004805f002c2a14021868a0082014c0470ef1008e2e585d900fe159a00ec00b068a0072010c6db051d007e00580c08037002c0a0401780ae014400940078016027c00380f1097500563a88337022e00bc23387ba801f01341bb4007804603f404d400382f2003c001801b063600ec11083bb05ae007c06384e907de209c0038523002e09b401087650052005406080a50c2900a613682b300aa08bc085811500e90086136886300420acc338882b00a9008606380c1013a18e200fc00b0036000c007803b05ae08841dd81790a9a001420d84e9104e001c33a862502fa199c3b286770db1006e0bc83f5001e000c0ad401782f209bc0af80b8800f000c0c08003001e05e40038827077600ea003c003031a19ea001c00302f2001c010874f002e04e4159807a802f05e40038061001e1cd416582d706720cd41c6801706ea0c441e5873c802f05e400380610006008439a82d705960cd419c8531006a1d8c40c8481082e120c0de80730fda01f2003c13d000705e400180310042003c003831105a60004005883102320b3c0a0806f01621f443ed8686800f05e401881790006003c00d8017000e002c00f400782f2001c0058734803705e400183a3076e08ac3a48035009e0b14234817900660084007803c800705e40078003006e00c400d83b704561fa416583768037006c00b82cb0e960cd2001c1790062003c0bc83110a4a0b54020802900061d9409f8021008a0e341a6804d0f42019413e83fd02ba00e41bd805902e2195a02cc17907e21204039403987b212040c28038808b05e41bb8375048e08f41f8402982f2050410b800f02f214940c980210e9e00a41884041801e05e41888525004200cc06b87470282064c14b80298eca02940bf4021801600a40108179001e064c02d882d03de00d402282c5008202c2022c1ef001e0dec07582b10dc9010602c83d0807305e413780b6805305e40078029062205e40184029805200de187803180160182014c029018a00c40f78817079e0ac4106403180660cd41c6831f02ba0f2c1ba80d5058a1c740584029876e0ce40198749006e07bc3be8035076e0ccc027803109a2007e05882c48037005c1bd401583de0ac40f68283036e1b5c1a1400f80d2007c16a8015001e057418f8275066d003e03483db003e05e404280150036003c30c401f82f201a400a801b001e007c1ed82ed07e2058c19c817904de120414a807300161d3200fc01504ea0ce200dc3cd06121cf419c4015801601a400a800f0036058c19687ff02f201dc30c84b9008a0f6c0b98041003e20d422880bd108a050200dc1790616006c06b8088802b01a418483cd0052003c00a815d08161aea00ac30905e205e41dc83b710020ccc01c80b9002a1f040058877025204ac039401587720edc4008309066600e4178817901720c841da82eb002a09b40098521025202d4031401586ce0c9c00a86670c4e02a41aa806d00d500e619081790972011408f8239007220e403ec2650cf500e6009852103fe04a40e68062805300a401c83cd081e1aec041815c807302440bc807d0072207a03ec163005301a404b808b02f20214184832d003e003c25c8618803f0bac1d9400f82f2007c03480a1001e05e43b281430db1007e0bc80690142003c04683a305d20bb4014807d0fa60cd41c6832102c6007c02d878702a6214409e81fb01ce082411a811a80fb01f419c408d82f201a404780a102ba0f0419c808d00f902861e68309077a0574047c31f0d761f4c19a400f801605e400780390ec5003e0b1800f030501a60bc800b00c2023c0b1808f05e201a2047c17907e605e404280a70d09021601c875880fb1d240b1407780ee199c0c381890c4501de333818b0c3900ee189803a80eb0b3c36d4071879a01da021c043044101be09f82c4805b00b40b1406581ae0354038405f87a6066202cc2b101d50156137825304d901361a280de808f0cf436f403d814a0282018c38d07fe1f5c1bb402d80ee021c30640258c9e00b430b400b8002002c0478003004a04fc05d402580de002e09e803d004a00c4047804700060484005800d0b1e106c03283ac8017002c32c86c5020a028c02682b1015a0594075404d883617142ef802708ba1abc37686b28017017c1ce841b0cb21b1438a82b9020a028c12a88550b36002c2d24031800601540268025001200c406b87b900b205242c74059827e003400240318062163c2c48715000901560478009004a01640b182d505ae01340d481a5027a000c38b80b302c21b1410880a3090a0cc4084404d80ea016403d80470012009403e868700ea03540278055010a0ac40b7801303e202bc3fc804d04e902be00482d50a360d3c3ed407d8012))) (q (ReplayFast.packedGroup 4 0x12421486b6802700cc0108015021a00040048013004a11d4239841b004e1abc35a837909ba02aa012c02500010086019801508ba008408680010026009620d86b680270024005842900be137402082d700261142010c02f006614242bc40158e9600940108027005e002c0008009003602cc2bb83c3013208ec20b8014804f04ec08a855f0b8a008e42f8000804300bc019839906ea0d040ec8025044a0aa422e84890d5a13bc01086fb0242009c09a80230ca60e4413f4027805e15e2010c2a90055002e019800b07ba01c40438021004a00040028027008a076402986e303b5009e0258032804300cc005808700e200840ec804b00890086017803300a615fa005c033005e0084000800900a6012c2bf8045068a013c0058220804300cc0008005004e014c01080790bb100860198001009601140138009005a013c388832d004218cc04a8029006e193a01ec02f000201e42bc4039805e000421480390ae900d616b830f006a022c3788113069a11442148686806b0a04040403185a6070a00ec45310460ff416984c50dc213dc026806680230b4c018844f003a0042015c21b0065003e03180b5001e09d40ae831f0d7620d4394400f85d2116406e802b001d00ce0008035027600ca01ac01b001200042ef802f0c1e1afc427871504e6) (q (ReplayFast.packedGroup 3 0x8c2ec8487058200ea003c015000604ec009800b006202fc003804708da007429540038026002c36c829900060044169830d0841000e00986d9082e000400184d1061a1a1a001c01500261b6421b84170002002c001846b07960f5c29180350621000e00a801b00261b6421b8003082e001409d800b022a020404580230b1e003c1348521002e006200dc015005e00cc00986d9086e000c002813b0002002c37d85570a121afc007855f050e09a42ae4015805e006c0008015009202ca00cc43708aa00641dc8162802b007c01c401380260014019845b0d19004e0028045002600bc0198001003600f4059841b08ea) (ReplayFast.packedGroup 0 0x480150026115c000813b000a000c003800b001a1672005c0010176)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13298 : (runProg 6 (evenMask 217) (s13298,get4 s13298 0) p13298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h39 h40 h64 h76 h80 h88 h103 h112 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u128 (R u112 (R u80 Z2471 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u96 := (R u128 (R u126 (R u112 Z3306 112) 126) 128)
  have u13 := (R (R (R (R Z6461 u24 24) u40 40) u88 88) u104 104)
  have u77 := (R (R (R (R Z6462 u24 24) u40 40) u88 88) u104 104)
  have u61 := (R (R (R (R Z6463 u24 24) u40 40) u88 88) u104 104)
  have u44 := (R (R (R (R (R Z7660 u24 24) u40 40) u88 88) u104 104) u108 108)
  have good : Claims4 f s13298 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u93 Z1293 93),(R Z2731 u125 125),Z5212⟩,⟨Z267,(R u93 Z1490 93),(R u128 (R u126 Z3195 126) 128),(R (R (R (R Z7644 u24 24) u40 40) u88 88) u104 104)⟩,⟨(R Z509 u76 76),(R u44 Z1827 44),(R (R Z4055 u12 12) u76 76),(R Z509 u76 76)⟩,⟨Z997,(R u44 Z2250 44),(R (R Z4931 u12 12) u76 76),Z997⟩⟩,⟨⟨(R u65 Z65 65),Z1358,(R u39 Z2807 39),(R (R (R (R Z6821 u24 24) u40 40) u88 88) u104 104)⟩,⟨Z299,(R u29 Z1555 29),Z3397,(R (R Z7733 u40 40) u104 104)⟩,⟨Z671,(R u109 Z1906 109),(R Z4187 u127 127),Z671⟩,⟨(R Z1036 u88 88),(R u49 Z2505 49),(R (R Z4957 u12 12) u76 76),(R Z1036 u88 88)⟩⟩,⟨⟨(R u65 Z128 65),Z1401,(R u113 Z2939 113),Z7066⟩,⟨(R Z350 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),Z3616,(R Z350 u103 103)⟩,⟨(R (R u80 (R Z824 u76 76) 80) u96 96),Z2083,(R (R Z4739 u12 12) u76 76),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R Z1117 u24 24),(R u113 Z2555 113),(R (R (R Z4988 u12 12) u76 76) u124 124),(R Z1117 u24 24)⟩⟩,⟨⟨(R Z192 u76 76),Z1424,Z3009,(R (R Z7375 u40 40) u104 104)⟩,⟨(R u65 Z446 65),Z1761,Z3829,(R u65 Z446 65)⟩,⟨Z934,(R (R Z2185 u108 108) u110 110),(R (R (R Z4910 u12 12) u76 76) u96 96),Z934⟩,⟨Z1186,Z2646,(R (R (R (R Z5011 u12 12) u76 76) u96 96) u127 127),Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1335,Z2750,(R Z5232 u124 124)⟩,⟨Z282,(R u29 Z1502 29),(R (R Z3234 u61 61) u64 64),(R (R (R (R Z7663 u24 24) u40 40) u88 88) u104 104)⟩,⟨(R Z536 u12 12),Z1847,(R (R Z4074 u12 12) u76 76),(R Z536 u12 12)⟩,⟨Z1004,(R (R u44 (R Z2268 u12 12) 44) u48 48),(R (R Z4937 u12 12) u76 76),Z1004⟩⟩,⟨⟨(R u65 Z69 65),Z1369,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6831 u40 40) u104 104)⟩,⟨(R u39 Z310 39),(R u29 Z1566 29),Z3455,(R (R Z7770 u40 40) u104 104)⟩,⟨(R u80 Z708 80),(R Z1948 u40 40),(R Z4455 u120 120),(R u80 Z708 80)⟩,⟨(R Z1040 u88 88),(R u113 Z2511 113),(R (R Z4966 u12 12) u76 76),(R Z1040 u88 88)⟩⟩,⟨⟨Z160,Z1407,(R u126 Z2978 126),(R (R Z7112 u24 24) u88 88)⟩,⟨Z354,(R u113 (R u65 Z1695 65) 113),Z3637,Z354⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2116 109),(R (R Z4744 u12 12) u76 76),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1138,(R u113 Z2602 113),(R (R Z4993 u12 12) u76 76),Z1138⟩⟩,⟨⟨(R u65 Z227 65),Z1441,(R (R Z3046 u124 124) u127 127),(R (R Z7506 u24 24) u88 88)⟩,⟨Z459,Z1799,Z3875,Z459⟩,⟨Z969,(R u44 Z2197 44),(R (R Z4915 u12 12) u76 76),Z969⟩,⟨Z1193,Z2664,(R (R (R Z5025 u12 12) u76 76) u120 120),Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1348,(R u126 Z2777 126),(R Z5806 u127 127)⟩,⟨Z289,(R u93 Z1531 93),Z3333,(R (R Z7697 u40 40) u104 104)⟩,⟨Z555,(R (R Z1865 u104 104) u108 108),(R (R (R Z4105 u12 12) u76 76) u120 120),Z555⟩,⟨Z1018,(R u45 Z2336 45),(R (R Z4943 u12 12) u76 76),Z1018⟩⟩,⟨⟨(R u1 Z99 1),Z1389,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6848 u40 40) u104 104)⟩,⟨(R u39 Z320 39),(R u93 Z1590 93),Z3465,(R (R Z7805 u40 40) u104 104)⟩,⟨(R (R Z747 u13 13) u16 16),Z1969,(R (R Z4710 u120 120) u124 124),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1070 93),(R u113 Z2517 113),(R (R Z4970 u12 12) u76 76),(R u93 Z1070 93)⟩⟩,⟨⟨Z177,Z1411,(R u126 Z2990 126),(R (R Z7148 u40 40) u104 104)⟩,⟨Z380,Z1735,Z3735,Z380⟩,⟨Z921,Z2133,(R (R (R Z4750 u12 12) u76 76) u127 127),Z921⟩,⟨(R Z1143 u88 88),(R u113 Z2612 113),(R (R (R Z4999 u12 12) u76 76) u124 124),(R Z1143 u88 88)⟩⟩,⟨⟨(R Z244 u77 77),(R u29 Z1468 29),(R Z3051 u127 127),(R (R (R (R Z7570 u24 24) u40 40) u88 88) u104 104)⟩,⟨Z491,(R Z1814 u103 103),Z3884,Z491⟩,⟨Z983,Z2230,(R (R Z4921 u12 12) u76 76),Z983⟩,⟨(R Z1198 u88 88),(R Z2677 u120 120),(R (R (R Z5038 u12 12) u76 76) u120 120),(R Z1198 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1354,Z2787,(R (R Z6794 u24 24) u88 88)⟩,⟨Z293,(R u126 (R u93 Z1535 93) 126),Z3355,(R (R Z7709 u40 40) u104 104)⟩,⟨(R Z560 u76 76),(R (R Z1870 u104 104) u108 108),(R (R (R Z4117 u12 12) u76 76) u127 127),(R Z560 u76 76)⟩,⟨Z1029,(R u45 (R u39 Z2396 39) 45),(R (R Z4952 u12 12) u76 76),Z1029⟩⟩,⟨⟨(R u65 Z118 65),Z1394,(R u113 Z2927 113),(R (R (R (R Z6974 u24 24) u40 40) u88 88) u104 104)⟩,⟨Z343,(R (R Z1628 u24 24) u64 64),Z3589,Z7840⟩,⟨(R (R Z776 u77 77) u111 111),(R (R Z1976 u104 104) u110 110),(R (R Z4735 u12 12) u76 76),(R (R Z776 u77 77) u111 111)⟩,⟨(R u93 Z1083 93),(R u113 Z2550 113),(R (R (R Z4978 u12 12) u76 76) u127 127),(R u93 Z1083 93)⟩⟩,⟨⟨Z186,Z1417,Z3003,(R (R Z7332 u24 24) u88 88)⟩,⟨(R (R Z402 u88 88) u104 104),Z1753,Z3797,(R (R Z402 u88 88) u104 104)⟩,⟨Z930,Z2170,(R (R Z4906 u12 12) u76 76),Z930⟩,⟨(R Z1147 u88 88),(R u113 Z2616 113),(R (R (R Z5005 u12 12) u76 76) u96 96),(R Z1147 u88 88)⟩⟩,⟨⟨Z261,(R u93 Z1484 93),(R u44 Z3066 44),(R (R Z7576 u24 24) u88 88)⟩,⟨Z505,(R u44 Z1820 44),(R (R Z3975 u12 12) u76 76),Z505⟩,⟨Z989,(R (R Z2238 u108 108) u111 111),(R (R (R Z4926 u12 12) u76 76) u96 96),Z989⟩,⟨(R u93 Z1281 93),(R u113 Z2708 113),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u93 Z1281 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1299 93),Z2734,Z5216⟩,⟨Z276,(R u93 Z1493 93),(R u128 (R u126 Z3199 126) 128),(R (R (R (R Z7652 u24 24) u40 40) u88 88) u104 104)⟩,⟨(R Z511 u76 76),(R u44 Z1832 44),(R (R Z4058 u12 12) u76 76),(R Z511 u76 76)⟩,⟨Z998,(R u44 Z2256 44),(R (R (R Z4933 u12 12) u76 76) u120 120),Z998⟩⟩,⟨⟨(R u65 Z66 65),Z1359,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6823 u24 24) u88 88)⟩,⟨Z300,(R u29 Z1556 29),Z3427,Z7735⟩,⟨(R (R Z692 u13 13) u16 16),(R u109 Z1917 109),(R Z4299 u120 120),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1037 u88 88),(R u113 Z2506 113),(R (R (R Z4962 u12 12) u76 76) u120 120),(R Z1037 u88 88)⟩⟩,⟨⟨(R u65 Z129 65),Z1403,(R Z2942 u125 125),(R (R Z7083 u24 24) u88 88)⟩,⟨(R Z351 u103 103),(R u49 (R u1 Z1669 1) 49),Z3617,(R Z351 u103 103)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2089 45),(R (R (R Z4740 u12 12) u76 76) u96 96),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1119 u24 24),(R u113 Z2556 113),(R (R (R Z4990 u12 12) u76 76) u127 127),(R Z1119 u24 24)⟩⟩,⟨⟨(R Z193 u76 76),Z1426,Z3018,(R (R Z7489 u24 24) u88 88)⟩,⟨(R u65 Z447 65),Z1762,Z3830,(R u65 Z447 65)⟩,⟨Z936,(R Z2187 u110 110),(R (R Z4911 u12 12) u76 76),Z936⟩,⟨Z1187,Z2647,(R (R (R Z5017 u12 12) u76 76) u120 120),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1341,(R u126 Z2768 126),Z5279⟩,⟨Z283,(R u29 Z1503 29),(R (R Z3235 u61 61) u64 64),(R (R (R (R Z7664 u24 24) u40 40) u88 88) u104 104)⟩,⟨Z550,Z1848,(R (R (R Z4078 u12 12) u76 76) u96 96),Z550⟩,⟨Z1005,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z4939 u12 12) u76 76),Z1005⟩⟩,⟨⟨(R u65 Z70 65),Z1370,(R (R (R Z2838 u103 103) u120 120) u127 127),Z6839⟩,⟨(R u39 Z315 39),(R u29 Z1567 29),Z3456,(R (R Z7772 u40 40) u104 104)⟩,⟨(R u80 Z711 80),Z1956,(R Z4498 u120 120),(R u80 Z711 80)⟩,⟨(R Z1041 u88 88),(R u113 Z2512 113),(R (R Z4967 u12 12) u76 76),(R Z1041 u88 88)⟩⟩,⟨⟨(R Z165 u12 12),Z1408,(R u126 Z2979 126),(R (R Z7120 u40 40) u104 104)⟩,⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R u113 (R u65 Z1701 65) 113),Z3675,(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z883,(R u109 Z2121 109),(R (R Z4745 u12 12) u76 76),Z883⟩,⟨Z1139,(R u113 Z2603 113),(R (R Z4995 u12 12) u76 76),Z1139⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z3047 u124 124) u127 127),(R (R Z7509 u24 24) u88 88)⟩,⟨Z466,Z1800,Z3880,Z466⟩,⟨Z970,(R u44 Z2198 44),(R (R (R Z4917 u12 12) u76 76) u120 120),Z970⟩,⟨(R Z1195 u88 88),Z2670,(R (R (R Z5026 u12 12) u76 76) u124 124),(R Z1195 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1350,(R u126 Z2778 126),(R (R Z6723 u40 40) u104 104)⟩,⟨Z290,(R u93 Z1532 93),Z3335,(R (R Z7706 u40 40) u104 104)⟩,⟨Z556,(R (R Z1866 u104 104) u108 108),(R (R (R Z4106 u12 12) u76 76) u120 120),Z556⟩,⟨Z1019,(R u45 Z2338 45),(R (R (R Z4948 u12 12) u76 76) u120 120),Z1019⟩⟩,⟨⟨(R u65 Z115 65),Z1390,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z6857 u40 40) u104 104)⟩,⟨Z329,(R u93 Z1591 93),Z3531,(R (R Z7806 u40 40) u104 104)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z1971 u104 104) u110 110),(R (R Z4711 u120 120) u124 124),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1076 93),(R u113 Z2521 113),(R (R Z4973 u12 12) u76 76),(R u93 Z1076 93)⟩⟩,⟨⟨Z179,Z1412,(R u126 Z2991 126),(R (R Z7150 u40 40) u104 104)⟩,⟨(R u80 Z381 80),Z1749,Z3756,(R u80 Z381 80)⟩,⟨Z922,Z2136,Z4803,Z922⟩,⟨(R Z1144 u88 88),(R u113 Z2613 113),(R (R (R Z5001 u12 12) u76 76) u127 127),(R Z1144 u88 88)⟩⟩,⟨⟨Z247,(R u29 Z1470 29),(R u44 Z3055 44),(R (R Z7572 u24 24) u88 88)⟩,⟨Z495,Z1815,Z3885,Z495⟩,⟨Z985,Z2235,(R (R Z4922 u12 12) u76 76),Z985⟩,⟨(R Z1199 u88 88),(R Z2678 u124 124),(R (R (R Z5041 u12 12) u76 76) u127 127),(R Z1199 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1355,(R u39 Z2795 39),(R (R Z6806 u24 24) u88 88)⟩,⟨Z294,(R u126 (R u93 Z1536 93) 126),Z3357,Z7720⟩,⟨(R Z561 u76 76),Z1871,(R (R (R Z4118 u12 12) u76 76) u127 127),(R Z561 u76 76)⟩,⟨Z1030,(R u45 (R u39 Z2397 39) 45),(R (R Z4954 u12 12) u76 76),Z1030⟩⟩,⟨⟨(R u65 Z125 65),Z1395,(R u113 Z2928 113),(R (R Z6984 u40 40) u104 104)⟩,⟨Z347,(R (R Z1629 u16 16) u64 64),Z3613,Z347⟩,⟨(R u112 (R u80 Z807 80) 112),(R u39 Z1990 39),(R (R Z4736 u12 12) u76 76),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u93 Z1088 93),(R u113 Z2551 113),(R (R Z4979 u12 12) u76 76),(R u93 Z1088 93)⟩⟩,⟨⟨(R Z188 u76 76),Z1418,Z3005,(R (R (R (R Z7335 u24 24) u40 40) u88 88) u104 104)⟩,⟨(R u1 Z408 1),Z1756,Z3799,(R u1 Z408 1)⟩,⟨Z931,Z2182,(R (R Z4907 u12 12) u76 76),Z931⟩,⟨Z1167,(R u113 Z2617 113),(R (R (R Z5006 u12 12) u76 76) u96 96),Z1167⟩⟩,⟨⟨Z262,(R u93 Z1485 93),(R u44 Z3068 44),(R (R (R (R Z7635 u24 24) u40 40) u88 88) u104 104)⟩,⟨(R Z506 u76 76),Z1821,(R (R Z4050 u12 12) u76 76),(R Z506 u76 76)⟩,⟨Z991,(R (R Z2240 u108 108) u111 111),(R (R Z4927 u12 12) u76 76),Z991⟩,⟨(R u93 Z1286 93),(R u113 Z2713 113),(R (R (R (R Z5051 u12 12) u76 76) u120 120) u124 124),(R u93 Z1286 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1304,Z2738,(R Z5219 u124 124)⟩,⟨Z277,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R (R (R Z7661 u24 24) u40 40) u88 88) u104 104)⟩,⟨Z512,(R u44 Z1833 44),(R (R Z4062 u12 12) u76 76),Z512⟩,⟨Z999,(R (R u44 (R Z2264 u12 12) 44) u48 48),(R (R (R Z4934 u12 12) u76 76) u124 124),Z999⟩⟩,⟨⟨(R u65 Z67 65),Z1360,(R (R Z2835 u120 120) u127 127),(R (R Z6825 u24 24) u88 88)⟩,⟨Z308,(R u29 Z1557 29),Z3451,(R (R Z7742 u40 40) u104 104)⟩,⟨(R (R Z694 u13 13) u16 16),(R Z1920 u103 103),(R Z4406 u120 120),(R (R Z694 u13 13) u16 16)⟩,⟨(R Z1038 u88 88),(R u113 Z2507 113),(R (R (R Z4963 u12 12) u76 76) u124 124),(R Z1038 u88 88)⟩⟩,⟨⟨(R u65 Z130 65),Z1404,Z2946,(R (R Z7095 u24 24) u88 88)⟩,⟨(R Z352 u103 103),(R u49 (R u1 Z1675 1) 49),Z3618,(R Z352 u103 103)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2110 109),(R (R Z4741 u12 12) u76 76),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1127,(R u113 Z2557 113),(R (R (R Z4991 u12 12) u76 76) u96 96),Z1127⟩⟩,⟨⟨(R u65 Z221 65),Z1428,Z3041,(R (R Z7501 u24 24) u88 88)⟩,⟨(R u65 Z452 65),Z1763,Z3835,(R u65 Z452 65)⟩,⟨Z967,(R (R Z2188 u108 108) u110 110),(R (R Z4912 u12 12) u76 76),Z967⟩,⟨Z1191,Z2653,(R (R (R Z5020 u12 12) u76 76) u127 127),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1342,(R u126 Z2769 126),(R Z5302 u127 127)⟩,⟨Z285,(R u29 Z1506 29),Z3323,(R (R (R (R Z7665 u24 24) u40 40) u88 88) u104 104)⟩,⟨Z551,Z1854,(R (R (R Z4079 u12 12) u76 76) u96 96),Z551⟩,⟨Z1009,(R u109 Z2322 109),(R (R Z4940 u12 12) u76 76),Z1009⟩⟩,⟨⟨(R u65 Z71 65),Z1376,Z2841,(R (R Z6840 u40 40) u104 104)⟩,⟨Z317,(R u29 Z1568 29),Z3460,(R (R Z7774 u40 40) u104 104)⟩,⟨(R (R Z722 u77 77) u110 110),Z1957,(R Z4499 u120 120),(R (R Z722 u77 77) u110 110)⟩,⟨Z1042,(R u113 Z2514 113),(R (R (R Z4968 u12 12) u76 76) u96 96),Z1042⟩⟩,⟨⟨Z173,Z1409,Z2982,Z7143⟩,⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R u113 (R u65 Z1704 65) 113),Z3684,(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z894,(R u109 Z2122 109),(R (R (R Z4747 u12 12) u76 76) u120 120),Z894⟩,⟨Z1140,(R u113 Z2604 113),(R (R Z4996 u12 12) u76 76),Z1140⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z3048 u124 124) u127 127),(R (R Z7567 u24 24) u88 88)⟩,⟨Z477,Z1801,Z3881,Z477⟩,⟨Z979,(R u44 Z2199 44),(R (R (R Z4918 u12 12) u76 76) u124 124),Z979⟩,⟨(R Z1196 u88 88),(R (R Z2675 u120 120) u124 124),(R (R (R Z5028 u12 12) u76 76) u127 127),(R Z1196 u88 88)⟩⟩⟩,⟨⟨⟨Z35,Z1351,Z2779,(R (R Z6736 u24 24) u88 88)⟩,⟨Z291,(R u126 (R u93 Z1533 93) 126),Z3337,(R (R Z7707 u40 40) u104 104)⟩,⟨Z557,(R Z1868 u108 108),(R (R (R Z4107 u12 12) u76 76) u120 120),Z557⟩,⟨Z1023,(R u45 Z2394 45),(R (R (R Z4949 u12 12) u76 76) u124 124),Z1023⟩⟩,⟨⟨(R u65 Z116 65),Z1392,(R Z2916 u61 61),(R (R Z6858 u40 40) u104 104)⟩,⟨Z332,(R u93 Z1593 93),Z3540,(R (R Z7812 u40 40) u104 104)⟩,⟨(R u80 Z755 80),(R (R Z1972 u104 104) u110 110),(R (R Z4733 u12 12) u76 76),(R u80 Z755 80)⟩,⟨(R u93 Z1077 93),Z2522,(R (R (R Z4975 u12 12) u76 76) u120 120),(R u93 Z1077 93)⟩⟩,⟨⟨Z180,Z1413,(R Z2996 u124 124),(R (R (R (R Z7230 u24 24) u40 40) u88 88) u104 104)⟩,⟨(R u80 Z384 80),Z1750,Z3763,(R u80 Z384 80)⟩,⟨Z923,(R u44 Z2150 44),(R (R Z4904 u12 12) u76 76),Z923⟩,⟨(R Z1145 u88 88),(R u113 Z2614 113),(R (R (R Z5002 u12 12) u76 76) u96 96),(R Z1145 u88 88)⟩⟩,⟨⟨Z255,(R u29 Z1474 29),(R u44 Z3060 44),(R (R Z7574 u24 24) u88 88)⟩,⟨Z502,(R Z1817 u103 103),Z3886,Z502⟩,⟨Z986,(R (R Z2236 u108 108) u111 111),(R (R Z4923 u12 12) u76 76),Z986⟩,⟨Z1200,(R (R Z2679 u120 120) u124 124),(R (R (R Z5043 u12 12) u76 76) u120 120),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1356,Z2796,(R (R Z6818 u24 24) u88 88)⟩,⟨Z295,Z1553,Z3393,Z7721⟩,⟨(R Z562 u76 76),(R u45 (R u39 Z1873 39) 45),(R (R (R Z4119 u12 12) u76 76) u127 127),(R Z562 u76 76)⟩,⟨Z1031,(R u45 Z2398 45),(R (R (R Z4955 u12 12) u76 76) u96 96),Z1031⟩⟩,⟨⟨(R u65 Z126 65),Z1396,(R u113 Z2933 113),(R (R Z7010 u40 40) u104 104)⟩,⟨(R Z348 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),Z3614,(R Z348 u103 103)⟩,⟨(R u112 (R u80 Z812 80) 112),(R (R u39 Z1998 39) u40 40),(R (R Z4737 u12 12) u76 76),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1091,(R u113 Z2552 113),(R (R (R Z4980 u12 12) u76 76) u96 96),Z1091⟩⟩,⟨⟨(R Z189 u76 76),Z1420,Z3006,(R (R Z7341 u24 24) u88 88)⟩,⟨(R u65 Z434 65),Z1759,Z3823,(R u65 Z434 65)⟩,⟨Z932,(R (R Z2183 u108 108) u110 110),(R (R Z4908 u12 12) u76 76),Z932⟩,⟨(R Z1170 u24 24),Z2628,(R (R (R (R Z5008 u12 12) u76 76) u96 96) u120 120),(R Z1170 u24 24)⟩⟩,⟨⟨Z263,(R u93 Z1486 93),(R u44 Z3072 44),(R (R Z7637 u24 24) u88 88)⟩,⟨(R Z507 u76 76),Z1822,(R (R Z4051 u12 12) u76 76),(R Z507 u76 76)⟩,⟨Z992,(R Z2241 u111 111),(R (R Z4928 u12 12) u76 76),Z992⟩,⟨(R u93 Z1287 93),(R u113 Z2714 113),(R (R (R (R Z5053 u12 12) u76 76) u120 120) u127 127),(R u93 Z1287 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1329,Z2747,Z5229⟩,⟨Z281,(R u29 Z1501 29),(R (R Z3232 u61 61) u64 64),(R (R (R (R Z7662 u24 24) u40 40) u88 88) u104 104)⟩,⟨Z531,(R u44 Z1838 44),(R (R Z4066 u12 12) u76 76),Z531⟩,⟨Z1003,(R (R u44 (R Z2267 u12 12) 44) u48 48),(R (R (R Z4936 u12 12) u76 76) u127 127),Z1003⟩⟩,⟨⟨(R u65 Z68 65),Z1368,(R (R Z2836 u103 103) u120 120),(R (R Z6826 u24 24) u88 88)⟩,⟨(R u39 Z309 39),(R u29 Z1565 29),Z3452,(R (R Z7744 u40 40) u104 104)⟩,⟨(R (R Z695 u13 13) u16 16),Z1924,(R Z4407 u120 120),(R (R Z695 u13 13) u16 16)⟩,⟨Z1039,(R u113 Z2510 113),(R (R (R Z4965 u12 12) u76 76) u127 127),Z1039⟩⟩,⟨⟨Z139,Z1406,Z2949,(R (R (R (R Z7110 u24 24) u40 40) u88 88) u104 104)⟩,⟨Z353,(R u49 (R u1 Z1678 1) 49),Z3619,Z353⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2115 109),(R (R Z4742 u12 12) u76 76),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1128,(R u113 Z2558 113),(R (R Z4992 u12 12) u76 76),Z1128⟩⟩,⟨⟨(R u65 Z226 65),Z1431,Z3045,(R (R (R (R Z7504 u24 24) u40 40) u88 88) u104 104)⟩,⟨(R Z455 u77 77),Z1765,Z3860,(R Z455 u77 77)⟩,⟨Z968,Z2189,(R (R Z4914 u12 12) u76 76),Z968⟩,⟨Z1192,Z2654,(R (R Z5023 u12 12) u76 76),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1347,Z2770,(R (R Z5311 u124 124) u127 127)⟩,⟨Z286,(R u29 Z1508 29),Z3327,(R (R Z7676 u24 24) u88 88)⟩,⟨Z554,Z1860,(R (R Z4086 u12 12) u76 76),Z554⟩,⟨Z1017,(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125),(R (R (R Z4941 u12 12) u76 76) u96 96),Z1017⟩⟩,⟨⟨(R u1 Z89 1),Z1380,(R (R (R Z2864 u24 24) u40 40) u64 64),Z6842⟩,⟨(R u39 Z318 39),(R u29 Z1569 29),Z3464,(R (R Z7804 u40 40) u104 104)⟩,⟨Z724,Z1960,(R (R Z4539 u96 96) u120 120),Z724⟩,⟨(R u29 Z1044 29),(R u113 Z2515 113),(R (R Z4969 u12 12) u76 76),(R u29 Z1044 29)⟩⟩,⟨⟨Z174,Z1410,(R u126 Z2989 126),(R (R Z7146 u40 40) u104 104)⟩,⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R u113 (R u65 Z1705 65) 113),Z3729,(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z920,(R u109 Z2128 109),(R (R (R Z4748 u12 12) u76 76) u124 124),Z920⟩,⟨(R Z1142 u88 88),(R u113 Z2605 113),(R (R (R Z4998 u12 12) u76 76) u120 120),(R Z1142 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z3050 u124 124) u127 127),(R (R Z7568 u24 24) u88 88)⟩,⟨Z478,(R Z1813 u103 103),Z3882,Z478⟩,⟨Z980,Z2229,(R (R (R Z4920 u12 12) u76 76) u127 127),Z980⟩,⟨(R Z1197 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z5036 u12 12) u76 76),(R Z1197 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1353,(R u126 Z2780 126),(R (R Z6740 u40 40) u104 104)⟩,⟨Z292,(R u93 Z1534 93),Z3339,(R (R Z7708 u40 40) u104 104)⟩,⟨Z558,(R (R Z1869 u104 104) u108 108),(R (R (R Z4110 u12 12) u76 76) u124 124),Z558⟩,⟨Z1025,(R u45 Z2395 45),(R (R (R Z4951 u12 12) u76 76) u127 127),Z1025⟩⟩,⟨⟨(R u65 Z117 65),Z1393,(R u113 Z2921 113),(R (R Z6859 u40 40) u104 104)⟩,⟨Z340,(R (R Z1627 u16 16) u24 24),Z3564,(R (R Z7813 u40 40) u104 104)⟩,⟨(R u80 Z758 80),(R (R Z1974 u104 104) u110 110),(R (R Z4734 u12 12) u76 76),(R u80 Z758 80)⟩,⟨(R u93 Z1082 93),(R u113 Z2549 113),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u93 Z1082 93)⟩⟩,⟨⟨Z183,Z1414,Z2999,(R (R Z7320 u24 24) u88 88)⟩,⟨(R u80 Z390 80),Z1751,Z3774,(R u80 Z390 80)⟩,⟨Z926,(R u44 Z2152 44),(R (R Z4905 u12 12) u76 76),Z926⟩,⟨Z1146,(R u113 Z2615 113),(R (R (R Z5003 u12 12) u76 76) u96 96),Z1146⟩⟩,⟨⟨Z256,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u44 Z3062 44),(R (R Z7575 u24 24) u88 88)⟩,⟨Z504,Z1818,(R (R Z3974 u12 12) u76 76),Z504⟩,⟨Z988,(R (R Z2237 u108 108) u111 111),(R (R Z4925 u12 12) u76 76),Z988⟩,⟨(R u29 Z1255 29),(R (R Z2680 u120 120) u124 124),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u29 Z1255 29)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1357,(R u39 Z2797 39),(R (R Z6819 u24 24) u88 88)⟩,⟨Z297,(R u29 Z1554 29),Z3395,Z7730⟩,⟨(R Z563 u76 76),(R u109 Z1905 109),(R Z4175 u120 120),(R Z563 u76 76)⟩,⟨Z1035,(R u49 Z2490 49),(R (R Z4956 u12 12) u76 76),Z1035⟩⟩,⟨⟨(R u65 Z127 65),Z1400,(R u113 Z2934 113),Z7059⟩,⟨(R Z349 u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),Z3615,(R Z349 u103 103)⟩,⟨(R u112 (R u80 Z818 80) 112),(R (R u39 Z2001 39) u40 40),(R (R Z4738 u12 12) u76 76),(R u112 (R u80 Z818 80) 112)⟩,⟨Z1095,(R u113 Z2554 113),(R (R (R Z4987 u12 12) u76 76) u120 120),Z1095⟩⟩,⟨⟨(R Z191 u76 76),Z1422,Z3008,(R (R Z7362 u40 40) u104 104)⟩,⟨(R u65 Z441 65),Z1760,Z3826,(R u65 Z441 65)⟩,⟨Z933,(R (R Z2184 u108 108) u110 110),(R (R Z4909 u12 12) u76 76),Z933⟩,⟨(R Z1172 u24 24),Z2645,(R (R (R (R Z5009 u12 12) u76 76) u96 96) u124 124),(R Z1172 u24 24)⟩⟩,⟨⟨Z265,(R u93 Z1489 93),(R Z3074 u64 64),(R (R Z7641 u24 24) u88 88)⟩,⟨(R Z508 u76 76),(R u44 Z1826 44),(R (R Z4054 u12 12) u76 76),(R Z508 u76 76)⟩,⟨Z993,(R u44 Z2245 44),(R (R Z4930 u12 12) u76 76),Z993⟩,⟨(R u93 Z1292 93),(R u113 Z2719 113),(R (R (R (R Z5055 u12 12) u76 76) u124 124) u127 127),(R u93 Z1292 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13298 ok13298)
