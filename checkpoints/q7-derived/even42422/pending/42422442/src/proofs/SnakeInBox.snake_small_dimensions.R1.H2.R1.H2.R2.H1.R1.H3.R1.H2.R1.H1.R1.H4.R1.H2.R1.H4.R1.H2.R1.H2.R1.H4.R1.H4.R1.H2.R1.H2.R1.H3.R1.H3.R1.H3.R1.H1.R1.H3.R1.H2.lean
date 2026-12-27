import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s22746 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13691805772) (lf 286725) (lf 286725)) (node (lf 131403384938639) (lf 16912449614) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200348022960848916) (lf 6789194527430081380360) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8389566573)) (node (node (lf 1155085) (lf 638992) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 1130533258238197772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 7674638246268285353998) (lf 8523604055) (lf 8523604055)) (lf 3457325)) (node (node (lf 12282159239) (lf 1117004865827602462) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 1130511269750145062) (lf 12819292335) (lf 12819292335)) (node (lf 13282196222757368004680) (lf 127554489745446) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3162479)) (node (node (lf 3825508361) (lf 117659421818926) (lf 3825508361) (lf 3825508361)) (node (lf 1044945627757707400) (lf 1044943975603830854) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905641074869) (lf 1597470))) (node (node (node (lf 7158066364012550996100) (lf 1335392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 138555109113976) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 129751499767816) (lf 135804653068487) (lf 135804653068487)) (lf 1148555360443547838)) (node (node (lf 17043571204107) (lf 1116987273641295900) (lf 17043571204107) (lf 17043571204107)) (node (lf 16711622837) (lf 936833944174329870) (lf 16711622837) (lf 16711622837)) (node (lf 1990885) (lf 6789149498030877360148) (lf 1990885) (lf 1990885)) (lf 3178821)) (node (node (lf 1269899) (lf 16912449566) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 828759092217905179) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590604) (lf 129754720993336) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3383707)) (node (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 16846225512) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 113038991888536552793096246) (lf 11544059948))) (node (node (node (lf 13221666949) (lf 139646432673808) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573477) (lf 1130511267736879112) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 9002749775282748817420) (lf 2056413) (lf 2056413)) (lf 3514795)) (node (node (lf 26939175854089) (lf 1135019264605519900) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564843) (lf 10403086356) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 96768029491236) (lf 7315693637) (lf 7315693637)) (lf 3359055)) (node (node (lf 99517413499013) (lf 918828888426643500) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 1130538758212337712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438094895) (lf 10939531280)) (node (node (lf 97318390292621) (lf 138550679928886) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028331806791) (lf 1130534364192292972) (lf 61028331806791) (lf 61028331806791)) (lf 9372063017957968363734) (lf 95668451147822))) (node (node (node (lf 10134610055) (lf 11677319184) (lf 10134610055) (lf 10134610055)) (node (lf 30239992635415) (lf 747682759690207244) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 9076734909961325903884) (lf 6510321693) (lf 6510321693)) (lf 3391773)) (node (node (lf 1220629) (lf 94564442800158) (lf 1220629) (lf 1220629)) (node (lf 1548469) (lf 1130500274499485732) (lf 1548469) (lf 1548469)) (node (lf 7449927751) (lf 130852890460196) (lf 7449927751) (lf 7449927751)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 98967723868206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1130512371275055172) (lf 44535120437257) (lf 44535120437257)) (lf 68727597867123) (lf 100066497314844)) (node (node (lf 61026184060943) (lf 1144026463994495052) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 7674485120582419595272) (lf 53331750395921) (lf 53331750395921)) (lf 136905775554745) (lf 1144013272338382900)))) (node (node (node (node (lf 1204357) (lf 639043) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 9150548947436481200212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990909030104334484) (lf 8707655911099364409352) (lf 990909030104334484) (lf 990909030104334484)) (lf 1139548161054703836)) (node (node (lf 42334217707533) (lf 16643981328) (lf 42334217707533) (lf 42334217707533)) (node (lf 1515577) (lf 698139315632504846) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 101164599672846) (lf 17114587351) (lf 17114587351)) (lf 3506479)) (node (node (lf 1237141) (lf 138546787237918) (lf 1237141) (lf 1237141)) (node (lf 1564849) (lf 1130517866820010022) (lf 1564849) (lf 1564849)) (node (lf 136355080093924) (lf 8560118009296671146032) (lf 136355080093924) (lf 136355080093924)) (lf 3482023)) (node (node (lf 7046897713) (lf 1135002771931267118) (lf 7046897713) (lf 7046897713)) (node (lf 99740291179273090748661770) (lf 1130534361642156102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9298276040563618513108) (lf 139651063988254))) (node (node (node (lf 2483101701) (lf 16643981347) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579221) (lf 1130480481410842632) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108003719927611542) (lf 6493893502061884063756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523849825)) (node (node (lf 25840603750411) (lf 11677319196) (lf 25840603750411) (lf 25840603750411)) (node (lf 1007677) (lf 1130531059349127182) (lf 1007677) (lf 1007677)) (node (lf 1990887) (lf 9076536757075279380502) (lf 1990887) (lf 1990887)) (lf 3162439)) (node (node (lf 10478164998020038606860) (lf 783720899605282860) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681079912863791333380) (lf 1130511270421233712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307900154029) (lf 8560226106682844512324) (lf 130307900154029) (lf 130307900154029)) (lf 10938990608)) (node (node (lf 59926403964941) (lf 1144013269855109172) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 16846274670) (lf 112713566560397) (lf 112713566560397)) (lf 136905775538359) (lf 1116987273641484332))) (node (node (node (lf 1543577607) (lf 139646432690192) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025317) (lf 10402988040) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 91268860657676) (lf 2056415) (lf 2056415)) (lf 3326217)) (node (node (lf 44531361882121) (lf 14227767324) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466523) (lf 738675561106538518) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 101166076067876) (lf 15638241477) (lf 15638241477)) (lf 3211601)) (node (node (lf 1026919682631049378) (lf 11543363628) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 963880284776317062) (lf 1130512370469748792) (lf 963880284776317062) (lf 963880284776317062)) (lf 139654017663206) (lf 548880)) (node (node (lf 130304007577765) (lf 13422411848) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 1130538762373087342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372063017957162926262) (lf 1116988376039227438))) (node (node (node (lf 13356032135) (lf 98962489376784) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 828739301008433164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 6125057700878335901710) (lf 6241755165) (lf 6241755165)) (lf 3522845)) (node (node (lf 29139004465157) (lf 900815587817930782) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091061) (lf 1130512369127571492) (lf 16980091061) (lf 16980091061)) (node (lf 16577798375) (lf 7674638259462424887334) (lf 16577798375) (lf 16577798375)) (lf 3490145)) (node (node (lf 3825524773) (lf 100067235512366) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147973) (lf 16845930564) (lf 128106595147973) (lf 128106595147973)) (lf 68727329169461) (lf 548892)) (node (node (lf 91277957943850287122169894) (lf 117661435084876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027423944) (lf 6125057697579801018376) (lf 14027423944) (lf 14027423944)) (lf 1121531563521933496) (lf 107214598307894)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (node (lf 3288719377) (lf 139652204838996) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269653250196) (lf 101164197019656) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9335178535360133824700)) (node (node (lf 112711552835717) (lf 116553869934620) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639541) (lf 1130494775464869902) (lf 8120639541) (lf 8120639541)) (node (lf 876645) (lf 7674728318260832927758) (lf 876645) (lf 876645)) (lf 3506487)) (node (node (lf 12416376969) (lf 1144030862041055262) (lf 12416376969) (lf 12416376969)) (node (lf 104466222612656) (lf 1130531060959739942) (lf 104466222612656) (lf 104466222612656)) (node (lf 1925227) (lf 9076626843361478115376) (lf 1925227) (lf 1925227)) (lf 3309943)) (node (node (lf 3154485291) (lf 9372080992216517935150) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1130538759688732742) (lf 1679437) (lf 1679437)) (lf 9298262528114529304756) (lf 819749701120606252))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 738675560167014408) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 9076437672385918910476) (lf 761931) (lf 761931)) (lf 3187075)) (node (node (lf 9597698182) (lf 12214255644) (lf 9597698182) (lf 9597698182)) (node (lf 417835) (lf 1098963530759962638) (lf 417835) (lf 417835)) (node (lf 1925315) (lf 7674674279463350894614) (lf 1925315) (lf 1925315)) (lf 3293511)) (node (node (lf 10551960982613777399822) (lf 810742497369554988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 11812429872) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127393965) (lf 8560226107782356140102) (lf 139104127393965) (lf 139104127393965)) (lf 107214061027344)) (node (node (lf 59927477723173) (lf 112162400469046) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886822541) (lf 16846340214) (lf 130305886822541) (lf 130305886822541)) (lf 136905775440087) (lf 1144008871808360492))) (node (node (node (lf 2617368583) (lf 11543085072) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 1130533257969762312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 7674674273965792755724) (lf 1728667) (lf 1728667)) (lf 3244303)) (node (node (lf 10035389090457605750796) (lf 786460) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 2056347) (lf 1130504671606538262) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 107763145932836) (lf 15906676901) (lf 15906676901)) (lf 3539285)) (node (node (lf 3691372583) (lf 11543511084) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 16845832248) (lf 1646665) (lf 1646665)) (lf 139654017630382) (lf 138546787147792)) (node (node (lf 130303739076749) (lf 13422559304) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 6493884492663606050824) (lf 1712209) (lf 1712209)) (lf 66528440393833) (lf 1144009973803499566))) (node (node (node (lf 9740205138888510980100) (lf 12214255632) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107859607) (lf 891797947766325260) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353229) (lf 8560027918612425900046) (lf 16980353229) (lf 16980353229)) (lf 3473695)) (node (node (lf 12147925125) (lf 11677319198) (lf 12147925125) (lf 12147925125)) (node (lf 4228309023) (lf 1062939682415673380) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 7674674288259443916838) (lf 16040911047) (lf 16040911047)) (lf 3178857)) (node (node (lf 3288653833) (lf 918829987938271278) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147913) (lf 1071964473856475204) (lf 128106595147913) (lf 128106595147913)) (lf 136905641320629) (lf 95668450738206)) (node (node (lf 97318524510375) (lf 138552156323916) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839167571) (lf 8560027915313891016712) (lf 5839167571) (lf 5839167571)) (lf 136905574121656) (lf 1135007172595253302)))) (node (node (node (node (lf 1335435) (lf 117660831187030) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 108860778528776) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 140204310388959)) (node (node (lf 112161729912970) (lf 139646432690204) (lf 112161729912970) (lf 112161729912970)) (node (lf 1515703) (lf 1130504671069667342) (lf 1515703) (lf 1515703)) (node (lf 876579) (lf 127552879132686) (lf 876579) (lf 876579)) (lf 3473723)) (node (node (lf 101165137297544) (lf 136347495694366) (lf 101165137297544) (lf 101165137297544)) (node (lf 680003) (lf 1130534359494672422) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 114361557975096) (lf 16040943787) (lf 16040943787)) (lf 3391869)) (node (node (lf 11611234443) (lf 109963242962996) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 1071971070926241872) (lf 59928820162573) (lf 59928820162573)) (lf 69827109511223) (lf 107213927071788))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 1130500272620437512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608356753915930) (lf 6493992581253686394892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3318163)) (node (node (lf 95667109314694) (lf 954875276826345500) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 792718756500865044) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 91270471270436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391821)) (node (node (lf 1400995) (lf 7527172396562072010796) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 1062946279485440048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135037413930401964) (lf 134154378182736) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 112163272884240)) (node (node (lf 90673421184014633310388236) (lf 117659958689846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 1130537662458789992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204310421687) (lf 918841538044854318))) (node (node (node (lf 9597689991) (lf 900815587817930768) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 1130537656016338952) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 8781478918390379118604) (lf 1810525) (lf 1810525)) (lf 3522833)) (node (node (lf 12013707411) (lf 16643981340) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 16845553686) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 9002902910864219226148) (lf 1892455) (lf 1892455)) (lf 3539287)) (node (node (lf 127005875364007) (lf 136350985551916) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1071957876786708536) (lf 57729796874311) (lf 57729796874311)) (lf 16577880275) (lf 94568939094044)) (node (node (lf 8707709974640019669132) (lf 9298276015816687157320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523123217) (lf 6051171642093026263048) (lf 44535523123217) (lf 44535523123217)) (lf 8121131113) (lf 12080144436))) (node (node (node (lf 1006739467) (lf 13422362640) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322663) (lf 16845471756) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338127) (lf 7674593210272011567118) (lf 6510338127) (lf 6510338127)) (lf 3326247)) (node (node (lf 47832447049751) (lf 100062001020958) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1130500274633703462) (lf 8523341855) (lf 8523341855)) (node (lf 15503777959) (lf 9002839861568947552294) (lf 15503777959) (lf 15503777959)) (lf 3195245)) (node (node (lf 7046750217) (lf 95663954706478) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035209) (lf 936857584546742342) (lf 128107132035209) (lf 128107132035209)) (lf 139104933028053) (lf 10939531294)) (node (node (lf 97318524477583) (lf 14362001486) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309215443) (lf 7674593206973476683784) (lf 16309215443) (lf 16309215443)) (lf 2089211) (lf 13423370312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117004865827602499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010555477762724118670) (lf 17046683726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262509879316) (lf 7674638242969750470664) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 114852565098911132447113276)) (node (node (lf 24740957888523) (lf 14227767312) (lf 24740957888523) (lf 24740957888523)) (node (lf 9076626847213796245654) (lf 1071941932861472780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054815) (lf 96766553096206) (lf 6376054815) (lf 6376054815)) (lf 3506477)) (node (node (lf 14429642887) (lf 117653516173342) (lf 14429642887) (lf 14429642887)) (node (lf 17114325175) (lf 891803996086911014) (lf 17114325175) (lf 17114325175)) (node (lf 136904835915977) (lf 129753513033766) (lf 136904835915977) (lf 136904835915977)) (lf 3244399)) (node (node (lf 7046897701) (lf 9371909855430677545006) (lf 7046897701) (lf 7046897701)) (node (lf 1044949476249747592) (lf 1044943973456347206) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104664461525) (lf 138546787147806))) (node (node (node (lf 1089541) (lf 786499) (lf 1089541) (lf 1089541)) (node (lf 16308953267) (lf 139654620758136) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 134149546344456) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1148555359906676926)) (node (node (lf 25840603766799) (lf 1144008871808172060) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 10403037198) (lf 16711622837) (lf 16711622837)) (node (lf 1876163) (lf 9002803822876323872788) (lf 1876163) (lf 1876163)) (lf 3195205)) (node (node (lf 10478020865789331144716) (lf 17046683678) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 828759098861748272) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429720636300764741676) (lf 134152767569976) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3211649)) (node (node (lf 26941055131685) (lf 117659824472116) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 15838961772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 113039213249465437307715638) (lf 11543273516))) (node (node (node (lf 13221798021) (lf 112155286552592) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 891797947497889800) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 6494001588452941152268) (lf 1810587) (lf 1810587)) (lf 3178761)) (node (node (lf 44531361898505) (lf 6443089948) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564827) (lf 16845537300) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 8560081973902582349860) (lf 7852564549) (lf 7852564549)) (lf 3408207)) (node (node (lf 125906229502117) (lf 112161729380396) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 882806692436803640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13503516619794991923246) (lf 6442999824)) (node (node (lf 130304007577771) (lf 139650191573046) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523106831) (lf 1130537662727225452) (lf 44535523106831) (lf 44535523106831)) (lf 9372063017957968363702) (lf 107214061436974))) (node (node (node (lf 11208351879) (lf 1116988373152940048) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 1130494775330652172) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 134149814779916) (lf 6241820749) (lf 6241820749)) (lf 3440925)) (node (node (lf 29139004465171) (lf 11543085086) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548461) (lf 828752501791981604) (lf 1548461) (lf 1548461)) (node (lf 7986798663) (lf 134151425392676) (lf 7986798663) (lf 7986798663)) (lf 3375457)) (node (node (lf 1035927981061849222) (lf 819750794927980590) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 936856485035114564) (lf 57729259970569) (lf 57729259970569)) (lf 68727329415253) (lf 112163272884252)) (node (node (lf 61026049810447) (lf 954875277631717452) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750363153) (lf 78074452492296) (lf 53331750363153) (lf 53331750363153)) (lf 136905775456441) (lf 100060793167926)))) (node (node (node (node (lf 1335429) (lf 1597518) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 14227865684) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 8781442887394336833544) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1139548161054703804)) (node (node (lf 42334217805837) (lf 16912449552) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 698140415144149006) (lf 3825655861) (lf 3825655861)) (node (lf 17047478486) (lf 8560117990604973473806) (lf 17047478486) (lf 17047478486)) (lf 3391797)) (node (node (lf 10134659209) (lf 139646433083422) (lf 10134659209) (lf 10134659209)) (node (lf 1548473) (lf 11141341222) (lf 1548473) (lf 1548473)) (node (lf 128108541542600) (lf 8707691961886615994416) (lf 128108541542600) (lf 128108541542600)) (lf 3277173)) (node (node (lf 7046832137) (lf 136351119769646) (lf 7046832137) (lf 7046832137)) (node (lf 15772262603) (lf 1098987171132375110) (lf 15772262603) (lf 15772262603)) (lf 9298276040563618513076) (lf 783720904101576748))) (node (node (node (lf 4630585349) (lf 16643981379) (lf 4630585349) (lf 4630585349)) (node (lf 29140480991253) (lf 698136016694919176) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 7674485122781442850828) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8523817057)) (node (node (lf 43433863667727) (lf 98962489376796) (lf 43433863667727) (lf 43433863667727)) (node (lf 516147) (lf 1062934733740933134) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 6494001593950499291158) (lf 1892547) (lf 1892547)) (lf 3211591)) (node (node (lf 10551816850382935736334) (lf 95669054717996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115941660810297348) (lf 891809493645049904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590605) (lf 129755526299716) (lf 139104127590605) (lf 139104127590605)) (lf 94568939094032)) (node (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 16375832692) (lf 130306155323589) (lf 130306155323589)) (lf 140204444672231) (lf 1135001675037114412))) (node (node (node (lf 2617319431) (lf 783720896249823248) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 16845438984) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 6789194529629104635916) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 44533509398541) (lf 1135023662652096540) (lf 44533509398541) (lf 44533509398541)) (node (lf 2056371) (lf 747682760361295894) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 8560118002699601379364) (lf 15638241445) (lf 15638241445)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 116559775957036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 936849887965347896) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1144045712696983726) (lf 1597456)) (node (node (lf 103915728511117) (lf 1144024264971239496) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 1130538762775740532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372058511608756486326) (lf 1135002774548742190))) (node (node (node (lf 7305658333200028598407) (lf 12080021520) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730988573316399126) (lf 828747552983023628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 6493992582353198022670) (lf 8389369885) (lf 8389369885)) (lf 3359007)) (node (node (lf 46732801187861) (lf 95662746484766) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 11007123492) (lf 16980091053) (lf 16980091053)) (node (lf 15638257863) (lf 8560081975002093977638) (lf 15638257863) (lf 15638257863)) (lf 3514795)) (node (node (lf 2617548809) (lf 9371765740242601426990) (lf 2617548809) (lf 2617548809)) (node (lf 110514274869385) (lf 1044942876092203076) (lf 110514274869385) (lf 110514274869385)) (lf 112434528969722038816768052) (lf 1597468)) (node (node (lf 91277957880799342247591950) (lf 13690994764) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712332) (lf 6493992579054663139336) (lf 1712332) (lf 1712332)) (lf 136905708437688) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 3288702993) (lf 14362083414) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 8560117987306438590472) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 94567463469188) (lf 6442696732) (lf 94567463469188) (lf 94567463469188)) (node (lf 12416639157) (lf 792718756098211854) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 114358739402766) (lf 942181) (lf 942181)) (lf 3359035)) (node (node (lf 1220745) (lf 14362001438) (lf 1220745) (lf 1220745)) (node (lf 565315) (lf 1062940781927301158) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 114361021104176) (lf 7449976939) (lf 7449976939)) (lf 3449251)) (node (node (lf 7181017131) (lf 819754094670823476) (lf 7181017131) (lf 7181017131)) (node (lf 44535388921925) (lf 13959913552) (lf 44535388921925) (lf 44535388921925)) (lf 9298276040562678857908) (lf 918828892922937388))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 747682759421771784) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 6051198665889813790732) (lf 778323) (lf 778323)) (lf 3195139)) (node (node (lf 95667109314694) (lf 918844280247222300) (lf 95667109314694) (lf 95667109314694)) (node (lf 94905178124558540946620442) (lf 1107970730014720014) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925283) (lf 6494001601647080685604) (lf 1925283) (lf 1925283)) (lf 3342663)) (node (node (lf 319523) (lf 98967589650476) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 16845766704) (lf 125908377247941) (lf 125908377247941)) (node (lf 1135037413930598604) (lf 127557308317776) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 98966985670672)) (node (node (lf 59926403915789) (lf 100062001217590) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 1130533264412213352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905775440055) (lf 810743601377476654))) (node (node (node (lf 4764852231) (lf 1116987273641295888) (lf 4764852231) (lf 4764852231)) (node (lf 9002839869819446395028) (lf 1071941932593037320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 101164465455116) (lf 2056395) (lf 2056395)) (lf 3375377)) (node (node (lf 10035389090457605750792) (lf 136347495694364) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9224227824150015983770) (lf 891797948437413910) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 108862657576996) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 3154436103) (lf 1116987273641721900) (lf 3154436103) (lf 3154436103)) (node (lf 44535120453701) (lf 1044936279022436408) (lf 44535120453701) (lf 44535120453701)) (lf 7986913395) (lf 139648916504592)) (node (node (lf 6936768500368374268044) (lf 1117002666804510792) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 6789032397843495747592) (lf 53331750412365) (lf 53331750412365)) (lf 8121147497) (lf 1144009971319988270))) (node (node (node (lf 13490004103) (lf 1116992771199516688) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669479) (lf 1130512367516958732) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297895628) (lf 8781388847497343172622) (lf 138553297895628) (lf 138553297895628)) (lf 3490079)) (node (node (lf 14295670933) (lf 1144009971319816222) (lf 14295670933) (lf 14295670933)) (node (lf 8523341879) (lf 1071946881670430756) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 101166210285606) (lf 16040911015) (lf 16040911015)) (lf 3211625)) (node (node (lf 7046832167) (lf 112161863598126) (lf 7046832167) (lf 7046832167)) (node (lf 128107132035269) (lf 1130534361507938372) (lf 128107132035269) (lf 128107132035269)) (lf 139104664576213) (lf 98966985670686)) (node (node (lf 97318524510351) (lf 139651667968076) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 8707601867903835865096) (lf 14430150867) (lf 14430150867)) (lf 1024123) (lf 1144014371850010678)))) (node (node (node (node (lf 1597579) (lf 14362001475) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 16643981408) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 114358336749576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204310257855)) (node (node (lf 918828891447050372) (lf 918828887084204060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711622839) (lf 882790748645785614) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 9003083042754686468110) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)) (node (node (lf 237595) (lf 138546787385374) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 1098969578946330662) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 8560226100085774745656) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)) (node (node (lf 15772000427) (lf 112162266251316) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1098992668690514000) (lf 59928551661581) (lf 59928551661581)) (lf 66528440148023) (lf 954857689941966892))) (node (node (node (lf 11074117765) (lf 1144052852273938499) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025196665124454420) (lf 828747552714588168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827037) (lf 6789140486433576091660) (lf 1827037) (lf 1827037)) (lf 3326211)) (node (node (lf 9346855575561) (lf 112156629106716) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548443) (lf 891797948303196180) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 8560036937906308562980) (lf 7315726437) (lf 7315726437)) (lf 3440973)) (node (node (lf 1466531) (lf 9371846803936382615596) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 1130533260654116912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298226494919463764140) (lf 135253889826896) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 10939383824)) (node (node (lf 90673421238059478307651596) (lf 12214599734) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 1108013062084804712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204310323415) (lf 95668451000366))) (node (node (node (lf 10134560903) (lf 918829986595848208) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 1130538755527983112) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 9076626823570268815372) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 12013723795) (lf 16912449564) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 1044920335768289302) (lf 4094009373) (lf 4094009373)) (node (lf 7449944167) (lf 114360215797796) (lf 7449944167) (lf 7449944167)) (lf 3359067)) (node (node (lf 127005338427527) (lf 138550008840236) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 1130534360702631992) (lf 44535120453641) (lf 44535120453641)) (lf 16577880243) (lf 107213926793244)) (node (node (lf 1433647) (lf 9372062992111659581512) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 6124958618387998687240) (lf 53331750412305) (lf 53331750412305)) (lf 66528306077753) (lf 13087703092))) (node (node (node (lf 9597722763) (lf 13690830864) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 1044920335097200652) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 91268994875406) (lf 8523620447) (lf 8523620447)) (lf 3375405)) (node (node (lf 10256632915856606773254) (lf 12214255646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564855) (lf 828753601303609382) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 9076626837863919976486) (lf 1908841) (lf 1908841)) (lf 3244397)) (node (node (lf 3825606693) (lf 11677581358) (lf 3825606693) (lf 3825606693)) (node (lf 1044949476249747652) (lf 1130517868967493702) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104933028021) (lf 13087014942)) (node (node (lf 131403519221927) (lf 786510) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 91268592222216) (lf 14430134419) (lf 14430134419)) (lf 2056435) (lf 954875276826345507))))) (node (node (node (node (node (lf 1106053) (lf 13087014990) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651750) (lf 1135043453861691470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470319301) (lf 96766150443016) (lf 134704470319301) (lf 134704470319301)) (lf 139104664527069)) (node (node (lf 24740957921293) (lf 14362001424) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651826838) (lf 1107970729880502284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6375989279) (lf 8560081961807954444302) (lf 6375989279) (lf 6375989279)) (lf 3359023)) (node (node (lf 14429905047) (lf 6443089950) (lf 14429905047) (lf 14429905047)) (node (lf 17114325167) (lf 1130512369261789222) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899593) (lf 134151559610406) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 7046733833) (lf 11677728814) (lf 7046733833) (lf 7046733833)) (node (lf 1044949476249731208) (lf 1130531063107223622) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104664461493) (lf 139648916504606))) (node (node (node (lf 872488965) (lf 1597536) (lf 872488965) (lf 872488965)) (node (lf 8929043885775664726162) (lf 139654889193596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 6051171644292049518604) (lf 999917328870719638) (lf 999917328870719638)) (lf 9408965512754617893054)) (node (node (lf 43432789811215) (lf 954858784151683100) (lf 43432789811215) (lf 43432789811215)) (node (lf 2039993) (lf 16845488142) (lf 2039993) (lf 2039993)) (node (lf 1876131) (lf 101165002326036) (lf 1876131) (lf 1876131)) (lf 3227973)) (node (node (lf 10478164980977407000588) (lf 7527055302971760164908) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943860034904130) (lf 1130504673351368752) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104127639757) (lf 108864805060676) (lf 139104127639757) (lf 139104127639757)) (lf 1597475)) (node (node (lf 26941055131661) (lf 12080382004) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 16846258284) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204444672243) (lf 13087637548))) (node (node (node (lf 1105927) (lf 245776) (lf 1105927) (lf 1105927)) (node (lf 103916265447589) (lf 1130512367248523272) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 6789149493632830849036) (lf 1827027) (lf 1827027)) (lf 3211529)) (node (node (lf 44533509398543) (lf 639004) (lf 44533509398543) (lf 44533509398543)) (node (lf 2056383) (lf 1044920335634071572) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 8707655926492527198244) (lf 15906709733) (lf 15906709733)) (lf 3457359)) (node (node (lf 125905692565637) (lf 9150503889449974857772) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 1130511270958104632) (lf 127008023060679) (lf 127008023060679)) (lf 140203773485231) (lf 13087014928)) (node (node (lf 103915728511141) (lf 918844280381472840) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028331806735) (lf 1099009161364930670) (lf 61028331806735) (lf 61028331806735)) (lf 9372063017957968232630) (lf 11677491246))) (node (node (node (lf 13355835527) (lf 1144009971319816208) (lf 13355835527) (lf 13355835527)) (node (lf 93694038668630720082395158) (lf 792718755963994124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369941) (lf 7674512145478718750734) (lf 8389369941) (lf 8389369941)) (lf 3473693)) (node (node (lf 46731190509587) (lf 1135001672419213342) (lf 46731190509587) (lf 46731190509587)) (node (lf 2072765) (lf 882795697320525860) (lf 2072765) (lf 2072765)) (node (lf 6912794663) (lf 135250937036836) (lf 6912794663) (lf 6912794663)) (lf 3408225)) (node (node (lf 8486322024707295297670) (lf 7896026214343152943150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1130517868833275972) (lf 57729796874249) (lf 57729796874249)) (lf 68727597867061) (lf 13087014940)) (node (node (lf 61026049777679) (lf 116561923440716) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396576851988690042896) (lf 8559928836122088685576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136905641238713) (lf 963870381587324982)))) (node (node (node (node (lf 1597573) (lf 138551552344142) (lf 1597573) (lf 1597573)) (node (lf 3288719405) (lf 136353669906516) (lf 3288719405) (lf 3288719405)) (node (lf 1098995421161226388) (lf 9002803816279254106120) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1139548161054572732)) (node (node (lf 81000834017446539126980612) (lf 17046683664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136309) (lf 738675560569667598) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401457348688) (lf 8781478919489890746382) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 1237129) (lf 116554675683358) (lf 1237129) (lf 1237129)) (node (lf 1548465) (lf 16845684774) (lf 1548465) (lf 1548465)) (node (lf 136355080093896) (lf 8781478938181588418608) (lf 136355080093896) (lf 136355080093896)) (lf 3309941)) (node (node (lf 7046897673) (lf 138550143057966) (lf 7046897673) (lf 7046897673)) (node (lf 13758980235) (lf 1130537660177088582) (lf 13758980235) (lf 13758980235)) (lf 9298276040563618382004) (lf 878297596391964716))) (node (node (node (lf 4630618117) (lf 16644595832) (lf 4630618117) (lf 4630618117)) (node (lf 31339638464533) (lf 698139315229851656) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 78074720927756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389599329)) (node (node (lf 81605370723237347941498886) (lf 12080021532) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 516139) (lf 1071941932995690510) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 6789194535126662774806) (lf 1892515) (lf 1892515)) (lf 3227975)) (node (node (lf 10551960965571011592206) (lf 9371729710346070769708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 1130512369932877872) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127590573) (lf 134153572876356) (lf 139104127590573) (lf 139104127590573)) (lf 107213926793232)) (node (node (lf 59926672416805) (lf 138550545711156) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 16846323828) (lf 130306155323533) (lf 130306155323533)) (lf 140204444672215) (lf 1135001672419401772))) (node (node (node (lf 4764803079) (lf 918828887084204048) (lf 4764803079) (lf 4764803079)) (node (lf 6936804533563976614036) (lf 1044920334828765192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 7674638245168773726220) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 44533509398537) (lf 117654187327516) (lf 44533509398537) (lf 44533509398537)) (node (lf 1400987) (lf 1130494776001740822) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 8707691955289546227748) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 1026919682161262724) (lf 9371900847131911159852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1130517868027969592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407344877742) (lf 136350381572112)) (node (node (lf 130304812916909) (lf 116561655005256) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 5239505895649074839560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2039929) (lf 1135002771931029550))) (node (node (node (lf 1122313) (lf 100060793061392) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 882790748511567884) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804045) (lf 6789140487533087719438) (lf 14832804045) (lf 14832804045)) (lf 3408159)) (node (node (lf 46732801122309) (lf 963865983540641822) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564735) (lf 16845668388) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 8707655927592038826022) (lf 15638257831) (lf 15638257831)) (lf 3162467)) (node (node (lf 7046750245) (lf 900815588220796974) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035271) (lf 1130531062973005892) (lf 128107132035271) (lf 128107132035271)) (lf 139104933028083) (lf 94568939094046)) (node (node (lf 91277957943850287122169870) (lf 1117004865827766348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712328) (lf 6789140484234552836104) (lf 1712328) (lf 1712328)) (lf 1121531563521933496) (lf 12214362166)))) (node (node (node (node (lf 1597575) (lf 1117009263874179139) (lf 1597575) (lf 1597575)) (node (lf 11879702701) (lf 136353804124246) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 8707691939896383438856) (lf 65426780905495) (lf 65426780905495)) (lf 8523800687)) (node (node (lf 112159649513604) (lf 245788) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416639157) (lf 1130500273023090702) (lf 12416639157) (lf 12416639157)) (node (lf 827459) (lf 8560226076996030562318) (lf 827459) (lf 827459)) (lf 3391803)) (node (node (lf 12416360585) (lf 1144031961552699422) (lf 12416360585) (lf 12416360585)) (node (lf 581699) (lf 1130533259983028262) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 8560226095687728234544) (lf 16040960235) (lf 16040960235)) (lf 3187075)) (node (node (lf 3154468875) (lf 100067638165556) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162629) (lf 16846028880) (lf 59928820162629) (lf 59928820162629)) (lf 2023543) (lf 918841537910636588))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (node (lf 93089501971846011145191444) (lf 1130494775062216712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1007711) (lf 6493920523659648335884) (lf 1007711) (lf 1007711)) (lf 3219847)) (node (node (lf 11678113930) (lf 13422362652) (lf 11678113930) (lf 11678113930)) (node (lf 1564861) (lf 747682760227078164) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 6789149506826970382372) (lf 1990851) (lf 1990851)) (lf 3244363)) (node (node (lf 1351843) (lf 819749696624312364) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 1044931880975925296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1135037413930598572) (lf 129756331606096) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 100066497314832)) (node (node (lf 90671650296583557193433100) (lf 12214452278) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117504253868195217548) (lf 1071984265065775208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905775308983) (lf 819750800632234030))) (node (node (node (lf 4764917767) (lf 1135001672419213328) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424645268) (lf 1130534357481406472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1663131) (lf 8560117989505461846028) (lf 1663131) (lf 1663131)) (lf 3408145)) (node (node (lf 10035389090457605734408) (lf 138546787385372) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4094074925) (lf 936833944711200790) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 8560181053094384680996) (lf 16443547813) (lf 16443547813)) (lf 3408215)) (node (node (lf 88859811120685952352403462) (lf 1135001672419639340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1130531062167699512) (lf 57729259987013) (lf 57729259987013)) (lf 16577896691) (lf 139646432993296)) (node (node (lf 8707709976289488486564) (lf 138551887888456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523155985) (lf 7674476113383164837896) (lf 44535523155985) (lf 44535523155985)) (lf 8121147449) (lf 107214463942708))) (node (node (node (lf 13490004101) (lf 1144014369366392848) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669463) (lf 936833944040112140) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 6494001589552452780046) (lf 1826911) (lf 1826911)) (lf 3522847)) (node (node (lf 954862087049461892) (lf 98962489376798) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228243487) (lf 1107975678689460260) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 8560118003799113007142) (lf 16577781959) (lf 16577781959)) (lf 3228009)) (node (node (lf 3825524745) (lf 9371864819434403758126) (lf 3825524745) (lf 3825524745)) (node (lf 114912455598217) (lf 1130537660042870852) (lf 114912455598217) (lf 114912455598217)) (lf 139104664576181) (lf 100066497314846)) (node (node (lf 131403519221931) (lf 14227767374) (lf 131403519221931) (lf 131403519221931)) (node (lf 16309199059) (lf 6494001586253917896712) (lf 16309199059) (lf 16309199059)) (lf 1040507) (lf 918844280247222307)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 16912449632) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 8560226073697495678984) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1148555360443678942)) (node (node (lf 112161729912964) (lf 94564442800156) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622839) (lf 1130511268139532302) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 7305649324896429572116) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 253979) (lf 139646433230878) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 1130537658029604902) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8707800052675719594040) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 11745452171) (lf 98962489589812) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1107999867945271376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826975260759) (lf 94568939520044))) (node (node (node (lf 13221601413) (lf 229392) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740197) (lf 1130504670667014152) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 7305649320498383061004) (lf 1810643) (lf 1810643)) (lf 3449251)) (node (node (lf 26939175854093) (lf 13690830876) (lf 26939175854093) (lf 26939175854093)) (node (lf 2056381) (lf 1130512368053829652) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 8707610890496253411364) (lf 7852597349) (lf 7852597349)) (lf 3457357)) (node (node (lf 1351717) (lf 918828887218683948) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1071953478740197424) (lf 1630279) (lf 1630279)) (node (lf 1135037413527748780) (lf 134156257230956) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 13086867472)) (node (node (lf 90673421238059478307602444) (lf 1135007169977778230) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 1130538761970434152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204310323383) (lf 107214061289518))) (node (node (node (lf 11208302727) (lf 95662746484752) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 698136016963354636) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 114358605185036) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 14161436819) (lf 17046683676) (lf 14161436819) (lf 14161436819)) (node (lf 8389107757) (lf 747687708499165220) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 127554355527716) (lf 7047274567) (lf 7047274567)) (lf 3391835)) (node (node (lf 819750800901554310) (lf 139649520484396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 1130538758749208632) (lf 57729259986953) (lf 57729259986953)) (lf 9224480056519836713138) (lf 95668450738204)) (node (node (lf 26941189316623) (lf 13690847308) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 6493893499862860808200) (lf 53331750395977) (lf 53331750395977)) (lf 8121032761) (lf 1116991671687995444))) (node (node (node (lf 11476770955) (lf 1117004865827602448) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 1130531059214909452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338079) (lf 8560036925811680657422) (lf 6510338079) (lf 6510338079)) (lf 3391789)) (node (node (lf 10256777044238822162438) (lf 112155421147166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564847) (lf 1130504672680280102) (lf 1564847) (lf 1564847)) (node (lf 7047258185) (lf 114360350015526) (lf 7047258185) (lf 7047258185)) (lf 3260781)) (node (node (lf 3288637449) (lf 116559910174766) (lf 3288637449) (lf 3288637449)) (node (lf 936859236700815496) (lf 13288824902) (lf 936859236700815496) (lf 936859236700815496)) (lf 136905641205973) (lf 1335326)) (node (node (lf 131404458762415) (lf 136347495694414) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (lf 2056427) (lf 13691543628))))) (node (node (node (node (node (lf 1138821) (lf 1335374) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651726) (lf 1144050653250650190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364932) (lf 8560081958509419560968) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104664527037)) (node (node (lf 42333143965709) (lf 786448) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653868811560468630) (lf 1130538755796418572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 7674674275065304383502) (lf 8523603999) (lf 8523603999)) (lf 3457327)) (node (node (lf 963870385950048390) (lf 639006) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564857) (lf 936839992360697894) (lf 1564857) (lf 1564857)) (node (lf 1117020816129425608) (lf 7674674293757002055728) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309935)) (node (node (lf 3825606665) (lf 1116988373153349678) (lf 3825606665) (lf 3825606665)) (node (lf 5302231115) (lf 1130533262130511942) (lf 5302231115) (lf 5302231115)) (lf 139104664330421) (lf 139646432993310))) (node (node (node (lf 1409359877) (lf 138551552344160) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 698134917183275016) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 6124958620587021942796) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8523849849)) (node (node (lf 43433863553039) (lf 95663954444316) (lf 43433863553039) (lf 43433863553039)) (node (lf 499755) (lf 1044920335231418382) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 90170020102166) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 10478164998020038606868) (lf 783720898397323308) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926090784102505085681668) (lf 882802294390292528) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139104127639725) (lf 114362363281476) (lf 139104127639725) (lf 139104127639725)) (lf 10938974224)) (node (node (lf 59926403964965) (lf 1135006070466150452) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 15973179502) (lf 130305886871749) (lf 130305886871749)) (lf 136905775538391) (lf 1116987276527599660))) (node (node (node (lf 1006706695) (lf 138546786844688) (lf 1006706695) (lf 1006706695)) (node (lf 101716973625493) (lf 936833943771676680) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 7674593209172499939340) (lf 1827019) (lf 1827019)) (lf 3227913)) (node (node (lf 26939175837705) (lf 116554675683356) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466539) (lf 1071941933398343700) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 7305739405685070168100) (lf 16443580645) (lf 16443580645)) (lf 3178833)) (node (node (lf 810742502000967812) (lf 9371864818334892130348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 891813891691561016) (lf 118210990497927) (lf 118210990497927)) (lf 140203773452463) (lf 1335312)) (node (node (lf 97318390243469) (lf 112163608428616) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197523471) (lf 1108016360619688046) (lf 61028197523471) (lf 61028197523471)) (lf 9150697582724241866934) (lf 13087653934))) (node (node (node (lf 11208417415) (lf 98961281417232) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855654) (lf 1130500272888872972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820701) (lf 6789077437138304417806) (lf 6241820701) (lf 6241820701)) (lf 3490077)) (node (node (lf 46732801122323) (lf 1144008871808172062) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685058221) (lf 891802896575283236) (lf 12685058221) (lf 12685058221)) (node (lf 16040927463) (lf 6789194543922755797030) (lf 16040927463) (lf 16040927463)) (lf 3473761)) (node (node (lf 3288653861) (lf 819750796135940142) (lf 3288653861) (lf 3288653861)) (node (lf 114912455614661) (lf 13154607172) (lf 114912455614661) (lf 114912455614661)) (lf 66528305913909) (lf 286748)) (node (node (lf 91276186993368266130636814) (lf 9298113888429124780108) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396644407632502259728) (lf 8781289765007005958152) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 136905708437736) (lf 100066497658934)))) (node (node (node (node (lf 1138823) (lf 139651063988302) (lf 1138823) (lf 1138823)) (node (lf 26941189365777) (lf 138552693194836) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002017000365523092) (lf 7674674271766769500168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139548160517701820)) (node (node (lf 112711552835723) (lf 112155286552604) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639543) (lf 747682759824424974) (lf 8120639543) (lf 8120639543)) (node (lf 843877) (lf 9002839848374808018958) (lf 843877) (lf 843877)) (lf 3424567)) (node (node (lf 1515671) (lf 14227767326) (lf 1515671) (lf 1515671)) (node (lf 1515697) (lf 1044926383417786406) (lf 1515697) (lf 1515697)) (node (lf 136355080077512) (lf 9002839867066505691184) (lf 136355080077512) (lf 136355080077512)) (lf 3252619)) (node (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 1107994370387132486) (lf 15772246155) (lf 15772246155)) (lf 9150688575524852891828) (lf 810742501865848876))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 1130484879457419272) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 8559928838321111941132) (lf 778333) (lf 778333)) (lf 211114689232992)) (node (node (lf 95667109314694) (lf 100062001020956) (lf 95667109314694) (lf 95667109314694)) (node (lf 1007679) (lf 1130534357884059662) (lf 1007679) (lf 1007679)) (node (lf 1990891) (lf 9076590800270807924758) (lf 1990891) (lf 1990891)) (lf 3260743)) (node (node (lf 10551960982613777399830) (lf 7527082324569524437036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 936845489918836784) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497500845) (lf 114362497499206) (lf 130307497500845) (lf 130307497500845)) (lf 95668450738192)) (node (node (lf 59926672416781) (lf 139650057355316) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 16509788278) (lf 130306960629957) (lf 130306960629957)) (lf 140204444672183) (lf 1144008874291871788))) (node (node (node (lf 1543626759) (lf 94563234840592) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 1130531058946473992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 96766418878476) (lf 2056403) (lf 2056403)) (lf 3211535)) (node (node (lf 10035244958226898321416) (lf 14362001436) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 2056363) (lf 792718756635082774) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 9076626836764408348708) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 12349300792) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139654017663150) (lf 138549404860432)) (node (node (lf 130304007577741) (lf 117661166649416) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 6124949611188743929864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8121147509) (lf 1135014320159031342))) (node (node (node (lf 4899086345) (lf 954863182198259728) (lf 4899086345) (lf 4899086345)) (node (lf 135802102669491) (lf 1130511268005314572) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353237) (lf 90169483231246) (lf 16980353237) (lf 16980353237)) (lf 3440927)) (node (node (lf 12147925139) (lf 95663954444318) (lf 12147925139) (lf 12147925139)) (node (lf 4228309039) (lf 1044925283906158628) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 9076590809066900946982) (lf 16577847527) (lf 16577847527)) (lf 3195235)) (node (node (lf 3825606695) (lf 109962840309806) (lf 3825606695) (lf 3825606695)) (node (lf 114912455614601) (lf 1130533261996294212) (lf 114912455614601) (lf 114912455614601)) (lf 136905641320661) (lf 107213926793246)) (node (node (lf 91277957943850287122137102) (lf 136353133035596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027423944) (lf 90169080578056) (lf 14027423944) (lf 14027423944)) (lf 136905708339384) (lf 1116992774085738550)))) (node (node (node (node (lf 1204363) (lf 1135023667417153620) (lf 1204363) (lf 1204363)) (node (lf 11879694508) (lf 138552827412566) (lf 11879694508) (lf 11879694508)) (node (lf 12618104422856248672326) (lf 107761266884616) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 115457101795695841518534718)) (node (node (lf 918828891447050372) (lf 138546786844700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614297269) (lf 828747553117241358) (lf 136901614297269) (lf 136901614297269)) (node (lf 843811) (lf 8707800029585975410702) (lf 843811) (lf 843811)) (lf 3440955)) (node (node (lf 1515657) (lf 786462) (lf 1515657) (lf 1515657)) (node (lf 614467) (lf 1071947981182058534) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 8781695110963702595632) (lf 15906726059) (lf 15906726059)) (lf 3219847)) (node (node (lf 11745468587) (lf 7527172400960118521908) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1044949473161969744) (lf 44535388872717) (lf 44535388872717)) (lf 69827109511255) (lf 94568939372588))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337380) (lf 792718755695558664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 680011) (lf 6125057699778824273932) (lf 680011) (lf 680011)) (lf 3227907)) (node (node (lf 11678113926) (lf 1144024264971190300) (lf 11678113926) (lf 11678113926)) (node (lf 1548467) (lf 1130494775867523092) (lf 1548467) (lf 1548467)) (node (lf 1990819) (lf 7305658340891777351716) (lf 1990819) (lf 1990819)) (lf 3375437)) (node (node (lf 1368227) (lf 100067101294636) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1130531061630828592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1067481769849749676) (lf 130855843250256) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 100060054863888)) (node (node (lf 90673421238059478307651620) (lf 116560447045686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 1130534363923857512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140204310421719) (lf 918829992434565166))) (node (node (node (lf 4765048839) (lf 819750793317302288) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 1098963530357309448) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 8707691942095406694412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457297)) (node (node (lf 1543675923) (lf 139646433230876) (lf 1543675923) (lf 1543675923)) (node (lf 4094074909) (lf 10403102742) (lf 4094074909) (lf 4094074909)) (node (lf 15369543845) (lf 8781541981979301953572) (lf 15369543845) (lf 15369543845)) (lf 3424599)) (node (node (lf 100617059360903) (lf 1144008871808598060) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1130533261190987832) (lf 40136939708425) (lf 40136939708425)) (lf 16443662515) (lf 10938990620)) (node (node (lf 8707709976289488486540) (lf 139651399532616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 76974940848136) (lf 53331750412361) (lf 53331750412361)) (lf 66528440295481) (lf 107214464090164))) (node (node (node (lf 109960357789828) (lf 109956397858832) (lf 109960357789828) (lf 109960357789828)) (node (lf 135801968418983) (lf 10403020812) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338135) (lf 6789149494732342476814) (lf 6510338135) (lf 6510338135)) (lf 3162407)) (node (node (lf 1237015) (lf 12080021534) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 792724804284579878) (lf 8523341871) (lf 8523341871)) (node (lf 16577781927) (lf 8707691956389057855526) (lf 16577781927) (lf 16577781927)) (lf 3309929)) (node (node (lf 7046897703) (lf 963865983540903982) (lf 7046897703) (lf 7046897703)) (node (lf 128106595131529) (lf 1130538759554515012) (lf 128106595131529) (lf 128106595131529)) (lf 139104933028069) (lf 117660831105054)) (node (node (lf 105015240155303) (lf 117654187327566) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 6789149491433807593480) (lf 14295916691) (lf 14295916691)) (lf 2072827) (lf 918844288233209928)))) (node (node (node (node (lf 1597587) (lf 786467) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 17046683744) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 8707800026287440527368) (lf 135804116164807) (lf 135804116164807)) (lf 1148555360443678910)) (node (node (lf 1171471) (lf 11543085084) (lf 1171471) (lf 1171471)) (node (lf 1515701) (lf 1130512367651176462) (lf 1515701) (lf 1515701)) (node (lf 1925349) (lf 90169885884436) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 1269907) (lf 16643981342) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 1130538757541249062) (lf 1663171) (lf 1663171)) (node (lf 68726792233005) (lf 9076734934150581715000) (lf 68726792233005) (lf 68726792233005)) (lf 3359103)) (node (node (lf 15772016811) (lf 12080234548) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 15570526312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826975031351) (lf 107213927219244))) (node (node (node (lf 11074183301) (lf 136347495137296) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 882790748243132424) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 90169349013516) (lf 1810635) (lf 1810635)) (lf 3482023)) (node (node (lf 44531361898509) (lf 1117004865827602460) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564851) (lf 936833944576983060) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 6789194542823244169252) (lf 7047258181) (lf 7047258181)) (lf 3539277)) (node (node (lf 3557138469) (lf 7822338316140471222316) (lf 3557138469) (lf 3557138469)) (node (lf 47834058006599) (lf 1130534360165761072) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 116559171977232)) (node (node (lf 97318390292645) (lf 136351656640566) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523139655) (lf 1071986464089030764) (lf 44535523139655) (lf 44535523139655)) (lf 140204310192311) (lf 954858789453594670))) (node (node (node (lf 13355786375) (lf 954858784151683088) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508503) (lf 738675560435449868) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389402717) (lf 8560226075896518934540) (lf 8389402717) (lf 8389402717)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 918828887084204062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107741) (lf 792723704772952100) (lf 8389107741) (lf 8389107741)) (node (lf 7047274535) (lf 129753378816036) (lf 7047274535) (lf 7047274535)) (lf 3539291)) (node (node (lf 1035927981531652258) (lf 810743596881182766) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 891820488761327684) (lf 57729796874309) (lf 57729796874309)) (lf 2007157) (lf 98966985670684)) (node (node (lf 61026184060967) (lf 1117004865827618892) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388905489) (lf 6789041405042750504968) (lf 44535388905489) (lf 44535388905489)) (lf 136905775554793) (lf 1135006073083625524))) (node (node (node (lf 7453250302387237781643) (lf 1135019264605519888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925158) (lf 1062934733606715404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054863) (lf 6789194530728616263694) (lf 6376054863) (lf 6376054863)) (lf 3440941)) (node (node (lf 14429642899) (lf 13690830878) (lf 14429642899) (lf 14429642899)) (node (lf 2089151) (lf 882796796832153638) (lf 2089151) (lf 2089151)) (node (lf 8121032777) (lf 8560226090190170095654) (lf 8121032777) (lf 8121032777)) (lf 3309933)) (node (node (lf 7046832165) (lf 963865984212058158) (lf 7046832165) (lf 7046832165)) (node (lf 8560226109437932765320) (lf 16845946950) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905641205941) (lf 548894)) (node (node (lf 131403519221903) (lf 16643981390) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 8707610875103090622472) (lf 64327135043605) (lf 64327135043605)) (lf 2072701) (lf 13690830915))))))
set_option maxRecDepth 524288 in
private def p22746 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaca31bc6950565000e31b80028c7718ec0014e2789ca015c1e183409bfb014c6fe4dc98bf637226e0c0571b81183e2fb860e9b3f12146cf43af86360eba6c7c0671b1d36462768d9081bf047c06f455d8bf6157230ec5f90c3918862fc862082c304dc0b0415f826e057a0a6c1350299052609a8148829704d40a5415d826e057219dc31b0675146e2fe851a8c1b17dc306460b8bee182a304c5f70c110d3618e834c844b04ec11246118bee184219bc31b066d0cd618d83349adf019c6b74db380ce36ca6f9c0631be536861818da082cb01a40b24d7f863635fa6a4c4711a913896029805718d1388e16382c104fd388601084ab02c1387e24885429c3b017409b81f902c1386e12b8df89c330dac1a54e17815203ea24ac4cf0929199e33382b30dd61a6a70ac05d02c519e634e86789c2713bc28a84b89adf04dc13d8d6e9c230e141a54e0f826e09cc27b815e82c704dc0b146cd8dca1c6c366432b86260caa36bc2e905a509c609b82710dad058e27b816288431804510441f8842107a706c46d0815382e273850a9c13144c2a146f98e2e1be2703c4c307fe15aa702c03700ed1c0e38787029c0706bc260839b0a451a4e3908693056538060fa82d29bff15542e04de7898a379a6fec4e1078e0d026fdc4af0a9937e609b86d6882316d4141440d881a10f4208433986360ce26fbc3411bdf02b432886ac8e2b127c2a64711889a111c211465b806201da283c3770a0d168638a865a892b0c6c01e8dee89271254249848f082a0a1412f86b10e2216826fac3c70a85148e28985229be707e46c44df1895612b40104def87620cda20fc41f08ad37b627685089b4f15242d2c5a509711bbe2ab82d284f309dc13c82d289371c5c377849a8c0f14cc29b86071b4d168e2718315050a105435885a30e231b843884deb898a1422353c4e90a1118e631c86a683831914038407d8d4601c201cc03900fa07040494de98d621b8438385429bcf145429b4de583be150a0b1c27302c5378e28a854c9bc3139c2a64ddf8cc219b26dbc19f05a51a8e6db86a29b6713b46c74d718dca12320e5c1cb03820b4a382c5c30a8a12e2215c31d06d636ca214c429088a10aa32ec0691ae10d0e2aa84d309710a16271841506850a0e14182bf05091946387865084ab1c1432e425384aa0adc12946d780d21b5a6eec3730a0f13242834593888210ec18186208b1b16bc6c54147826a00ec0a3453d8b2612842c645398a7a127c29c46818e121a026edc07b012537662aa84d30b15375e180827c9bab12dc0104c999baa34ca35fc5dd1931196632c83a10d3e1afa45dc0891175375669c85db1a31374e03d80ae9ba301ec04b45c98aaa163a2e2c5c5095217221d2c2fd074902ce059819900f60762347c7130d1d373e2e185c104f6109213ac2750849373603d80949b97048404a4dc987ea15726e3c07b0161371609c81990041370e00984b89b8313941a0c315068136fe18a805706851c2e382870a9b7b08741694dbb826e13cc25c4db983ba21726dbc7170c891aa635487150c85361e0088d869b6b065c10146cf8e261b3a6d9c0370671156625c85fb0ab2115a6d8c4e70a1136be44283db13f10ca618983289b5b1c543544dab888611541da4da9862612fc1af83289b4f070c169409d8b0e183204cc099000e02726d2c3e101a1368e236832d076936862fc84890b7e18826cfc11d05ea02ac0984d9d8b0615cc25c43a5832e085410343a1874210c41d246238bf20bfc3114d9b8836366631e866e8c4f286c3138a1e8c1f11c43074d978bee18343078555099a12e231ac135006a1354124814c8c67000c31a86329b2b17e42d28621088a15726c9c3050c493646265850a9b1f04dc13881629b1b0a742f74d8b8606187a6c4c13709da05826c3c0170161361623683b89b0716042f64d81843a09fa45fc13702c5228642988bf01122282312c5f90c491c3618d8135008600821b4c36903ed0ebe26783af06751c0638a87008c7318e43864aad955e2ab422b4d7f89ae010c19b4d7d8dc21a9a0fbc4eb069501fe090807e83e307dc0f882d29af7021c044889e86930c741a4434b863a0d2a6b8c31d1ae135e6314895a9aef090426a85570b2135b617e83108cd735b43354d758c7e19c26b9c5f90c4535c627c834a9adf13dc0b146c18d8235b639086e29ad711b4204434f863a0d3a6b4c31d09f20d3a0b2c13709f205926b3c2e306211936352870f0c99359639086c08df71c3c37d4d63943a14c44a84d618bee183a6afc7170d451b5e27c81628da71b8c39086d28d8b1984372463f8c7e1b1233ec71b0cf918f631e86d69abb0b8c6a54d5b8d1a1c4c331461f8bf2187a6acc6a30e2e1bca6abc1210161355628a85348a1f065c102450d8a1a12742874d53895212bc2a44d51893a127c2a44d4f89de170a6a6c13902760b4a6a5c19703ad35262fb82eb0a621842376c63f0cae0342330c71b0cc11a2e38d868a8cef0c7c19084568aa3046c23581268a9f1c5433b40b78a9e129c2a840b5816a003c05b46318c621bb424d46878e121a1a342c7210d09351e1f9840a8e331c6c38c4d458e4219aa339c6eb0ce51c7e390871e9a870adc13f46418c82199a6a0c11b010a04a44a2c0d110fb198438d865490a721f44a2808710a521f6042808b10f934fe4f783d313fd) (ReplayFast.packedGroup 6 0x34c20dec44d088e109a0dcc1bd054e06e2698c2db010a04a2694c3ed04a910de6948c1d06ae34c21c9c43707261002732c5ad1cc712243104e578b7e395a730c3051ae5397e27b815e9cbb0fec06f4e5b85ca358272cc06302b9395e08282809cab1a3411b4e538912188a728c4d102951a2634481ec9c9f13440a44e4d8b5e1882344c6730d11392e0a881e69c930ac411b4e478d1a19fa1d1c3870745375e2bd860c82af055c6eb4e45888e0ee2721c0f308153906347866e9c7f13cc0af4e3d80c6081a71dc16b19d51b4633486d09c73074c268814c9c6f0fcc212426782a2099a71ac387079538ce6ba83ca9c63086c0a886950d0e07a2717c2c103a938b635e86648e4313540a4404180821c82715c4cb0291369604480a3041e04c46d28e178cae19c26ffc4cb006a052a36bc58f0b12087436b4dfb81b208926fac6870d290cae1ff832a81f7018c07d4def8d2619ec0dd44a9895237ea6b4c03b02950ce626b833899a700fc6694d598aae0892125c03f09aa092c0a64d478daa105a6a0c4d700860cea66cc2250942053266bc4af093e163a66ac24902990ce6021833881fb03f4209834e99a7132c668c247029932de1b9850a995303cc128438b8716146a653c21d0501327e275850a993b0db42854c6f89f20582433c0250176219a576c4e1009a00941e080c910db1aa41a04867808e37f4354c6a900e11c6e01a86eb89aa0532365c21d06020a02357c43b084d19e60798d468a87132c0a5449989ae053224ac4d702950ef60e3814a876f017c0fb4343806e0ddc03b4255876e10fc1de40fb84021baa028c05118dd02a62b684b880a301441a1805d09da22fc12b816103b602a41bb8cdb022604342a180c5092a03ec29f886681f70d440298cd1062a338464f8ca71bfa00bc06b86ab0d5a1abc38182550d9603ec24c86788a87336c57680a9092a0d0e08b83428a230e44299449380a637f40f08dee868733741a1871b1991124610e824c8687014402e886d067a082c66d83c3026e02a41a8837b021a33746648867194e13746fe86ad1b5a1c0c37884910bae176c6728ce309ee05841a181db0a22150a248c4dd0a021244249854319ca076c61ec4f702c12bb61e1888092c7067c25c486d80a201746b48cd290d31bcc280486799821c14670473b9ab2140238bc4ef0e2d1c3e65b83a88c9b130403c802d035e023432683288dd3139c6f54679814218ca31dc3951b5101466378cb9015230f41a88cdb0dd21c3c71386b30cf21abc12a84e5062a01440998117021a044c6648ca7193e096c01780d702aa385c31d470f81520ddc66846e9815230f424ac37119a5101625d8500875300b46a0432b89860caa1a6c03709920cda1a4c21d049d02a663783a906921014089834d022e00c47148cd300a60c5466d8495193e332465c80d70266096c71384e50d5e1acc12a867901f605540f280a919c218ec705802f0992334224ac10d194d101661e805d0cb60d321d4ccdb0dd231bc66d8349069a00c438784c9066e0ce423683a9021a1254714840507b20f8c4fd448b92ee03e44b1440599b6045c6648113080a094c24583d7078621a464e823119b1122e4338c9f0462338a202c40509162bb230dc4e90bbe37fa245c73b0e1e13242458e0b0e1e21b427483430bbe155430d851b0b8e0b1c13e4c3f90e203e444247098e12332c65a8173197d141e2478328869b31bc66d85070dd20d346548c3e869b336c28386e9069a30fe61f8cd2998f01743824cb78d6a1a921a6c05f069a30f608b8df48dd31ba402f86e119a20d7c66e45078a0e31ba43bc6750871141e2838cdb187e32dc2648ca90a0e336c61e80bf10ee382c66b4c3f878630fa65bc1170692141c01b8cdb187e0f0c66a8cc702ee32dc714c05d00ed30fe61f80bf10ed381637885009beb332466e81771971335e1e283c319ad0d2602f83488a0f141c6374ca980be1b82283ce0500ba017c6fa84c9021a382c66d8c3f017e044c08b8e2910da13a42ef850690db33241418cd3078632e4654886c8e771cec1eb87409c5333241298e2b078630fc64f8ce3017e38a2715cc3d193a335c66c80bf078a38a6118886695db2bac57684569beb336c6fa805f0e1d0e361c6807e95d32b9c57484569beb336c1a4870e9953096c12e8ca89b9f13142854d5389ba0d026a1cd43062135061cb8da898e717c42aa85ee8e43133c19b471b8312330238bcd530b811c4e1e183c118e51c3e669835919b91c263848cc302de32ea384c177031232ca382c1fb0dd713cc0b046e999a60d4c668434d89f20d32370c4eb0699181e26686068dbf13bc38246dd89ee373a36dc2db1a811b2e2708df48b4701542d1449380aa124a34fc06300ed0d0e18d8342850b0c54142409d8bee0272093c11b024d04ae08e812a8263047409846038be6180a094c11b0251048e08d8122824b046c092432586260c92193c313064d04be08e812e825b047409641558266055230bc5f50c2d19d634f86748cd31a7c334469d8dd61ba231dc69d0c75192634e86488d631b8435846bd8e121af232bc7090cad1a36389868c8d331c6c34c46378e3618da35cc71b0d711a6e390869a87131c3c1c446b58e1e1b2a325c7170c9510e636f84388d371b6c21c46998dba10e21c4c6b507110ace34d82b28d2f1a5c15946958d32)) (q (ReplayFast.packedGroup 6 0x39ee15d82c909da1424715875b117e15ec01f829704a12c4e26282bb088628c473d817b162539ee2768e7e962728ec28485e50c1924960198515124a131473d8b12805300a40128a5e9cf7139c22582c30a1222fc73cce4d0a9124960198e7916722cc4526851502e205f40c38b0f15de2d4c09b84f309a21d6c492800d097139e659c8b9f1cf239ec0194e838c423a0627385489cf7112c273851505862ad273cc4e700660aec16681d309a239e42844b1389ce2c4a73cc2bb0586178c1884df18b5e041a6eac16f14752efe5b3835716f92e4e1b18b6696732cc40c58a48965f355c5464b278786355c54d4b1b819a031c53a4af18182031c52e449380f202f41e38492956b18842a44aab884e0d3a544c18515bd29fe28a8d72925f1aa4142489b809a012c0248b2b15ee09c45674797823e048425a8dd4866f0eac19b476f8af218323b1c11f024237c2396c579081500ce5988033174505260658397109900ce39682bb059a075c22a844308a2052453b81af0ede00dc01a803307761024497889b0f2e1d8c1bc817f16d5226e0d7839b127e213444d80bd1aae2a22497c451088600dc019840908aa0eec01a8a77035e29fc1cd893f1582226e44d82bb059203ac4978117049929fe01b81af07d21d8a3c6c079017a02323b7c14914911d8e3cc8b63019621320a4c7630ede062c53d84e714f60aec16681d702e205f40c38a6114be29ac45f84cb02920a5c28447638ede1cb415d82cd03ae29fc55587630f1a062c6ab8aa68f1b062c3c68b6b00862ab60be8aee8f1b031c1ab864c8ec71d8c0c58b808ec7031c22a844309e20d2c1a8836707761d8c6ab81af0f1a2a6a3b1c0c70c9a1d8a555ca7f15560e640c58b9694ff05f453f4aab818e06bc15d82cd03ae115422183b910992a0e5be835b172529fe53f806d1cfe06bc39682bb059a075c22a811f08861144090870d007e132c1dd8187150639d4207817115fe2ad458d839b07fe24fa541c17115f529fe0c3876f09ce031c15d82cd03ae047c09080fb117e2bac38684cb1c5614246c8829706a22a5c5a1864d87361932492c2c908a2058c4924a378dfe35f419449259cea15723e7c0b1040d1e5e3cb8043006e28c23cbca3f006a2b923c6c39b10991dbe16682c30ede355c103476f8ede1e343cb8a311cfe062c0b084ed15dd1e5e3c6876f1cfe05f40bf816109da29323c6c76f0f1a297c0bf816714f63624530478d88861154396803707760aec16681d70ede1e5c3e78037146e2b941cd892503be1e3456e4a37806e05fc0b38a3707362dac6c48afe946f2494108884c8f2f2bcc0bf81670f2d24f605c8aac8edf1cb415d82cd03ae115408f844302421c3401a83bb0ede2dc45418a53073606bc063884c8f2f2c5c6c48bb48edf110c22a8121023e1c341dd872d006a0aec16681d70ede289c0b88a6102c213b40c58a7a8edf04840d7876f073624943c680b90f291e36492844b0586058427b8625128e150449e476f947e05c457f816109da1d8e0c58b6a8e5b0aec16681d70eb61cb415d82cd03ae047c16181210ec61e5c3e7876f040a04dc3d280208edf1f3c090878d0ede2efc0f080af15551dbe3c681210172047c0908795026e008418d876e8f9f1f3c73c8a7e8f2f1d8c39682bb059a075c22a811f0586110c09083bb0636008409b82050f261e543c687cf0f2e29fa3e7c1ab035e2bc23cac79503c2077458b479588aa112c2218451151e077c5564793824202e23b1c72d05760b340eb8455023e0b0c22181211672299459e8adf0f2606cc1dd831b004204dc1028af70f1a079405c8a928e5b0aec16681d708aa047c22181210e5a2ce4532876315be1e4c1dc83bb0636008409b8af7095a12940b68cb716691e4e56f81b3023e04843c9839907362cbc593831b004204dc2528af7066e0dd40b58a368ec7299459c82bb059a075c22a811f0886048409a870d00420eec593839b0f2a1d8c04287388f2f298452e8a5f03ba06b43c6475b823e048473d472d8eb60aec16681d70e5a047c0908797035a06bc52f81350f9e008273bc3c31ced1f3e0d78121023e06b452f870d088611541dd8a61059a0b0c6ab820314ba1f3c0ee851f0f711f3e53082cd05760b0c221820314ba07746b087ce9cf7052c09a84a300411e5e15d82cd03ae1cb43ad8e7b088611541dd8d570f2d1e4e08f81210f261e5401047998f320e641ca8a6c8f3329d41cd8b628f2f0b3408f82c30242080c3c6876f00421e5c3b68e810f251dbe3cc87950ede3a060558a9b0736297273fce7f02ce05f45194e7f95ba05c45184e7d9cfa05fc0b98adc9cfb2bbc0b38b0e9cf7048408f831b004212cc25682c31aae39c42a64b13859a0b0c2a68d5704051d6e15d82cd03ae1cb408f812116261d6c01081351cf51d6e15d82cd03ae1cb4589875b1cf7059c578475b8946052a396c455023e110c090813700420c6c25183bb0eb629fc396814b15e11cb60d5872c8eb7110c22a831b07761d6c0d687a48eb7128c73d81af0e5b1e543ad80870e5939ee0a58a5e8f1b047c090878d0f16008273cc1ad14bd39de6ab8a5c813b11bc174809c9ceb09240a44e73811604a2716c3d308ba022c0948e2d1cd939c609c8137040539be23d85f50236118434c4e6d88ba0e8a735c5750b0a12e2734c38506fa13ac1a74e6788c2) (q (ReplayFast.packedGroup 6 0xd7c57741f788aa112c221845103ee123a2f2c11f02420c6c01b80208a0f2cc407e82cd00960aec02481d300521154225844308a20ed473e850706e2123e2478b028a0f39f422a844b088611440fb8a57091f059c57440fd80922cc4530816714bd012e0158b31059a0b0c6ab82030096298452e80c5078636e2025c2c3059a355c101845500960aec02481d3005600a45988443091e141c1da80fd0bca06ac0a445e581962b747128a8d09ca0f0c03c81dd1bed141e16182cd0406032c08f8121006e1d8c01084b30e5e15343ca448f823e04841a980fd006e1d8c01084b30a9a1e543c587bb03561c4a07ecae515362bfc0d583c303ba249a041c1ab15c9012e25882bb059a01240e9803309461154221831b162d01260158029166200cc22a82cd023e0b0c2218121026a1c3401a83b50ec600840248d570406012c0418de30f29020e3dc87bd072e0f0c54d404b94c229741e181dd0f79012618e8b3114e22d7c0658041872e1ce2015ca75166200ac05e8d57154100ae6ab8b0714ea00a459882cd023e0aec161812104062a840ee87310e5e008401a81d319b606ac425402996620b341618121008203f40158a4716f22c6c4928b990052081458380b903be2a841e3885c805301040158a4701fa2de40148b3116362ce4041804d023e04840be818719b62d2c3868db302c62d8c56a8b9d06ae24ba015c04901fa123c015804b072e39dc538404b964e2d7a015c0490096123c598804107222ce407e808300661154166811f0576112c221845102421c340e98de7005605f4574402b878205f45794029823e0484014870d0055123e598804100962c6c440404b80920e445988b39008203f40418033059a047c15d8121144e290c0658397147e1c340e98a311bce06ac247404980662cc459c804101fa020c22a811f088604840248a27009628c438683b5147e141c2738515026a290c2a689dd078628ac1008a33100217946ea450794860d4c01680cb0242294c1e084e109260da451586c90d8e02e46af870103b6387c194404b80920aec166813d03a6289c59881ab019603f4521804b091f294c1e0884e80970aec166813d03a6289c59881ab00662ce402080fd0106131408f812109ce379c6d5831b0a160cc40254049808203f45418b3100822ce407e8083023e0484024817102fa29843518a5e80932cc40be804880971e840104049804a2cc40208b1b167203f404184550896110c228804915d201340c386a9009501265988041167203f404180490242047c3868171091e2c0a024c041004a2cc458d804d0d520122072cb710a0e2a6a024c04100922cc458d8b3901fa020c019818701c9141e07d8afe81cb0134090811f0e1a009407286430fea1fdc6e083410a0e2bfa3fbc44b05860f041e187f70a2a139c37485e315691fde22a82cd08960b0c22184510242081449e47f58242047c351c70d091d190e026807c891f0df46c840e5809a048408f870d004a2d0c0b88afb01ca07021b4c3c107c903966af864b06521e342478a97068203ec1e08b58809300945988041163600cc59c80fd0106131422a811f088604840d081ab0092191432186471abe36b435a836900961c341da8de70242047c386875b007e03941f283c1168e2d7c55d8e7506562e2a072cb7101ca2d641958e751789012e22a844b088611445748ae3009a012c6d9816315920a1457a4369830e2cc2025cadd1c4e2cba024cb3100822ce407e808306d20134025804916062b4c6d985a1830e2d1a1b4cb31004a010458d807081cb2bcc5ac8cd3158d020e22a811f0886048453d8a4d172e2e040128b1b06b60c5402683690b4206ac57781350e1a0ed41bf8b6b11661fd43fb8083004200fc56281c11abe18cc07283268b4329ec5268b9717022c6c1b4804d06b6009422a811f088604840be8aef026a1c341da837f16d622cc49c87f7004200fc0a08ac5132e03ac03886a3064d0da608f8121072e16845b540fd96722cc41b48a4d01fa048408f85a18e1a2ab207ecb31167201041b48b97149a2c6c090811f063a2c4c09b8021004613e45b5836102fa2bbc01f8ac5193e2b6c70d804901ae01c432185a101f9327e1388a2c993b15b42ae46e1826e17921b4cb130082112c22883691d0a09c40b184271cd21b8258bc3b50a6d2c4e5898a488bcb131416484510a2a1ba425c85e50bc61572589cb3102e22c2a578c56d0c19295e5838aff15ba0e5c0d58938945b061c5a9404196722e7c52480411662355c4928a5709da13ac5164a5780822cc46ab82cd124a0b0c1038033098a32740b08a2d82e2298458b8b0309262a3a020c121023e0aec166804103a61c3401984c506a2327c5df402b804a00ac5364041924a00cc0208a2d1aae2cc457882cd0586081c4308d890f291cb61958ac0866b17942844041898a110c22883ab06e6010419a85370a72129c3968ddc945b24945138033098a2cc408f8121162614d425884b3094e00845168a57146605bc73f8e751475295e5988925006613145898535094e0b341618a56945b0b341618a2d14af355c1038160945b294c16682c3146608140ef8793145602f473f8a57147e110c228803f145a103c1ff885e962728fc52984c5059a0b0c2218451162639ec519820503be3a1473a8cd314ae28b420783ff12f93a1615d82c30621) (ReplayFast.packedGroup 6 0x2e442984c504ae37e445f815f000a07ec39e870b0e5a22cc5598b8f10ce048454248b3898a214c276825702be07ec45f80050e7a1c2c396844b08a237e403384250a1217941a880b908aa0aec161844301fa177c3068d730b9612bc29a81cf109720fc0c08a8d15d2219c52f483f952e2d1c4338a6a8e5b2bcc5e3818101fa2d62385c44b04ae13b40af81fb058616543128ba709da095c45f80671bf218542258451084a2b5c5be8415143115ae021873c808f00cc15d82c903a209440e48e2a80472e8c019802314922e7c0bc8b0a80472e8c42584d1039220fc73a873d008600fc011803b006602e45248047154501f6385856a808f011c5cf8b6714ee2eac5c980bb00fa1cb2425c84b10a700cc524484b90962e7a427c1cf075a0262425c18515d520fe0198a49173e06345a747bd8f7a2934519817714751fde553818d152d1f560e484d11cf614e20e8c7d5146228cc0b48a3a824304840e847f5940618ac4ff46398c72381a3e7c4f303f6378a3dec7bd0f9d1f563ea818102ea2b723eacafb02d62b8a3e7cb5302f22bea3dec18d02ea2c3a2f2c4ed1b9d07460e78092810713440e8814a8067043408980330bca045c2258451169e1ef41bc8371084a1f3c5be8121023e017409b8021022e1f54598802902f6020c57547d595820aec1648795198e37cc3fa824d174e2a8c11683c70fa91fd63ca8df300a11f3e585816f02d22cc43ca8aea8f7b045c2f28b4f1c5201dc02c805f16161f3c2258451084a045c16482c304fa05a43de84c5059a0b0c3ca8e0b15ce2a34104848b15e51f3e565816f02d22b3c3ca8ac88f7b2cc40b78b0a8bcb045c3de85e5169d1ef626284ed00ea142a2f2c03515d605a45854033822e179401947bb96a62bbc0b48b0e8f6f1edc0c1817715b91ede571816d15f517965cf8b4f006a060c5754033973e045c01985e50f6e2bdc0bb8b228f6f06240b98afa8bcb047c090813700ba17940108029063a1edc3dcc37b00ed00ce3ca8aeb030600ca3dbc3ad1b95122e0f283c7091623aa041c1d101051e5601a873c8f27131429b4041823e04840204763882a25da3adc4ef0a991cf60e48e508e63135466a4713859a0aec0908095013200ec0ea470f86ae0d02386c209042d1c0601880948dc307fc05a41f988aa110c0908099012600f41d940b983f202e2364ccd5029a1b1e123840a8d53121c09840b98242018c05c46a3840a02d2321c44b058635ca2d6cb3506ba2caa283c06918dd124e03484f90c85123e0b1842686d3214c41f435f86be0da405d80bf148d0da651380c314e90d7e5158a5d01922a821acc35915ee062c587435982e205e459a434b853e0c4219bc18715f507de1e1885c8357145427982c30592131437086e91b7616a414041498b5a108a072cb3101ca052405e80c1144d05260728b31005205245138a5d00c605c4530414981ca2cc40638a4881fb178c35340e5966200a402e8059022e039405e8a9702de2a3a072ca6b02de2982024c8ed014e240a020c4a3094a0082015c4cf006e0dd419b4029805600a459881890067045c5a7402b973e00ac0148b3100660b3415d82c3098a0de428584e709da1d8c10280350f26074c3ca82cd05860814495821310c100ae019802b009213cc02080e5172e07dc45f40e5805200ac09b85e500822d8c02484f3166200cc08f844b0886114409088bf01ca134401a814d00420c745bc81891696058c6c78635048e0a5c5ce8ad5085a2e6c55f840f082a17441ff8a0881cb01040d58b30808300a401581370bca0da41a5804106b20d7c5af404186960da4015804909e605840ed8b310292032c29f8029026e17940a7804116be039426e805300f20f0c6fb40418242047c015813701fa008459881490196115422180290bca0ed402040fd86962cc41b48033005600a409b85e5009213cc45f81f701f60524065803501fa0e5c1d486a50d6a0f940bf8a8d07862b9a1a5c02b005204dc02484f3023e048418e802100ea0d2a07ec03501f90da6019802b009213cc45f8b9f03ef13cc28a844b058607da0a4c02b009213cc019851508960b0c45f814914f607de73c86e882932cc4015804901f629740628029026e047c0908149006a008418e8a7107861cf20a4c17f14bd01262478029005604dc598811f024201245cb8149063a008401a81ab82fe336a0a4c48f00922e5c5cc8029005604dc2f28b6314ea2cc40908b7906aa124c0588aa0809300a401582cd0586048402480350ec607da024cb31005200ac247804908aa110c09b85e5076a0b3415d81d30a0e052407ecb6b02fe2b92024c1a10106012407e4083806a1d6a024c1370bca020c024835f14f606ac5774049826e112c2288369009213e428381ab15de0624571864384e2058c55543698bca020c1b4850794be05fc53d4369819606ac1cb8aef15e61c3c1b4448f80560b34161812109da07de3e7816081fb29d40d58cda8107020c536402b9aae00aa024c4550896110c2288a7103562ba2015c2cd00922cc401982c3040600ac3ca804b01fa05fc55381dd161d03f656e81dd1519012e28a8de080572cc407e82c3059a080c02582bb0092074c014802b095a1e2c3ae81ab01162b9c3db8e191b5500ae0158b3101fa032c16182cd0406012c15d804903a600a42f2850706a207dc42581ab15ca)))) (q (q (ReplayFast.packedGroup 6 0x2a5e30f84890b8d2a4e24289fa951b0f544fd4a8b849a0b4c09e818f03692a2615381e68c4b16543124979890a25e2542c9851426245c4f5872d1507377c09046778cee365a53dc95106fa282a226c43d089a0eea53ac43b1c8929c62fe819b05a5255e17381430afe093a130c11d1a8a1a1413086929233121c48c48d792ae194446b4a6d80b201da530c9510ca22342529ca53114d297e1738a5f14c22822532c11304a52986110857104a1297e0a1857f04a51bb6376867094bb1cb46cf89f694af24a432888a69487290c49a4a5391261cb44664a4d85ea04c2135c1e7056209aa524cc7f1cb2339a396c0a305ea1cb2523c6810cc9290e32888ae8c73154c2e88638947f342c3008d0e9477019c0b0483f88da20fa519c985122e26ec50980a312091c5624e87148fab0e043ea838285730b1c15c824e833b129425182c705720674128824f007e03bc0104a318442157231cc639050928b61278251007e052a3cfc79d0f3e12e2504c825104212e24fec2210ae23652386c9fb0e1a245a4f6c25d1279278e6cf82f50d1109860f3826102551d8e2de8762924f081449382069367067410441f9888611540fc83b8932f0c142fc85bd0b72258e6a6896305a524f64d980a511f1150e01d8542927302d443680ac925f018c0b1492780c622fa492c22105a524660518130920b03e409548c7918e04844f148ed930e028c48c48eb894212742e348b385a635340cd84b8913727f41ea89ec90db219c4bc80a511dd219e05180a71209214e3788dad1bf9212e02e815c907f0cb41d947d5865e0faa242c0a5090a04c211ec23d05a51e362a384b88ec716e425c43a387aa0e8a39ec19b07151cb624181308e1f15141c5470d814a04c2385c19b0a350b3633a82cc877b00ec1de46b381f2120c09746a381e61032328c46b1a61193e25c864d02b209fa2b1c563093519362d485b30971192e17a8da488630de4714439388620e4a324c2db1c59191e26d84048c8b0c0c72b45ad87a639b22d2c0bd0c99168e1ad8aec878f132465b4389862e0e22195c2db0a21076e17481da83830b7c0e04285805e0caa02ac0550509090e1e384e103c2382205cc243017112560218494869b0ddc1a645a185fe188c70986208a6339240da451188d239ca24bc2e901e6161c128437d88ce34c2090c46902410d9e2c0840a86b329e453b8456866f366c09743358262385c06942cd870e118c21c42c9887611140fbc5811c85076e2bd860a838311ac09441ab8a62183a090c087025103f62d585a481af09640f340b981b23562056c0ad0172062c0bc8c74817332140b88c7c815b2f6c5ee817317c902366358c7502d62f7203cc51500e313c42a4404d818a07da023c0631b8d00f600a8dc2804f10942e3402586ce0eac6bf40239746008c023885306b20134041802900d2011c429804d09a2020c01480050296068405c814d0492091c1ac806300ce011407282cd08960b0c228807103162e045628a7b15b62a9c0138079004a00f41038bb5085a2eec0f0876280f301e45c084d10576110c1e383c3176a2e5c28a860d0a660e441d5808d177e192c0e04071808e214c1ac804d010600a403184d1000a052c0d080b9029a0924123804501ca0aec22185ad16562a4c07e8ab914ca01e41e38027167a01c428a86450c961834288808c809b01345448b34809b062c55640258a2a011c164845106b213cc05c8d8f01fa062c0be8b81154e2b6c5778315009a03042688083005229ec00a8005004a01e46dd814d0296091c12481a1158a157406b8e0f03b602b432786510c9618cc35686470f1a125c387807107222dac1a88d7e81fb011c05c85ad16562cd444d818509ba2b7c1a080830d6603945328649004a01c205cc0b9031a062c59140b9945a2cd2023c4c5008e04d40418029002a048427480b90a2a369c37440b98066292407e80b9167a061c5ac40b98066011c0418a4901fa00a405c806906fa0cdc0318335078e06aa1bec5a116550cde1a88d90866b2a5c0c38a928357138401980470106292407e81ab004a00a402280e510d906ae532818714d503f609084c501f904860908033008e020c524802900ce043c05c4121808e020c0148033059a0b0c09084eb09da139c351806a8243011c0418029000a13140a6812105461422090c4c5008e020c0148005029a00540198a49026a0b3416182c908a20a046f580b900c6057c1038515097215c42ae40b981720cdc57b40b982e205d459140838076020a023c03314922bac0be8b30807b0b341618e0f1c7a058a011cba30046214c01e8047161605ac5754047808e02e429f803d03921cf400282cd0586355c3864047807a131401984e901fa14240e885df0e7a00fc02340b988960b0c5d385151d0500f601e8ba709da1c140fd801500ce06ac0af403d8bca0d4405c8853007a1cf401d856b000a1f546d5836d14ee2a8c4338b7c807b131427685090bca02e4429812101fa00f40348df90b6a0d3a01ec35100661154225844308a200f4425412195d6112c2768451024201a46fc834f020a109a090c853030217941a880b9006600f40908db3107d04865be84c509da214c05c85e506a20604019803d107e0cd4385812115662a2c55886150aa6168a090c35110ce29dc01ec1cf0242026401e83ad06f91c2e2f2835109da) (q (ReplayFast.packedGroup 6 0x17f46db4b7987e611b4196840696e3197c6a28b6b96be27ea5b3c26116c70b846b64b5f85e212125acc08511a124962fd892496a7084c4a84ab1840e080c27988be94bf29ec468494185d2375a342c685113a021c4a048bb94be2ac405d80c318991a1604288ba84c30a7c130445787f6115a095cd450d0a04ac0f380f7029e09f25a7c4d1049d2d2e1ef8d69049919661818e4c87bf093426a82508113022428f83df0646196406a4b4792322d0e33982b2964f093c2688a2c8d1314fc344426191a2019c4c2826105d22c9c04e860b0c1a1474238895105b602141078191164a2cf652381ba9673053c13f4b35810a06440da4b318b5e0a02597c0051bb52cae27a85c281af17d406b4b2784c22c8c4c28b27122e0bfc0c8820f0b0e0b840518ac111a219ec32f82db010a2c940dd851d0c1d2b0617a8d450d0a04c40f6847515812c9e4c2858700ce247448b88d1143e2464336866114f52c9616d837d118d2c6e2cd83f101f2106a322cc31184e13dc2e142619646245c4c28b1b143a098410e8645161f2344328865f1a8a2972130c067161e234416e85f305ea028c0c886510cbe09844dd4b2380ce254258dc067143a2c5e4a8891d122e2344328865f1a8a2c4e48c8a1e961f083c4a840d7923219b433886370d0e035a585c18319d51c76334871c960f0bfc1884b03810a21f257fcbdd18fe06046354aad955a194248ec2f505ee247257dc955010a235257bcbf717d2060c5fe4af58ce2195c0678af382a231dc0c08c6895df377c3544aed88761022575c44f08821022574c1070231295e4c488a71252295c0428ae78cca1a040dc4ae58cca02140c8868103692b260428c2895130844109892892e30f5405380d092af166c19bc3f109060cda166c2cd198638ec60342cd859a05e40c28cb290330bc419a46f58df61bd20abc10102ad1fa605d8c008f87028c52446259c5e0c42166cbeb02da2fd2033c29f05ce019c0a1c2fd042a0c42092c4ab09621522033c917024a019c17381ab0286261404e89bb1b4204744688a0b13d62a1450982a90e5a120c1f882cd13f5050e09282e705fe0c4448b82571576050c4c280a302a22b2213dc2e70b0a14b430541438416019c173857b1cca2a24306813b0876255c3e188190146054407c8624824b245c033897104f60c244c287e9143e028c17a89190cda19c433086570d0e26ec10e806705ce06ac04e820b0bee234450589eb010e04842318125019e0a9c07081e7049a09440ba8143037e071c2ba8a6b0dad1fa6544813b043a1fa44ab4971922e287c4b8827a95130b9c2bd81db0392093a4b8c06705ce06ac178820b130a028c48c81510cda19c4330868711a227ac544812092af0b9c2bd81db0a5a149c0e4824f044217c425c84e90bd509ee13d89169097057c71f884b09da302c686818d1a2d09ee13d82e706220bec4dd427b84ae09ec0a7895684f709ec1838a1b051e339c0a8898484f7019c18382e70af63524306831108b20afc12880e1022609ec04f8a1f060e0bc4354866d0ce2198434388d1024e2b7c1538e4b12e12b7e043812484f721b413d430784222612033c06705fa0c1a56dc187031605c467a4ad585be1542183c067060e019c17d8adb029e2b544abc15f1cb2212c2768917130a028c108895695bb0fe42d3857114612b6e03382fb13762b5405a8917130a0544051821118e92b5e086842895ab0c240334ad388a2112c2124067853e019a563c21d04f9019e0338215158d019e14f80668e3b1c743014acb981a1804604406780ce2b1e173831095632f7461480c9190128f65388a3d0312293a2d9cbdd0b6631fa538ca39164a063459b4a5f97ba2f4405f8c0292af2f7452485b3831a321215ccbf518ea02ec621427b98ea2f740ba8c7e80cf0c3c50e82e70b6604dc2838a5f043a019c14084f702c20054031805d12ae16bc13d8ab1159d09ee13d85f9043a0b9c53882d30ec606fc15c84d310da28ac037838113a128ae5ec8bdf03062f924abc21d05ce28ac4ab85091563050c263824e92af28ac10e82e712ae177c5388023130a245c30080a3156128ae10e82e704f629c43138957843a255a13dc985122e028c3fb8a2a80cf297c50e85b300ce09ec6c487051b161ef252fc5b3143a057c71f8e5f09da187c3dec5ef0c4d16ce5638a1d0b66087413e82e7021a04241268143037e189c2fc8acf0f7a0b4a2d9c21d04fe16cc13e82e7021a042412885df0f7a29c452f4ac7958e26ec5658984959f14246d884e90c3d2b2e0a8891701462b2650d828f157d1896178812b0ce219bc343868f03de09ac29f8624958f082c5638985159226ec7328acb122e03e45094acb85de245c051812b0ce219bc343868f03de09ac29f85950c3d2b260a889ba958f082c4dd898502a22b1c50f487d838221f40674ac785de21b448b86a90ce21a1c55989fa946726144dd815105de21b45198a1f1426245c338866f0b3e03e4343868f04d52a3e5488a8f05a5255e4ab864c958b08742d7827e958314fc6b94abf816a31da55dce3f1cbe187a55ccc4f180a02ec6414ab38a822aca55ac6311c09059672f816502ba019c2144ab3814e07ba486c0f7025d2386470837d12192ab66ef8918955716040798252954714743054aa18a5a282254dc5af0b26183253fc25304a2134415f8a7f0a6d) (ReplayFast.packedGroup 6 0x28cc227844908490e9e01c89bb130a054416e815d122e028c5798c7710fa0a2c45542dd937600e40088d5905ba397c0af84ed0f790d0e01c86eb000e002400280af1ab205744dd898505bb05444338a8e81e3157c01c82c106120c1c130851d143a26ec07881d30102234415cc46b05be1c740e040f181061bac01a8007000a057405782b901e20544145895e84c3075c0ea825980761baa0f9c113068610220f8c019001602520ddc4470769069e6288c0f0176321a078cc4b0fd231fa04bc5450f1900e614f803880d72a344f54067801e001404b403984c20bf416e82e90bee019c01c831100d608740d38e5b0c1a16140dd81f1158e09fc0848997001a193a035c26105fa0b74174803906220274033806b0276088412c81f30c1a1c3421d84710c4629fc1f58de701e20ebc2f883851516326450d41f3922e098416e82590af616141d381f31376019c13082dd013a26cc5cd866c874f0bf425884a70a8a2a5c2d0425984c20b74174860b1cb6161421d86230a8a07ce2a38a0880d7098417e82dd05d200e418885f7034e183403382dd0bee0ba413082fd00720c440d38e5b13ee15ec2ba81bb1a9a0b4c0f881f503e6188c30f84890b8e01ac004800501e22ba2035c4f513ee193c08480ef00d60f7a0ddc51d0045069e17e843b08863804311415b80360034049403980ce098416e82e905fa00e410e85ff02b62c9c2c281a703762d646b141bb80ce098416e82e905fa08742fb8b270b0a069c188851d092e2d4c2ff802303e22b1c084824d027a0e9c6b141b1890e0be409741a78a3a14dc0118b7c82b7019c16e82e902b6183c342415b85ba0ba4307806705ba0ba401c821d13ee2d4c13082fd0bee02640ad8c4b14d62f4c0f8860b158e09fc622810502f2186c62a415b80ce0b7401c81bb04c20264174821d13ee0bf42fb83110c16396c2ba844303e22b1c13f8109020a09342e0861b092a13d41c083eb15162f540c68c5e8073287c16e82e9037600e40ad860f0bfe358c5ac806705ba17fc0dd82e90072056c3078d630a3a14ac13082fd062202745a981a7036209641d3c1b90d06190452f425982d606146228ded18a906c616e809d00ce213c04189bb05e6096406181b084b3336c0b5818519e237b468d41b1922e2bbc52f41a7837626ec1478a1a82b7287c033868501320b7404e8b5312a2056c28e81a704b212bc0d842598a6e1e4c2688c55030a30ea0d3cb6716462c920adc06701321a144a8826105fa0b741748311013a17dc3058e5b0aea1614221815b18ae26ec17981a716fa0b4c0f881f5188a316430a8a0918b605e42748c54834f019c342809914d217d410c8241034e30ea0adc0670d0a026416e809d16a62d9c16d8b2517561994340815b031e06040da415b85ba0ba42fb860b0b0a15d40338b5304c20b4c120815b013e034444d828f1375056e1f582590412353c6d883a70186226c0ad8c30874f034462389ed18c109661f5814f1bda01e4061889b0c8a056e2e98c2e80f3060466d4039943e0b7417485ff16e2183c6b18b5902b6314c0ad82dd05d22dc4238860d0aea183c28e852b04c20bf418881bb0bee019c42783b100720b1c12c807904122cbc6e3407980f2353c374837b1516303c68f8cf1021a26ec1318cb084b337e46f6837b16962a2c607415b80ce0b742ff81bb16e20ba430784710c1a358c28e826105fa0c4404e8b530bee2d9c08d82db11c2027c5c7825902760b1c10f8bab01aa0f44545815b0412049403c86e906f60e9c198807f004201cc1c1415b8a4a14ac6fc8ded06f60c6c1d383311cd601fc0ad42598bea27dc51389bb05a607c4179818f179e09646f749f7822627da5c7c06716a60b7404e81bb16ce238404f8b7105d2183c28e852b04c20bf418885f7109e020c1d88039058e2e3c10480790dd20dec54580d5175719545cdc66114bd2e3e6fc8ded06f62d2c5458cdb030630725a5c0311c51238606786530caa351433088e10d530be43544039969600e401182d296e3098417e82dd05d20c4404e81bb00ce0264342895116e22f4c08989f7171e1c343054b8f844208644dd82f300ce1a1404c8a690bea0b742c282411876069c62b85370363129c2e18c5b0c2a145462c41a78362069c349865f14bd2dc603381bb0d0a254416e809d16a62d9c59286650cae0354067889b051e24f25b3c8af051e234a591c6650d0206040dc41bb8376287a386c1130f2a094a0ddc06705ba0ba42bd860d08e21a140ed851d013a2d4c59188d105b62c9432f86651a8a1a040dd82ad122e121c3864a8b971e27ea4fbc64f006a09324d9c2f11cc212244fb42dd85ba28721efc4ab09de26cc01042dd84c22d9c5b8829305c20c0410e80671736254431388d105ba17e404286510cca1a04545844b0c4618840fd8545158e042432783df001a002c3b14a8b85260b84180821d041607c45458109158d2e6e1308b6716e20a4c1808bab122e019c50f82f917352eae5628ba783f616325b8ca1d00ce245c4dd8b7114c12e7e05289fa973b189c50e49f796be1acc4fb4b9b890e29846ef870c96cf0a7c5b34b99895e129c2e34b97865a35aa5c9c21312a92e3e1ec89d0971713dc2e3415b82b60082132ce4104c9011e103804704092e060588e708c9f09341ef814a8aff134429a4571843a15fc2b8864e96fb))) (q (ReplayFast.packedGroup 6 0x261417b8123122d1a16172822b85f608aa339c2e50451193e2d383f90845156627a85588c8b064416a8636890b2a0c242463385d62bc2317c01900262e0230dc827086a0bac169453d88da0eec29e83b88b671344299403185ae00c40f945558032004c05745518a4e14b43b1453d865a0fb224cc299160d125e152831088d7088c13f42b98aca0ae221ac4b5003e08921d1c9fb074627aa1e5c55702a50ebe30583a78abe08ea156c2d703e6231a134c2eb035508ae14d8310845311bc3b74201870e0f541e5403181d600c20f7c0190016024a0d1c471034507b628e8e5a83d30b9430641a38a5615dc30440a988e2183c30685250a5602a2091c0850322048c3368b12832b13ac25c415f856e0a020a9c46f0b1d048e16d811b0cc219f431b8123045606d2095c2fb0b5e350a080c1a30d2503a60a781e881c7132c0a64017943a038c00b820b042a2544030813f11a2194433286810cbe351404282df03d9005e071801705f600e418882b705c603a40958b5312a22694042815e81d323445a980170072054c0ca810100da03a40f789a50522286a0f7c5af0b1a080413f40e981d22bfa080c039160604042d7858d04fe0a04100810d17b907b60da82ad1526245a0cacb9f122d054e48b8b9f12a2194432f8d450d52287a095c8ab06220b8c134889c820324c4148895281d338ac2d940e3943a234400b83070256018410b8229130a04040718da108d60b641868039122e21b45098a8514360bd439685650cda19c4330868b0e321a1c0e081f30c060204505851d08da02d464780e90a7e07b40c782b103b204f411b40e98c46362c2238dd90775038e6d08613060e17342c6853f10da0b6440f8823122e27ec3178a5d13c61c8c3368671032a1984343855103d6038c07481530c6507ae0f782ad03d504061488da10c26046c16c85f3060e0bec40f8823122e21b45098a1b05ea1cb4080858d0cda19c410c853f0cc218dc3438551032a07bc07180e902a618cc391862e845308a44c2886d143e02d405b89fb0a823232114c12b00c20c34114898485bb16d408284110a0e10a2114c91d08d6046c16c85f3042e0c1c01c8917143e21b448c866d0ce2198438c86870aa2070411882290102180c31b851d031e076405a80b713f615045598c9b02ea1bac01a8be6856700ec0a6412b860e005c17d803905660e9c4d3898911aa255448d82d702360b740c880a305ea19ec340812b1a8a086409884350d290e9e4c28b171b42245c58789508687060463841018b5e163413f828109e604040b042dd827e2cd2159c01705f6359a0f1c8ab0522234a06bc57d0ade025a00bc01700720b8c18681e3002e0c34171803901ae22ac457889d051609a6109813f197e1c847278a3e81af005c171826901ae005c1718b5284d300e449886510cbe351401c899311ea2d7c4ce42398afa17c20f1c9a7137a0a2c0f141f385ae119c075812683c7269c5c9895515f6057e09f8c4b028e32fa078cb6b122d037617886b2802f005c50e40db89d2172a00bc01705fa0c4410a820b00c2035e4dd88d101ae18044a8813f0083021457386508057010c24c4017943a00e40158a89002e264c49a8967148622bc16c80dc802f00ac00b8217008102e6331868d04690106544831105da0bfc02080b91a1e2c8430080f102a2036c5248ce703c6212a078c929027e295a015c9bb002e07cc07880610aca086c1838239061200ac55d815f02a221b455f415f930e23bc73282f10bd625fc2ca80d981f2120c1348e41025d00ae4c2815105de189c48b802b031e036472f815f09da17a206cc6010046189c01c8afd19ee0b4c0e48cb50466328406c8a330bd6169c1124239930a245c0a887c283e7005c0788985042205446878cf90612397c0af8abb09da17a431340f18516018200bc9bb002e03c20aec13f12a103c650e855f01e1035e16c828b0436035a078c06105b20a2c10d88d101af254409f80d70ca1037609f8ae481b70b642f9821b0d2e0acc718868f0c82099c30a88d681af395433140b98072269c455895f11ea24c44d4891d1559010601c828b1156257c47a89311352046c16d80a30322035a00bc143002d00c66ad8238802f03c41888017031e082c0188abb143a063c02089bb016a0544030828b10ce31da020c5f30072257c453896711de0b6410d811b05e20acc3398978806328744dd8985123a054448b802b8be60474051806103ce0b6410d8df4802f03c4188834300620764266851d0622082c01c8023008217e455d8d4d05a6155c05c8d5901ba036c2c88017003e002400880af0b4221b408c843b00ee10240f98b97005601ac6438c9502ee31e2020c039137601040ae898502a2245c051806105162bf463b82d3015e005c6ac406180722692020ca1d007200446ac82d3089e11244c282dd00c201942128a328063082c1a183a7157600e41d78985143a374c1d38abb0bf200e401881d105a602e46ac80db023100c61d38abb0bf2020401c806d022600c403b804105a6356406e8017012a2e5c29e8497115e23e4051887c892f39944368af510fa294a020c4510082372c3cb8b970b210ec62be84b8875f17e40088d590396114422581d10f6e18846b9810d00be155427784250b8e177c3dd43a7810200e450e83a71cb2374c030806500b200440e88d5905a6) (q (ReplayFast.packedGroup 6 0x3be0bc81751a11037e10f80ef01bd0ab606080c51835034e03780d284cf0bbc13342ab88ee105a153cc89182202ec629427d896a12ac2e3426d83e608be6ef80dc845b004400280f4844b15bc1d841ed888607b401141e388de367430640b981d602e40f940318ace00c20aec21b0c89054e169826d0405033e26284cd0bd101ae6c3828880a313542c540478d7e3222020c5550c2e12e2019c51903b1009e375814d09a2182a00bc0170072018402085f905fe0b8c18880330bfe0a9414c810f022e09fc06781970c5e011c01386210c3e10ec22585470a8a183472d82d30c360aaa023c62f032e17fc2fc81d503a614742968527008e008c2a382d30c3612e42ad85570c4210ec3064033802e010417f806105c60c4401c85f900660a64087811700d601440678197004e188422582d302a62ac4008800519b1054e0a98d4b09a20534003c007000a02c20a9c03b1b8e053400884a10449009e0cb82e305fe17e40a983a504062ac430c84ef1bf200440028289029a0b4c2508451004d054e0cb892f040a054c01d8dc7029a019426b87d5143627441f68a8b09fe10da0a9c197026a03946a582d309a2156c21a86de819f2aec49c406b802e010417f806105c60c4408b8299006600e4035819703aa074c28e8081143a23444d282b9143501ae0208307157621b405a808c80a3132c5674033802e010417f806105c6125a00bc30f00a201840208033038a072401c82ff002e396c305843b08de13542e486208067018402082ff042a005c13480330c42187c21d8e5b10da1b841f5806b07461f3c116403380820bfc030801704d208540198abb019e21b40ae40cf80c2085405a40338082014403082e3002e00e42dc86410066127c28a8e5b02a6182a019c04100c20b8c00b85bd0b7200cc550860a8067010417f806105c6005c2fc85bd00a20854134827f0aca02d43208619006611bc22c820b007208bc0f186050b1e00e41a1806d021a09f416381d90102033c32986550cc204a415682a711ea2b044af40339cb600cc28e80231a9908be436822e8c8301042de85b905fe35cc21d8e5b0a5a149c5044617807a006c05740338cee396c01981d08acb00e40b0805d00c615941a1858f91da0a4447a80a312bd0d0e515818d06851596436851198da322c0c28a2a845f31dc636816d19150146187806105c6010417f80390bf2005c117842f00a207240df814d1cb6182c00484430ada0894169415d87d601ac11683a280a3018400b821504d201440ae886d016a0fac0358cdb03022f820aec0b507450146020806105fe005c1178215157609a473280b50a2221b41f5806b02ba0142288c061002e09a41d1442f8a5a15dc30543a390da0fac0358c86845f09a402082150b5e16342c98e5b10da02d41f5806b0f9e0724643822d99b605760b48c7881e308bc1168ca280c30574172803916a6048c0788cc112a204fc030427f85fe0b9456784c7098a182a078c30f12a2010410b82ff02ba0b942fc806104fe187c31081f50876112c72d860d01e2353416984cd0aae1d9404b427f84fe010410b8061027e00e40ae82e502460bfc2ca85111ae615140ff83a3112622bc461828b085d0e8e02082ff0b2a09fc03085111ae613bc09f803902ba0b9409185f9010a03c41d184710516026449e8c248a230104244843b04fe03c444988cd115e0366178828b04360362078c13f02ba396c28e827f16a602140dc867b1a8a03c44dd427f80820bfc0ae82e504fe121e14c831084ff0c3c13f42ab899a155c6ce858e84ff010410b803902ba0b9409182ff0bf20aac6c586210b26151c0fd854503fe112c72d860d04fe353426685570f3e025c3bd876502b61f5c4028085027e029461242ab8556085a217c0a518d90e8e5718c3b1a9a02642388676855700e44d280410b5e05745a982aa8513156c112423785e203620aec01705120a945a98039143a23444d28951046e057450d82df010a199433185650d021a3429842f388de101a11ac5811951010650f803900822692114c2fd042a125a0d5c0a3066904f617b89188083010417188d105ae10bc0d589eb0242197c6a2871f0a2204f448b82f9122e1aa404f8487143601041718919130a0bf41d283110a7e0a6430b8599137504f616b804105c606ac4f581210cc61a3433286bd0cbe11a4043811b0bea1a1411489bb1416086c14582f301d61a4c11a818f027a075428e83a28a23234416b804105c610bc0d589eb0242199432b8087041608544c2897113f510be34a8b9c846f298450e41238e42393c30540418072048c02089a5173a2d4c15589bb04360a2c17288d112a20b5c042813f0d2e282c2378e5b0c1a14742af81b91c8e08da155c2e511a2286c4a882d7010a0a4409f82ab13d6144433286630d021a3429881b90abe2a8a155c951027e0a44468808505ae209441082e505fa11c430785250c1a14742af81b90cf619fc3418d450d1a190411b812914be0864155842f1b3a056414c827d121a245a34bc2d701d602e41be4695854a005a345c3eb19b50ebe27385ee80832d4c01c88d1134a254416b813f075e28743458a6113760104331821b0516180472a43af92a2021401c89a505ae0b941148a0b14f603ac33286630d021a340dc81b50a3a0ac41d7468b8536005a091cb530bea00e446889a512a2) (ReplayFast.packedGroup 6 0x122c566816f15a1122e2458a9102de2a62245c48b15fa2c7c58c841504be07844b2448b891605bc5ad42b986a20ae237ecb6916fe0d4c5ca402586a200943c644fd832a04d426b856306cb2c440b88b3686c7114c220856b04660ee2012c025032a0d8c5b6813509ae158c5888351067235fc01584fd06ca2ee227ec24900f90d96227855f1c1a091c03ec17516a900961b1835106ca13f43cf818d02f2009432e8b00804b0c7419e85fd08a60b442248441026a010c24a84d7005612046bf83390342158c2ac822709e20e441fe802515fa2c7c58c87310a462c7437e855300f91e7e5b485d308920c7409a84410bfa114c16884d70f2715645d845d78b9a175c2e88b4500a22dd230dcb6f0afe2ca21b1c61b06c60d443c6c30714951dee51a81731471186e5d08195826a132c0ca406987a213e40348e108ac717f42fd831d0c35148637c85630a411dbe2fd85f909ee17023b2c5fb0bf22caa028c5fb0bee0142391cb8d0ba22e42028c24900a106562fe85fb063a0652390c03b038e374238fc5fd08a60b44224844116ee2d8418e85588e3b05dc58a464183be25ba312c39b065100965848b01160a009458a457f8bfa17dc2bf458f8bfa01c62fc80708aff07242bf454397420d7452544e594962dfc1ab8b68897b2dfc1aa8b68890317f42fd81350636135c25c440d89ba137c58243ef897e12f45ba43dd80ba0ae211fc23f1bf50d2612381468647143403084e90a1509de17f862084b3092412c4233838e12520bec1c70a8505861bc850a81e313946df4089873600b451b8e0280c301842ef84c50e1a14144ea85e30996132444580f1011216d42d78a17144a120446d8161141e103433b80e1135a190416b83e308c21c3c093416180c2177c262870d0bc6141426580f10112236c2d78a250b6a285c24089d51116287423383e3091a1b943308e6703e6256c4d682e3069102264ea888b13820a2c4d68a650c820f8c04440f180c2177c262870d0a0a27542f184cb111601bc6918cc9182229944d6823302263292044c3ed19b6306c0c08d1880c302243c980f102c2177c2f185050996131426480890ef61c7c1918a6510f6266c0308625128619041f7813f07c6336a030c5df0bc6132c26280890ef629944cd87650ede05a409f80610e4505862ef85e30a0a132c262808901e21dec0b08a650ad226620b0c5df0a0a0224320879307de0f7469c40f18112131426585e30bbe1dec3208089098a132c28285e30bbe29940b0858f134203c410a862481e32324441894b01e204fc042860118810586282806d0b1e25f4441821104ed022626484c5099614142f185df0112082c38e821502c201b42c7864104ee177c262817d1a7909de4e6897d1106243c1f1822d85ea028c23e833482fb177c2f184cb02c229942b4817c82c3177c2f185050996131426480890e3a0854171802309d21e7c6b78e5f02c209dc17d824f02321904116872108da101c694844f03951c861f787208e3b177c2f184cb0a0a1314264871d0c811c861ee8cdb1a3a060460f471d87da34d41ee82550e4203c438e43dd8f1a21e41ee887a8f1b0f8c1f089c68cb718a45084641802e221a2c7c4c90bbe044c206417d8bbe178c28284cb098a21ac4cc806f134a0f8c66f8d211a6a1c740b483ef0f1a340a044c62502fa044c0448d2901e3190432d4089881a05f4036858f0c4a34840448cdf02f603c2044c86b133624cc4cc89a1042602222c7c2e10b1e0c423cfc79f17e630540b48bfe8f3f1e7c0c0817519791e7e666816b19ed05f63cf87bb1a1605f466647bb830e0604662479f97e630540bd8aca8f2f11b4203477b8eca1dec3b74793898a132c2f185df0eca1dbc0c081690e3a1c8c3c6c4c9098a14145a58d288ef7060438e476f8c02338a3b2c6011a451c8e3008d0480c313a402e88bf187a16bc10a884d128e18a4030472199be0604690462585c6189238fcd2d0c0234aa38ecc210c02308a387c6c509191c36172860a8dc32b546ef812e8dbf087414a8ca88d7f118441e46b3860a187a1c5c5250715144616b812686870d0c2884697852e2b12241c483163511a62348ade885f0bac217469585e22412341c19f0e1d14c616a85308cff0bc417c896a8cf70b6c094467785462aaa32ac1371c41134e23d847d08ee245219dc4d30675194e23d847d109103060518a4c817b22ec06080bd018a2f52066c0cd01962f32320c00f000a024a30dc4f9097118463088d128b932ae42e48be3018e30b2156c2ad0c2203345f1461790a6191a308c2ad1925172605e80c117ad171e17486108b1f0afc15a824e8aab04d42aa42cd8e560834397421f859a087c59b8a390b1705e457c445188a229c22b7c4610db5159619c81c704a9114651e818703162d52077c45101dd155609c81d489ff300c0ba8ce8898f131c265824e8943118422e845b117111ae1748e6b0c21114656d845102e606245fb445195b62ff40b78c12886f117c230845d118110d617388b28763117c230845b11950e8e18185b908d50c1e02f82b9806a01da122c66b025d08f601a8a6c843f091411e4185843e0c1c15c816d030a2bda183c21f031a05dc57b42b997da05e465a421f843e0ae40b4818115ed0ae667a816b1825087e6658cbb02ea2fc2077c0ef19ce33ac0c68bf481df03bc60381771801))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc54840c5806a3732016c02d067a00f4022835d004a17f42fd84490bf2113c09a825717820e540628bb7099620044f989c7097213a42818bc913de165c21189e8818b0114016803d06ba095c5e08395067a009427d806386f6271a016c03d06ba011419e802d078200941bd89c8805b0f042fe85fb026a132c06284cb078200942fe85fb0bee13b4299807b162a370435580631abe0ef4540802d072e0c9c4e283290a060ff426185891785018e16782c5040a018a03dc39513b9018e58a8b3b00a7077c4bd4045807a0d742fe85f700c62db42658275007a2d941218b730782090c5b984e1007a014c5b2835d004a27740b183990e0e29bc358807b06820114058424380a6018c5b684cb007a2d941ae85fd0bf604d427384b9048629bc1cc88008487018c5b684cb01f62c041de8b2902e205bc1ac416380c62db4265803d16ca0d7409a89dd073229bc1de8b2902c6136427384ed16e62c042898de482c717f42fd80c5901612e2029c06316da132c01e8b65004a04d454e83c300a61ab435a80c507ca2ca41de8a6e80a7014c2fe85f9068237f426c854916e5031606283c30bfa17ec2fb85f90d6a1c0c1f3824316e6139c25c880d0c52203a031c03d16ca0d7401284dd06ce018c54e83230d5a1ac435a86f702c62ca425e8b6f080a17342eb8b7707ca29bc1de84d516ea176c5a283ef01e229040bc8b0087cb0e6405f83e4897b17f42fb84d1039214ea1f7c0250f2a18d45b78b750bb210120b1c0250312062c0b98b4514822c0431a805d02c60fbc5bb85d70a01018e27d803d067a018c5a2818d02ee2904580803506f61a7a031c36709f600f419e80250bf212f4520837f02f22c04031816301f62ddc5b98615139512f601a842d80b21ee21b3c03d16ca0f041e18b73153a03ec580817702f20d665a2811714810c8e02983c31aa509d62998b6e84e72e94041835884af17f42fb85b282fb00b4312415589aa0d9a02bc4d504960924575859080ab29440c58b3a807b009402a8057007a0c8c5a88bb10bb606340bb818914962c3459984f70afe331c70e8ba51752185c55241118da6123201ec03d1742044402b81550de6357c0128b6916a22eb426a824b158600bc194817d03122cca0bec45308921104227857f02f9055626e8025175a13541b385cd0a0103c62fd85f909ee09cc2e1405780aa00f419e80250bf6112422085f9089e2e845b48bb109ba10b42038bad097a015c561848b093a170413a85c280af0cf42fd844f0bf2112436e8b0d00ae0a141ff86a10a9e36b46e080f108261c5c2e28ba904ae05542a08a10897b10b45d68b69174212fc01285cd097a2b0c39d8284897b00942fb848b09a22e9430089d5022a0e02216c5e100a10ae608a8ac282fb2e941de82b880ab00f402a8ba080fb01f4588405582fa2ea42e984e3004a17f42fc854909e60154378842d160212fc280442d8ba6138c0128173085a140224dca510afe28e2216c4bf0976186a088c4bf16d101560128dad00aa2c340bb817914962b640888b5082fb0cf401e817d093a10b4191448b807e3342216c595004a17e420a861513ae288c1c085e70c6a17ba20ac5cd0ba20d9c5d643e996ae06345284323807a2e82143c5d30b9e2ee20bec4e30b2a00f419e8315004a11242278ba116d2108c25f817d09a213545d28bad0a26154c2e885010de61bc424d8dad026620a402a8b0d0bda363c56c417d897e00942fe84530bf6112422085f70bf2113c09a84b902fa2e94041853306b20e440168329107220746af859710d105f62898725107220742cb859d1569016e30a8838807b0a1c02d84cb004a05f401e83e906ce2ccc5b48bad06462b0c669818716a10c8e14286a11b5a015419143e9899617f42fd81350a0612e45998449067a113c2ca8423103a1054191cad902e2061c5868db316a100f60be828700b6132c2fe85fb026a0fa428184b9007a003407183230bc62d440c38b3286472d0419188bf052e061c5ae432386462d021f4c4cb0d4e2ec2191c171163d05f6265857f064636c428484e917520d9c5d28bb102fa2eb21b3c5fb0bee092c5758588864701342bf8287099617f42fd81350a0612e4006814b038e114c2248441089e20045d28b6905730e6c1ac4287850e0ae402683e88573132c7058025059e0b141918d91040a25bc2fc89d710f2084430a8b40850f132c7058ba8847b0814320405b949600d41bc80e3047a01dc02d8449067a132c70582cf058a113c28683231b22082415183e9085a01341438b3282fb18542fb85f90c022892026c453088215fc0be83ba804b0134012835105720ce4272435d88a611041da808307650ae61ae82b9007e03cc071435d85720d44286804d004a0d5401584e486ab1104227836685730ae402680250a862e1215cc04d004a292c1ae8b7e809b009401a804d01c600ac15c84bd17090ae6012804d005600d407182b906aa2e8215cc4bd16d9013601283510916013437e81dd86c635fa026c02509161bf459982b900ba2c3402c8aa50d8e0ae424582c5059e016402e820303ba01340b7829f16991b1e01282b90916120416282cf00b201741018b7b153e2c143638b2d03ba2e14062885d09ce0f145c446c78572009402e8b0502ee00941a88441089e12f45a883390c6a1b1a245c35107d90a1e16282cb050e) (q (ReplayFast.packedGroup 6 0x1362458e0c808b13ec03683d1000200ac26b81350706158c0228233006901162248001063604d426b84410bfa114c168806d07a213ec1c185590a3a00ac1dc8d410086360c01640438002135c0218441089e1b2201ec48b081500d603682cf05a20b14228818b043d00b62fb85f9005a2884512862b143900b6313862d1a7d00060a6802d032a00040368069007900b6000814d032a00b41b2817903162be2017c171162100b6016814d032a000401e83d106ba00bc5b68b11072a00d40ba8b5500ae2ee42fb860110fd00d60a68195000200f41e8835d01860324554872114f900be0008179161900b6000806d029a065401e83d1070a05340ca8001007a0f441ae802d097a2ecc0bc865d162900b6016814d032a000409a8b37167605e4268856315f100b60a68195000200f41e8835d0316095c5d94001807a0f441ae802d059e0af409a8001099606545b08a451bfe00d40268b8703ae0e540178b8913ba031402f402f8bfa17ec0174035800200b40ca8a451bfe06845b084cb007a0f441ae8025026a12f41de8b8714e613041ca817d0d4a1bec2fe85fb0a462e24017c4e7100212e2000c03d07a200b40008a45170a00d40178a730f7200b40268b8700ba2c142068044805f00bc01a803d07a20d740e380670f71011601e802d16c200941d48d5f02ee1bcc5a4840500ae17645c6402f805a2e14596802f005a009401e8b61170a01345c38b2d008a29cc1e8835d00aa2e24062807b00bf0f1454f405581f6080a022c4bf011216940178b8901f62a7a017c17316090006000802f008a01342fe80711781013601e83d106ba095a022c03d07a20d7409a804516de134425e8563009a2ca2022c4db007a009425f80450a021bcc6af83a908a61124220844f04e501162e68155063a17f422982d10892110409a8ba5175a13442e88792805f000418e803d07a20d742fe82cf0bf60b1409a8bb316da020c26884bd14fa158c25c8b37072e2c4427880cb176e08140ef885a800300045258ba116d2017c01780450e0a2ea2022c02f00be13e41a7804500a32ccc0c48b50808b11242278271091d00be0178b19022e05dc5ad402f807a0e5425d8b0d09be05dc09a85fb0bfa0c7427884b909aa00f4012802f1b52357c37985010bb22eb2017c02f05722d42000ca4b007a0f441ae8025006a2e8425d8001008a0e5404480511b9a29e2028c20b0a7e0b3c16282070a0e25cc0f08162808b082c29f82cf058a01146e682070a0e01360b98b00808b082c28e82cf057a075c5378399035e250a000cb69008a13545d0844f0882101c01e83950626136c25d851307a20d7401285f7175a000419287fb13ce1a846af86310de615842024001872a0c4c26d84bb0a2600941ff8ac3022a2d442ed86470de6357c29080010c7501165d08035007a14fc1e8835d058a17e409a8563029601140e38b290a1e0e544f989730a822772022c0350296068425d803d005a009409a80450e3e29bc2eb83990c8e1bd42914045806a052c0d08449063a04d422085fd08a60b442ac84db097600f401283950a461bfc37c8d7d0de60ea42028415150d00f60168b95007a01140268063170901362658195148a0de470581e51711011601e8b9500aa00b401285fd0bf611042fb844f026a01445b08b8506261304265804d19a6015c55e840f171a0a141ff86a10266011425c413389b2139c27484ed17122e4458285130aa604cc318404d805a2d240a3802d1692015409a85fb0bfa132c25c802d16c2061c0ba8b2d160a01346f983bd153e29cc1cd80bb0e71051e2768175160901460ca8ba1007b00b45bf803d0b1e2ea201ecb9504ea014401e80f1949606345a84051828e00f426d80550976009402886f31abe03c402b8323048e290452c817d050a28a41048a2e848f015c6af8055097600940bc8b01163a05f41428a63156e08260e3834880af17ec2fb805681e328e4191858a80a3015425d80250a02173402882090bb229645e5817901e22c72104c5cd00a213ec1434147807a136c02a84bb005a00945b08b2d148a08240a38d5f0de605e42808b050b9a03c40288722828f00940be8a73038e09640a38b8d048e0a1455e4209831a2d2201ec02d007a2dfa0f2c0350a7e009416782c507ba29b45828a9f041207944b68859014a23a213acb95029a00f413a43238892113c24942758316292a11ec4fb08a105360168b7e80ab00b4012805516c22e1c268857f165a08f45c28275148a00d40a68227031205cc5a48b051c2a18d41238b91171a18e455e4275847a2e142bf824383162cb211ec57f165a020c53984d10bfa17ec09a823d148a031c0b88b0509da1d2c25c423d965a009416782c5006a0de42188e0b160a08f45c44055826a065402a8bb309a215fc2b18b37162205c4031c03d149d015602a857f1749015609a80630ac6134432e836f00a9018e0318af902f200f424d406382e6062c51a803d86de0c1a016c02d007a2e52022c601102d00ee2fe84e70bf21522016c5fd0bf200b4740802d008a018c1ca8397007a0d742fc825717662a0401d8d51077900ee01d820280c700f41ae833d004a018a101c5fd059e0b142fc8549016e13cc101403b807a0cf407d8243007609d457c818b085a28d213ac03b007a0cf40bc8173085a28e2121ca6702e6298a0b1caa9152a) (ReplayFast.packedGroup 6 0x16c69d4201809a017e100805e808b011402641e5859e0792119ccb5197e05c45f6421f99ce05b4684420987261a6a103c4790919080601c8200840b1dac405874b0f021e94052856e840320cc316882c83cb00040ea41e188f611f43c441df85ca0c42092c05703be0134092803900b9077e3a5804d07a2049401c83eb105a202c316883304d21e043d280a50ed605ce109856e82b71bb40984063842a018a044c4b109460c7c18d815b076a0954238853480d301a43a5405d8956128c18e831b0a120dea028c2e102e500e6028881d007220cc02e88130ed6118423b8613011207cc33080c51ae1077638781f281f70a7407d40358d7a1b9a017c035005d06ae373848c832b05f46cf418d85fe188c30f848904f90626172849882fb19ac246415f86060a6c2d7815f045505ce150831082c7367c1c380ab07a638ca0acc2f5035505560f9814d8da2100a0a4c1910156278a0a3c12f1bbe07ca099c2ff1cc90456238894081f708741818b3081e7086c146859b046d032e2cc828f02a233ea01cc039009b005c3a240398e961dac3c0880b00360054058800d07b6029401c8801012a0fac0438c2a8073032c026845f00ae0a9401c82270bfe0c8407980fb022a2e5c070870f15a9045602884a3003e005400684b50b2203d42f58df1023103ee18d832102260de46b58c6501d6204a079c4a3063a12d418d8321070217c40898d6b0b2103c61008d650cbd032e2ff805e807300e422f862901131f6c41c82e105420bfc0288311103a01343c0876b0e960224062848c8193160435140c58e960f6c40540898dc61b946a286610e5a399c3e382150f49013623a847b08fa11dc026407d86061a5a03dc3ff18c501c610a8d5c80af015c3fc40698f02028c3e3406385fa36d202bc05706a20054006807680bb15e402e405f896212ac25184b5141220e4314883280bb0c6c19082f280af0d441f6805680a312240284057863a0c6c02b8c1718320d4c60d4057863a0c6c02b835b06c2349202bc31d0636349c1ab8d2e80a702943544051863a0c840a4404d863a0c843bb81490f1100e63a280390fad011640583d31001010e24e84a70a6d00f61f98aed1c6d00d60bf802f0306341a017cd1b02f63452016c3770992382a000c02d00022e52012c5b1084500060178001005600d42c0824916a2120401283eb0bee17e4196803d0baa17745d884e9174100f64e989db0c52276201ac001005600bc1248b5106720dd41b98a4b031a2e82017c0010056135c22085f7089e00bc245840b067235041b983ab17422eb45d282a30bb21082017c001005e0ce41b98ba1000200bc19c837501e100be000802b057a0b2c654402d800200d4017802d174a15ac028402f808600bc00084d70882113c31a803c8087000426b802f0856010c2fe831b0bf636ec0228ba907822dfa022c00109ae00bc21583d11a820d8c240804309ee1124227842313f22ccc2fc8a03008a05644da859f176101164bd82111101010e1e880011a820d8c01a8b3302e62c3201ac02f000200d41bb8ba0806b00040158339006a03cc15e82cb04a216042868ba0806b000419c8d7f005e135c2278635009900be0168001005e014c01a8043032a13f42b58bb2808700042408b87170a15ac2768b2d02e22c1201ac053000200bc0168035170e15ac1214035808a0f440008043026a000426b856309f600d4029c001005e00b426b813514a229142b58056808b00bc00084d7026a01140298a4500af06540384053808a00bc000805309fa2cb40c38b4880a708f4022c02f005a000426b81350ad62e1c5ab81950ac61c745d9402f805a0004240802f0ad629440228b5707d205d45d984ed1629011600083d100870d8c0218d40805f01142fe8001063617ec26b802f1b76120427b84ed0bf2014c0c58bb700c62ef2029c5f9167e018c5a040458bfa000418d85fb09ae00bc6dd848109ee295452d83c10bf2017a017c02d000212040228053005e2cec59b808309ce299c2d18b3e805f0004240804500a6015c273802e80af00b40b88b151632020c2d18a6280a70b3c1628a39146a293c273820514aa0f040294035806a00aa022c4fb000200ac01a877a805b000426b8135008a00b402b805d00e201a452240719472293c2b1807080d300b4022805700ba293c51c806900e305cc51a4069808a0174000848109ae0c6c2fe85fb0bf236ec27b8a5514b6018e1e0805f8c2a280a02ec00100ba125428e82cf057a00b40eb80630405017600084950a3a0b3c15e802d03ae0b1402f8063040e01744bd888104222a54033c0a3120d017e033805f1711019e000836b060d017e000805f06d62dfa031c0591b8d017e18381e480af00040168045090213640158025032a139c276805706ee0ce407983550a1901761e183c1155d015e5228a3914aa28d428983c103be37a46e0402d808a0f44000848103ba08cc1b1802d06ee06542738a45145229541cc83c113b900b6000802b07a20d8c6a08043005a16042f8402d80020f441b1802c80ab10942e2404580da14741e880010902011402b84fd00ba0e0c02a405d89da2c340b88b3280af00041e883631a82010c0ee80450902135c09a80570a0600b202bc06d0706158c03e404580da14741e884fb008a015600084d708a611042278d7f067207741dc845104b2))) (q (ReplayFast.packedGroup 6 0xa8c11a412b853604aa0b3c4891b26067c128415d89120944310413d891204ee17282ff0273095c311410b8cee12540644101827204ec2fc82ff05a5024e18282d2801717dc00582eb01260402057c0870135024e18481f1015d002e00580190126042a090c20f014e15ba085c5f705ca02bc184810183da353207ac47d0c95032e16b8120815f04e409a82e503a6007204dc1fd01461bb203bc29d05b901661f880b2807703e44ab402987b6081a00ec01d00520bf415c82cc803b00a400e8059056a04ec09a82a1049e09340848077026e00ec2ef817a80b300a417f8835003a0a7c25b802905fe0bec25685c300ee007417e82b5027604d4126809b015d00ee0658059007632b202cc26300b2339a065cd1100b232ba057c137026a02bc3e48151196633bc673825f030232ac0858bf4815f16641478d10813700a425b82ff05f612b42e1807705fa04dc04d820d01961e9a04dc137026a1f242cc828f19f6059c667407780520bec3f5401d803a00a417f809b10690076014801d05fa1dc43b6877303220b5417d877505da086c17f87850bea1ca43bc87570236199c733401d80520bf417d82ff003a1f843d787f30fa204dc09a820d02a204fc659401d80520bf40098019015e047417d82ed003a03d40ae81b300ee04f43a6862b0e8101de10d85f50cda191403b40f5823a007401482fd0026006405782fb0016024c0ae80f50f221cd4080876082bb002c00c80930f1e1ccc3af8101841e028c56440f58bea047401482ed043603d4336813d0e9e1cac33981af0e7d03d601482fb05da057432286730359007601482fd003217d417d82ed0016007409a878b0f961ecc3da872f05aa086c0f786730f7e03d43ae809306fa0214075810083df0bf43e4862b0f8105763f887ab02ba1f7a0d9c7ef0c561f9a080c65f1866040461a41af8436047416a85f503221914349866d0cbe04f40f98726835b00a417e82ff0f5e1e3c3b6878b0f361d640f9865f1a8a04f439540778f4e18ac3ce4029805217dc2fc80770f561ebc314879c80ef00a42fb882f005201dc2fc813501361f8409f8ae104261d4a04dc4b3095a129425b8629141101de01482bd069500a60058139002604ec00c807705ca0b4c01180290a3a183c04d407780ee04e4009813b061606ba03bc7a1035a0b4409b813502f614740f7807706ee0de412a882f0a3e1ff203bc00b002601da0d7c2d303de00a20d6c2d1059e0c2c3d0800b003206bc04981ac835f04dc09a81b3035e0bca0d6c137026a0c0c0d6823302de30da181c137026a310c5e8816b18710b3e09c813b059e0b4a168c2d10e8d0bce5f5823302ea32ca168c0231a9a0ae425984a50a6a04dc09a8cc519da0c2c0b48d0a859f002c0098019012600a20f8c00b0032024c13481f08597041420842b9842608443c582fd0c5d0a1e21f851a850b06346c5427d8b0e19e2066c879018f0f8c1eb8880817b22ec05e80cd17c2031c615427587b62522139c3eb07da0dcc1dd409587b6241a007c00f000a0252138c0c91afe19da12ec5f308ca1a62078c0f10241096e23f83d9067e0f320cfc19f071509662d585470d65095e123862084a316ec2db805683fb11f40604161810a2cf4733415587b626d20a6c3f1091a1b342014127829a049a059c46701d6055202cc25f04b633ba01dccaf04ba32aa016c0b3005a139c00c81350276002c25284b302c207f402c803b04a2095c403877d0e8e095405287fd07aa325c648839b1855095e15d81cb0125094609c813b00320b4c221845517460ecc38087990ff907fe00b8740816700b427384c502c202ca0fec1fd05fe152a0e6c07500e60082059c51509ce1524025830500761ba426280b305ca06ec2ef856d0c42025c2258d4c8377183421d84430c42353407e40b38a6614d40e681cf1b56353407e8621087606ea02cc05903fe012c10b82e3016509261758633085e35842938056848f13bc6b0851500b9091628a84f100ad090e2d78d8c847b0fc423b8418844b11f4122848c801b003421a421f801a11aa0f1c00d03c508160068224840300342a840a9801a02a20f0c00d0ae1025e006809681af003406b41b9801a258a0c6c00d0ec50626006899681fb003407e417f801a1932092c00d0b4103460068e6a818b00346e24069801a36ea02fc00d1b3901760068d9680af003425c4021801a008202ac4490bf2113c3b28054809b018428540478a72133c1da4045827e06e2020c00d0746025a01cc2950d95007e36786ba801b1d2c022800d003e08540c6401f8f8e0134062804d001a00e43c082f503c201a409886710cae1dac022805f04d22004108808701a10036006882c80370bec0bf401585263602006c01f002a003400d804104021952020c125008a08142e684ab0946015c1878509095612c425a84a3008201a402340578b9a0134316883300ae062402e41df85fe077a102c2fd042a143a100c045024a005400d80b10749063602282e30456049425582fd032e249a0bfc293194d03463a5806901a101163a587a5042601141e88205009905ee384818d02f605fc0b38cf4831b087c0b48b0a811304742fa82f9168d015e02b882c80bb04940c6405b85fe187a022c0890089015e3158838808b015c18d831d06f60804026804500ba00e425884a30a6e049438685df1a6e) (q (ReplayFast.packedGroup 6 0x28543158a188177312405d8c7a840f017c2f541e3885e02c20e9c0b10d6501a629685270039012650b8885009201a4109894e838b081c0584069942607140a182a500d10716442804902bb08444c0413784f2156c5c5412985ae04a2057c3e1015d01260248a168117003c6e3404980922214045801680df11f4037408b811601a2088c215053e2d8a045c885002e22140458913129e233c0428daf13f20294059408b854a050a024c111009201a4509406f88f2240a024c0490116284a024c2a5110a005c4678daf009202cc040898113f2244c17a81fd08f219b4338866f066a1984343868f00da01bc56a89cf01c2046407b80a71372090c32c858d0a0610ec2238de304e60ee2053c15103d6074c29f859500b5012605380488263244c23e8981129e0304097cddf1ccd04960df81c505a504464428a13002726044f483e11226026c04388ce8007004c00140bf841e0522059c9450381029e05180a512ed011e10a8046811718a450c40698c5a285202ec47b07a60e1c6cf80ab0a8238ca023c2a116c5007e1528b06802709ac059877f05fe029c29f801f002605742a2880901161f12009c81b04be11f412280470b2a174c3f680a7050a0bfc310843b1cb614540f4844b04be11f417285f7003e1da4230811b00ba092407b80bf002601a414c8282817f0b1c088405d850a396c053801f062a0abc02e8557017e03dc088c299050102fe12f847d06320c54097405d8a2a00740f184e71705011e12f847d048a0bfc053828505ca17dc00f80470ed2118408d8319062a044412882ab055e0aa436a86d90cc219d40948131017e1cdc5d7861901a216e40d9813b00ba146422186d70e19029e00f812501660bfc02d815d03fe16543bf881b014e1fb2092c285008e02cc311805b087612245cc8e5b024a1474292825f0ed21ffc40486490f4502ce41b8047056a097a045c25f08f20c5418b80b2803f127c24e8047050a0b9409b821f102a007c386805705361f7200fc49f050a12741728137008e087c40a82630ed214b4268852b099a1ea4401808b003e038407587dd053e094a10fc28504c61da412f846106260c5c3158837043e0ae40f4870d08761474311839d0a7e1adc6b282968573127c142849d05ca04dc408805705361f62142c25f04d618b4418426b808e20aa131c80904be0f4c10fc04704be20ac3ff862d10620b94238852b1ac100b6237802d0c11011e023821f04c620ec2f9876904be118408d8319062e0a943aa826b0f621944142865e84d71da412f846102360c6418b81430f0e09ac3e94263843e097c023876906320c5c3148e6f057219b433482a504c6399c3d681430f0607f43e64285850a1a6a10fc047043e19a441b82b98ed2097c230811b06320c5c2fa847b0871087e3398811008e087c41b428588fa1e1a10fc76903e6097c230811b06260c6418b85f508f61a6c35b87d903b6250428e84710ffe0e741f0874882231da412f846106320c5408882aa814f097c23b8319062a0ae2023c25f0266206c23b8047048a1dfa023c76904be118408d8319062e029c2f985ff05be0af42d786590b1a164c22384750a7e1a6c21c821f0cbe19d4361812901020a743bf88091b3e0a141e987c507a21ffc0a18a75008e355215ec0a702661f943f1876904be118418b83190be6046c23b869b0dc612341ed8736814f1fb405388308167367c05582bc814f16bc2c987690632029c3ec81e90ce6157c05988108447088c64e429b84be1da40f980eb0cc61b3c14d42cf8b62169c00e42cd88de183430482b70a56149406881ff1b92025a146c3f9146100c610d828d00610b2e15185ea857b35d41e742b981f203746cc841c856b18ac415429b86260c6422d8400852f2024142c315062e11e41e4426b88fa21dc0fe42638ea218a43aa413b88de04ea12fc0170e85007e1898319062e007a128c319062a094200fc463073e007c200424986320c54124412f825e366420c42578b2a105a128c21f1a8d08de2ca8236849b159c0594249843e1b5420c42478b7e10a2122c319062a03e420c86d90cea037211cc2e11b79029e174857b1535019e11c80a700cd08e64bd80a511e1087e18b83190d31081623d847d122104e617f82e508e204e2100c201182205ac664420182d205d45f7418199720604679403f807e038a005c00b047104e600581388277002c09d413d801604f20aec00b02b9059e005816683ff002c14241cd801607320f1c00b0489078600582508367002c123418d80160922020c00b008105fe005821e826f002c0f1413580160812092c00b040102a600580a88203002c0f040fd801606ca04bc00b012d035e00580d681a3002c0c640b1801603f202fc00b02fd0176005812480af002c068402d8016017a010c00b00b9007600580568033002c01040138dde1832005c00b0026007417185550a3a008c0808256802707fc005824d026e004c09a80190e8e1df4187830d0202112c058880703a21edc31180a5005a2a9a12bc1ff049b20bc314883484730b9405442358b52088c140423388ce03ac201420780c208e2017c02f19b506ce14b81b282430f6c090403b85e200ea0f8c29d0595050e1718142802b0bec00a41e5857a07920f7c5290e79054e180815283c313dc1ef41d385de09aa0d9c30103c106be0e48564835b) (ReplayFast.packedGroup 6 0x122417f86211ae613bc03f849f03362b3c012831104be09a40f683eb056a009c0b640259bc60b8c187829f004a0acc0ea404d80ee059201bc88d0c562222011c02304d20922011c84510c22234440805d10f5006601b8019004600440888007809a01940038dc700e101360a1810f05c60854122811105fa065c21480551b0e0232008c14305fa08540cb82e3074a018c2798d8f009a04441228ab11bf210a4008808d85122b4c1694023806e050c08b80230117001c045811100e1008e01b83a507d6085405e814300460bf40cb82e30406054c0078ab0806f02d401b806d05a209a400c8112806f0b4407280bb04d2006417180b704220914089825302ca028c0568c75011a132c0ba850918fe043c01b4113816e094c0b782110459030e64180c31809039605d82d104d2006405b821102de0fb464080a304a502ee16882690032082c05b816f017601b41168252817700641688269016e082c05a8253014607f43388687061e02ec05b814f007a07ac0a0811301c902ee13480b705ea11f40b7820b0146056c04080bb066905c60d3817518f102ee05d82a682df0f6c0b4ca010c5a27fa0a2c9c10c5a26fa0a0c62b0c5a289208cc33106fd044e2a08a22820b263c315898a81df05f433f8224816f02dc4c540278bee0b8c0e481bf004e396c30582d3028a05041e540278bee07240df80ef004d040e23c8e3481df090430540e5940e18a450240c585e2089205bc62d131901fe05b875b1cc5008e01180e50a3a1c4a01ec50702ca04141234037868a13a4214402f850a18ac13c40259bc6075c2a6401985c608a400c8269004a0b8c1528311058204cc14b83eb016e0a1c01785b109d613b4214810d023100be217818d087e03142b68605055100661718025045604cc1528311057e02dc00c81ad005e059401b850306060a5c1f5803d023100de2f880ef02f601d4375402f85c600941528311057e00640d6822b07da031c0b28119021a0b7c2f8871b02f5006601282e3054a02d409980b706220b1416182c1057e08ac0b48165003207bc0178505051e0b3c56e82630402098407f8119075a1722017c10302f5006614b83eb08e60464086811300ea01cc72e8019005e141410082cf00fe0e3c28d808305e6336a017c5ef005e00dc16e810282d302d41f680c7055d04660b884ff030e05ba01bc0370be104264ea862913ad03fe1ed8091940218a4501404d8bf60a6c0f2402582660b8c04880b7061e0a1c0128503031a0134062c60b050617aa026c43f0ada1814385828e804b04cc05b828704d20fac05a842f0bee013428585eb094e13ac2bd8429004a396c0e78309021a01dc07f8d5906be181a012c43d0876009201bc37b006e0e0a048c133016e024406283eb07da07bc18182810a060a942f740c5826602441f980b5016e0b8c184830f00ee059406281ef04d60a042f785eb026a13ac214810d021206040158d6a818b0fcc14b80c5007a060400081c9037e071c265835f05a605a428181ab095e146c11f843f081604640fb80ff1ab106ae16781350bd505a602682710bd6038c0048d58807b0d340868113007a0dc416f40c587e605b42f881c9037e040c12585810a3600ac21f8408812304cc05b82d103de02441f6830f018a07240e3810309960a3c1b68373059e193c388843b0775040e2f782cb0be1031603b816506120c3c04883ed07a204cc05b82d103de0ec405a820b05c6040c036837906de0434089807500e617bc63980c50b620a6c1fd8e5d084a0b1c23a81d90102035432b81aa82070fb40e881850a0a0a3c1b682cf0bf6193c38885eb0876155c16981cb038609ca048c133016e0b440f780b5061e05a400081c9037e071c0d7838d04aa29d4197833100560b3c0818add012105a603b816502d2060408682df0a0a0b3c10042df809a0b7a0b4c07702ca02d4033816919110b4605a83eb052e0aba100c37115ad06061688201030105de31489f0817705d405d404d8b6201320b4c16902ee060c65c416999ba05a46804037806e0cea0b6ccdb02da060c0b48cfe82db346c0b68cf084830904169430396f207bc09a42f39a3205a467e42eb8cb6283a143c42f0bde31cc2d882cf00d206340cd828680e308540cb82e31c7201c216fc3b7085105f623e817d03f905be0b78bf885a308045fd42cb89aa0b3a155c2cf0bdd09f61f08972837b2b742bd82d10b620b2a08fc46f04f9024615581bd0852109c08f8347068a031414d80910662113216ec38f083d0b4603481da857b0f8445e417f88e205fa15cc09702cd0a062d88280818f0f6c06389c8823f047c22b40c5818a023c00c42b591020f4c43d41d78336075a049c5f9032e024a0b8cc0f19e205c468342af80ce324a155c43d0d5d0aa628d801c853714bc294801c818b031400c429787b60f844ee407f80fe06f41c782ce851f140c282801c850b0f6c1f089e08507169c034428187e604d416783330f2d0316062838c84c70fe42ae4039820a00e2081c10304c509e61ed83e113bd099e147826684d70fcc23681f684c703fc00c425f911618b44444253924218b448f4251924618a44904249911a18a4445424585f6121a0aec211015d004e442804904d2004c0a1829f0532233c4dc89e91226268c4fc82f105ae1212009c885009209a40ae8012808307fc3e78040843f)))) (q (q (ReplayFast.packedGroup 6 0x25a4006826d12f9018e03488ff02a61c3c031422d852a0874174800f0b0a2d3a004c28b05ea00220ccc53f0782095c30f419588ba0652083c21b05160bc4083413788b6079205cc2d7017100561708014824b1dbc09b4001800204920b3c2bb02cd03d611380f4811f023c0cc4137858e04da115c2e50016068c30785250a060aaa111c21b1161051e23e8146844310cc119421f851622c2101c291027e084c29841f584362d0c06e419d88c21174447415b91420da20abc44d1ad502ee10d82ef017503f6109884080eb01d402a4061843a055c5be80fd145a06740ad404d9282110c21d811503b615ec2fb85eb0be201846f38623008614dc2578517009a172a08cc12f0e5901f65d3807c807316d401c401185fa016c31085470a8a10ec008407587a2015c03a8118838719b4337825d0c7a088a037c47700dd0706182809703ea24920dec2030031056e10e815b0002093a061c2ad018618420d6c3d11b46015a0cbc6610d7e20f40e0867b10a904e61ed87f4823f270431489c281eb004c00680231226047c4a780f51109047e0068023009227a414f82e1022a183c10f851d03be233c1058885035a253a011c023001a065c0038139023e092407a817a8273070c1c8845d037a04e40ed851d04420574428422181ea07de324888083870a7c72981df0a7e082c00380bd037a02bc44041bd907a03d444f4197801a211400388e3112a02b60908906804702b4011800c82e301b40b8417782ee27ca0b2c19713e504e601b8141014600bc10786da8047008c00381390cbe35140fe887a827322f4230819a8047001c23e813900460924060817b0cda198473381aa80470b840f781f7022a183c0c8820f0046053209cc4890272047e099800705ea11f412f80e51ca603040518191041e1a22056c00d023e001c0b2800702660454056862911ce226442481211215047e003811f02cb210c46f888f024223f208fc14f091204e412940ef88c2116c44840ab81562202034c46108b6232200dc095108900364b0800d0036059408f88a908c203bc478801305f2040c0ed842f10c2149c0348225031e03e44b440ef9152118408f88f31322076c08a842f037a149c4ba8983031e0194432896b01f203ba0b2c5ff0205044e08981c280d301a413e411f91e222a4430806708c2263c49581650d51006e006811f003623c44308013011625a422f82f101f2088200dc00d023e0a8c00d898c84470efc11e420785e203e4112411f801a0bfc058c21700a101a608a898c803715ec4a081a703b610bc21d82bf0a4e01a405885e909ce1872006c8f1016e047c082898b05fe0b840b3829f03be02742fb897d130200ec4b4821d040e006c2de85b9042e09ec006420781ee081a08fc47d023e088c08288a9091204e40038973022612343728661065624aa111c46108b62292110c1e30449081e23e886112fa03ec4bd845b025a19ac01442038d8a399a100c3e1133507fe4d78629135907de2388941006d07be1348115028107b610781ac83cb0f8c24641cf907e073c6d140238a3a008a06dc2e701b506660cc838c83c70f6c4bd41e187b6267a0e9c3db118906ce34e848c818f031c19541ad8322008a06dc2a30b0206b436f85f10bd6088406d41a580521b0412d419f823a0bc42f980dd0cda198431b81a50381041e07c82650d29002610d815101ba03e4132400580120014083417f89521c542c841678886112c0d98642802b0a4c10e84c70a1237b42748014824f119c10e8491049e03842af8126805b00b416685250a5615cc04b81fe805b1a0c166802d0b06151c0ff40a98152149429582b903c215d414640a988e2171c341817f0b0a151c0b3401d860a068c0e980a9056e078c04b819f0039078e2b68d9483a7129c2a381d281a3149429580d0836706cc31041d78906366434a418f8af60a7410340e9831e03a471141d58b1a16bc14e80d70bd5063632c85af0b1a0a7421d83af0319033e04b8e60807b19642d7858d053a111421d85470a8a00f400e8577019e1822034c43d0a4e01a430281e30ab90746117832a83970fc412641c9842601165238044838f03dc11a41c384fa216a0dfc9ab0c5626ba0a6c14d11b903ee03388608117163403e808b01f506ee46c862d11b506be2cf83368357237431488da832b0f4c0ca41a785ce17e42bd81db085e149c0dd418b8316306a0cdc87b1a62250a0cbc62b13dd061e09f868a8303084c022414f829e248a0bdcd7912b905064ae862b12b103360a080cc80bb18fc02e41659bbe34c20b1c61519c10176052805c82c3014c4a4415b860236f20a9c3d3120d053e315891e829b18ac46c41418c5618a4510411387c22182087c6c50031040e4c78629131900c64a58031126d03964ad862d12b103360a08a22818f0f4c38740bd88fa058a05dc11b0cce34c2056c897121223940908846811b10dc33984a0811713cc51d4071907a0cac428406587c22232031c8e306562252012c477004901761e9810280af031c0664055852e0ad2026c2fb0471004e0038012807b16a4111402588b60532011c2db02c10066230848c80230ba402b860c801f0ba42c2860a800f0b8c00c821505fa0c440888245054a003c0038010801f0bf410a819701162ac4002800f00e1006600c8023007a013401b40238032008c00c82e30266) (q (ReplayFast.packedGroup 6 0x16b401a8028805b1b8c37286e71a8a198432b86a9005a228c07e80d3116d00f623b81bc8067032c733823e805b34c40f9894c803b11dc0f2401987e208242464009853a017c2f74005805a006400e82e30026007c1058215000a19cc134808d00aa063423b8227046608bc0a980af00622792002c01d00320b8c00f8215002600b411382a5007a08cc00c82ff042a2aec152802d000a23c447d828b02a202d40338c76800b00641528215005a04cc00980b500ce00141ed81e3001226d2002c20b08ee089c01989690516041c07c881902d605e46338c6d19160014071403388c205f2015c5af0cb2163412185eb0096139c0158033026900f601e88db112a22a40e9845f02f900f600c80670cb2111c2c6853f0416004c23b82d7007a248404a8907046a02cc078890f010223fc29e804b048500f600c85af0b1a089c01e817f0bd500f632c84470b5e163410582430bd6012c27381350afa1464285802b03b2020401e83d1039e0a5a015c43b088a00ac01f8408807b026c059898c803b006402d82e50ce600b4099822700e200f400e808d00aa0fac0918cdb00de018c03c813f113d01e6113809700620742038c01900b60b9410b801e80b700641528133009211dc01682ff00e201e403f805b048e225202dc45f00b602ec05f81d3040e22c202dc2a501a2016c2ca80d5017e030c45840d581b224da068c54501ae07142f540c380b6165406c40bf8ca2197c6a280dd136a02f61ed80a502e501fe03c858d03aa151405d807f112a08d448740bb929608d444f407f8b1a14fc22f847700fe23140e980a5034a22d424686e30486351414781c7025901fe23b823513ea0f6c0de407992b6248446d8a0108c2399c1ed865f0062351450780dd03aa2702038c0190266012401680710be6117c16c807900fe23ec44a88e3017623c203fc2d908be019c03f88a91256078c4b486db0436067a03fc45f0be601fc13a817c80ff07f433682f5023a0464111864480f3163412184e7042e057c51d812a80e3256c49088db02322632020c85f001221ba018c47703b900b600c802d05c6211409988850d7e20f400f821510c20024438858d0cb20634440853f0876111c4458d9f017a08d4336887b1106198409482430102012c1398d84805b00b4440801904b22144099888508ee20f4018800b018e21ea018c83d0d7e00b442882d5108a0064099888508ee222c2f98235110601044388c3f04360bc406e80310dc219b438c8197054a06a4301855f046208dc2f5404183aa0062016c845003204cc442883d005a0b94339888304da0164438855f153500b64308845003204cc442885103220bd416a888b0be600c40168870806304740fa402d90c22144422858d110214fc1068148803300b400c826904fe00c40a18215022e0102035c59b1a7601ac061404187d60154689818b1a6500c6018802d002611dc00c82690082211444a88fb033a06b410d80711202043c065407188ee166c47881b304cd0106018802d003209a4009804100e226fc004898a80e3089c079896913620574119404180e209040048872806300b40188299028500c60188845003200b413f82690082247a02ecc950306321a018c031005a0064134805d131623640ae89ee80bb00c400c802d04fe09a4020c05507d602d40338c950bba0a646434031805a0064009847704d2218443d8195110100b60188895003200b4018804111b222c407988cf118a04f47298b5f08e214fc338805d1179010603c8031005a00640e9804107d622f404c8d7b18b901e60188895016a00c4016801900ce01e429f862300b610ec72d80d100aa0fac6494079913e231405f88a8806300b401888e31cce19843728461008700a44834031805a006423e8043006227fc4ac807f137d00c623e8079012e04f42378471006201540de407981e6055403c409793f226e44a7807f825e2d7a03cc47d01e606f449b404380fe1184016801905ca089c020809900aa0fac021815b0252199432b8299048a3144105812300f20352021c3eb00aa36841138043012e06f44a74097839606f44a540439b420bfc0b382e50bf211bc0f48e5b0b0615cc02181b9012e016c092826f04fe048c0b6404185ca183c2958525008101fe09d802d0032089c03f813100de0484123c8e3012a06f203fc2ff027a394c237807f19ae14543864121848e27fc4ac81211315091e0798969023224da0d6c3e111fd04ee00c82e5042e0912016c83d108a00641728227024600b4442813d08e201541f58cdb027e2142016c2e5027600b402a860f0a5614940d6804185320104122402d827611f401681ad911201c60798870805b118438781f300e2220c016887a82772184230847d016e19b46a286610dc607cc094808100e2220c43d813b088e06b424640b79b3e220200cc24704be094c009847d02de02dc0a18299028a06ec00c80dc816f097c0b7825308fa02dc0fe81bb003335143718018848f06ec072825304be11f40b781bc8483215c0798862847f07cc49f40bb832202ea0d9c1b30d21033e18280c90cee27f416484d7019d031e23080c683a3118423b89b702a6252c0e889e4847b26fc31589c28173238c47d890f027e086c14580b8847326ac31689ac846b15a402c4233915222b445880091129054e48788ff11ee054c0ee422f91e2) (ReplayFast.packedGroup 6 0xfc401e80dd07a20f8408f817700c2049c53b808303f1001600480010492000c07a800d023206aa000c00104a60bfc004813300920014001800b008e022c00680b500ce2aec47d815118f5002e44a88e3003600f2002c845000300240058001008e000c006801303fa19bc34786710d0e028c17f80510416022c0038049002a0f6c00289b4802b000c00580090002011c006801301460bfc028820b08fa056404d8081003a02d400a401d876205f200ac2ff008e022c55d82a1059203242c082770be216ac1e381708027000c00580090002011c006800705fe01441058047011601244388c3f01ba19c433786870d1e02ac05340018016001c024847d05fe0024170800304be0a7c0888311001a082c0fe80a30ce219bc343868f000a051400a821d016a05bc0ac806d0fee00041a1400b85fe0024005813300a2012400e8013019e01f41d8802500560f6c13a81d3017e2802015c47d0919009637186e51a8a198406e88b11cce24da00fc2750232074a00ec00b05fe0024099804900a211f408e86bf0026033c03e8019111622044418871187e0fc40e180dc803321c461f80c48027002c17f80b10011002e17f800905c2097c072829f062206ec105816f0ade02940b440098012000c47b40098006006417280090026002c1348201000602340be82290019004e00181bf003a0064005826907d60b9417f81670126050c10a80090026045c122800303c226ac03589948017002c0048003115a078423e81bc803b002400c8003001a0074134899b07c211740be401d8012000c00681fd0cda19840058e671159006600181ff04720064171801d042a007a00ec00303fe08e400c8009001a084423e82f5014604cc02481fd0ce21a1c337868f000a00740f083350b1a14fc0f5816b02ea026c04080b50cb2112c2c6853f0b5e0b8c17f85f9054a03a416985eb005635dc636401d8006265200cc00b0012000c0ff82390266012445681e10079002e00189328013000c435400581f2029a001c005003200c40a682a50286227c018801d000a053444a82e5044e00641528143024600fc09f8003057a1a2a001c01d05ca11c4306855f0c1e14742928005006205340d1800b0722006409f8227054a050c09182fd092e082c339803f006617d417c8003119e16c42f78ce509ce058a001c767000a04fc0a680030a063324004821e800723241f8847d023a001409f82d508b622d41f18137004a089437186e5005a03b4073804f0d3619f405280a1000606dc0c983888067001446e8031803a0b9400c82fd007e00c41528673092e050c1058041008a238c019865f1a8a00140b0895c808b00fc01882a50286007433980410066198c34686650d020b5c042804501d604fc0c081b50a3a0ac41d3870c808b00fc01882a50286007433982e50082089c09189e507c2061a020c01d0ce60a9401f82e5000a002c238860d0abe01044a581f300b2197c330894f1a8a1b9411585b10bde13ac21480f711c611f40d881371275010600e82e50c1e147401f8085008a399a018c01d05ca00fc002803102ca032c32f8d45008205040098143053208f406e814e8083032c331868d0cca1a0404382d7042604fc0c081b50a3a0ac472d870d08de157c101823b01d62832018c0050c1e09a428e8141010a07247334019807e00740028019029a19cc464845b00620af4454817d112900c600e800500320534152803f05ca09a430781a30a4a00c4454889503fa19c4343889f01460bdc16a820f0322022410c821b1162079c17d805f167100c600288dc803300fc00e80050236118402086730096016c03180eb03e6197c33186610d9e1b9403285f508f600c447188ff0032004a018c1f30cbe351423081fd022600c4495406583e61984372846100ca06b4473800709a61232032c1f30cbe351423081fd022624b4018c0310025018e002820512fa2794065865f1a8a0304487405b80b602b4478405b9cce197c6a281fd00b603ec354405b800a263a025c01d008219cc15282e504d2002c30781a308e21494306855f0096252c02c894f059e17bc10b807709d60c4421482ed01ee051c05c404b803a0b94238860d0abe183c28e80410ce60a9401f81ed1cce198c33086cf0dca25f402c804b044204da025c96f04562602020c03f003a0b94002810500820594065865f1a8a07f40a74041800a183c134851d03da050201fc01d000a00dc15282e5044e00fc0a188510246010402a81868083001401b801d05ca211441e8673110607cc32f8d45054a002c30784710c1a157c02c8885045616c42f785e509d607c421480f7028e06c41788874807f001400e8037108a20f4339888303e6198437286630d9e197c07586bf023a194c01f804110f621440098031003217d40324041907a00fc00e826910a100fe01f80050ca6010443d80c71101010600e8005006e0b94238860d0abe06844228673054a089c0918041110a08ac1f68057027e336a020c059008100fe0d08005003a00dc10b8684803b001400e81aa806b047c5af8090803b001412480cd054a00740a1817b04a202f4048401d800a094423e84610492033408180c10cda351433086e301961444733812903e605dc070817b01020bac009801d02120cb45cb815707ea0fdc05a852905360a3c04785ef039a13d41c0402988ba))) (q (ReplayFast.packedGroup 4 0x2d41f58cdb00ce0172007c0090002001c0028895108a238c73386610dca02740778042800f0bfc14f81a702660132002c00100120bfc0b382e1000a004c0088111000e005400c80a900aa09fc14f81df05fe059c1708e53015207040fd800e8033025c46740158012000404e801507b627fc4da803b13e900560048001013a11f403480250919004e002800100120274001800d002609a4250805502f9004e0028003001a002407a8001013a007c005c06902f90016000800504d20154004800500060a7c0a1800d0d7e11f424686e31a8a02da002c00100120a7c0ef82ff02ce0b84002827f0016221472980a9038207ec02a800f87d6003c268816c80170024170800105fe059c0028011000e09fc14f81df013a104c5cc88eb0382188c222843b004213dc27a800b00ae01d40a58185021a01cc06f8101013e222444181d710e1002e20986bf0031001e116821d0311001600480010d7e11f414f81df04160bfc04e800301ea003405b866f1a8a214444188810c7a1b8c1f8814903321232000c00104a200240028001019a092400380db0762000c023800d01fe05f2002c00900020924066817b000a042c17581ab06fa197c6a2800b009200e401a400b8012000412480cd02f6001408582eb05fa06ac1be865f1a8a021416d82a105c2) (q (ReplayFast.packedGroup 3 0x351433086b90016237402988c480170264733819b129611a46bd807b0741000e004800f0002001c4a08459022a076c23e8005013a000c07a8023001a07f4337863d001609ec293818f02fa0f844f989e513620fc407c859f0835003e0048007001e000441e8111022a076c43d851d03ee2142007c0090002001c00281db013a000c07a8023001a0bd4005827b0a4e063c446888310e230fc0d7400b85420132003c0050012000404e8003006e0a7c003814103de050c017800b0019001e00280370272001401b814d042615bc05287f5000b000400482ff02ce0a7c0ef8007000a2114007827b028609a40138acf035a) (ReplayFast.packedGroup 2 0x6000400b4003910e00060008009000a0454001800703b6147444a88ff010e00a44834005800600140a74007908a000e0008009000e045402a80010012001c0ed8115001e000c088857b000a14744a08459013a11f424686e30dca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22746 : (runProg 6 (evenMask 217) (s22746,get4 s22746 0) p22746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h96 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22746 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4608 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1193,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1193,Z1193⟩,⟨(R Z2158 u44 44),Z6818,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u64 Z3169 64)⟩,⟨⟨Z247,(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),Z247,Z247⟩,⟨Z1409,Z6084,Z1409,Z1409⟩,⟨(R u45 Z2394 45),Z7110,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3531⟩,⟨⟨(R u76 Z546 76),(R Z5282 u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1590 93),Z6412,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2649 u56 56),(R (R Z7612 u44 44) u108 108),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3818⟩,⟨⟨(R u20 Z1003 20),(R (R Z5573 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1868 u108 108),Z6578,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2988,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),(R (R Z5869 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R (R Z6864 u44 44) u108 108),Z2232,Z2232⟩,(R Z3260 u128 128)⟩,⟨⟨Z302,(R Z5099 u78 78),Z302,Z302⟩,⟨(R u96 Z1452 96),Z6138,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2508 113),Z7216,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2755 u56 56),(R (R Z7713 u44 44) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3881⟩,⟨⟨Z1095,(R (R Z5634 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1947,(R (R Z6632 u44 44) u108 108),Z1947,Z1947⟩,Z3023,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4767 u72 72) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1342,Z5992,Z1342,Z1342⟩,⟨(R u109 Z2316 109),Z6956,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3337⟩,⟨⟨Z359,(R Z5163 u78 78),Z359,Z359⟩,⟨(R u93 Z1490 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),(R (R Z7505 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3680⟩,⟨⟨Z926,(R Z5476 u112 112),Z926,Z926⟩,⟨Z1788,Z6488,Z1788,Z1788⟩,Z2807,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z1124,(R (R Z5703 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1983,Z6676,Z1983,Z1983⟩,Z3046,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1374,Z6050,Z1374,Z1374⟩,⟨(R u45 Z2333 45),Z7014,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩,⟨⟨Z459,(R (R Z5217 u79 79) u112 112),Z459,Z459⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6356,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2587 49),(R (R Z7548 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3756⟩,⟨⟨(R Z985 u84 84),(R (R Z5517 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,Z6536,Z1831,Z1831⟩,Z2947,(R Z4142 u78 78)⟩,⟨⟨Z1158,(R Z5795 u103 103),Z1158,Z1158⟩,⟨Z2045,Z6740,Z2045,Z2045⟩,Z3082,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1200,Z5840,Z1200,Z1200⟩,⟨(R Z2184 u108 108),Z6824,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3205 u128 128)⟩,⟨⟨Z263,(R (R (R Z4898 u56 56) u72 72) u120 120),Z263,Z263⟩,⟨Z1413,Z6102,Z1413,Z1413⟩,⟨(R u109 Z2420 109),(R (R Z7121 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3542⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5290 u79 79) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6420,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R Z2676 u84 84) u120 120),Z7637,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3830⟩,⟨⟨(R u20 Z1007 20),(R Z5579 u112 112),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1894,Z6588,Z1894,Z1894⟩,Z2993,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4709 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1310,Z5956,Z1310,Z1310⟩,⟨(R Z2239 u108 108),Z6889,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 Z3267 64)⟩,⟨⟨Z314,(R (R (R Z5111 u56 56) u78 78) u120 120),Z314,Z314⟩,⟨(R u29 Z1472 29),Z6148,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2512 113),Z7318,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3642⟩,⟨⟨(R Z695 u16 16),(R Z5426 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1735,Z6456,Z1735,Z1735⟩,⟨Z2770,Z7742,Z2770,Z2770⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨Z1105,(R Z5646 u112 112),Z1105,Z1105⟩,⟨Z1957,(R (R Z6640 u44 44) u108 108),Z1957,Z1957⟩,Z3029,Z4359⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4783 u72 72) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1348,(R (R Z6002 u44 44) u108 108),Z1348,Z1348⟩,⟨(R u109 Z2320 109),(R (R Z6964 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩,⟨⟨Z366,(R (R (R Z5174 u56 56) u78 78) u120 120),Z366,Z366⟩,⟨(R u93 Z1494 93),Z6238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3690⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5484 u56 56) u103 103) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1813 u103 103),Z6500,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2834 u103 103) u120 120),(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨Z1134,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1134,Z1134⟩,⟨Z1998,Z6696,Z1998,Z1998⟩,Z3050,Z4410⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4833 u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1383,Z6057,Z1383,Z1383⟩,⟨(R u45 Z2338 45),Z7082,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3458⟩,⟨⟨Z476,(R Z5225 u79 79),Z476,Z476⟩,⟨(R u93 Z1533 93),Z6368,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2603 113),Z7570,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩,⟨⟨(R u20 Z991 20),(R (R Z5528 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1847,(R (R Z6544 u44 44) u108 108),Z1847,Z1847⟩,Z2965,(R (R (R Z4175 u56 56) u78 78) u120 120)⟩,⟨⟨Z1170,(R (R Z5803 u56 56) u120 120),Z1170,Z1170⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6793,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z3100 u128 128),(R Z4496 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4659 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1207 20),(R (R Z5849 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z2188 u108 108),(R (R Z6832 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3209⟩,⟨⟨Z292,(R (R Z5066 u78 78) u79 79),Z292,Z292⟩,⟨(R u20 Z1428 20),Z6120,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u49 Z2491 49),Z7129,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3578⟩,⟨⟨(R u76 Z599 76),(R Z5297 u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6428,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2681,Z7641,Z2681,Z2681⟩,Z3856⟩,⟨⟨(R u29 Z1044 29),Z5586,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6596,Z1924,Z1924⟩,Z2997,Z4322⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4715 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,Z5974,Z1323,Z1323⟩,⟨(R u45 Z2299 45),Z6899,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3318⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z5134 u56 56) u78 78) u120 120),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1477 29),Z6158,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2516 113),Z7345,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩,⟨⟨(R Z748 u16 16),(R Z5438 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1751,(R (R Z6466 u44 44) u108 108),Z1751,Z1751⟩,⟨Z2780,Z7770,Z2780,Z2780⟩,(R Z3996 u72 72)⟩,⟨⟨Z1113,(R (R Z5676 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1969,(R (R Z6648 u44 44) u108 108),Z1969,Z1969⟩,Z3033,Z4367⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1356,Z6012,Z1356,Z1356⟩,⟨(R u109 Z2324 109),Z6984,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3385⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1498 93),Z6252,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3715⟩,⟨⟨(R u20 Z941 20),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1818,(R (R Z6508 u44 44) u108 108),Z1818,Z1818⟩,(R (R Z2838 u103 103) u120 120),(R Z4043 u72 72)⟩,⟨⟨Z1140,(R (R (R Z5779 u56 56) u112 112) u120 120),Z1140,Z1140⟩,⟨Z2030,Z6719,Z2030,Z2030⟩,Z3054,Z4418⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4845 u56 56) u72 72) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1394,Z6066,Z1394,Z1394⟩,⟨(R u109 Z2363 109),Z7089,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3464⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5231 u56 56) u79 79) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1565 29),Z6382,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),Z7580,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3793⟩,⟨⟨(R u20 Z995 20),(R Z5554 u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1854,Z6554,Z1854,Z1854⟩,Z2976,(R Z4198 u79 79)⟩,⟨⟨Z1175,(R (R Z5812 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u45 Z2084 45),Z6800,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3104 u108 108) u128 128),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4676 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R (R Z5859 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z2211 u44 44),(R (R Z6849 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3254⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5072 u78 78) u79 79),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u96 (R u76 Z1445 76) 96),Z6128,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u49 Z2501 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3594⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5304 u79 79) u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3874⟩,⟨⟨(R u93 Z1076 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6614,Z1940,Z1940⟩,Z3006,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4720 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1330,Z5984,Z1330,Z1330⟩,⟨(R u45 Z2312 45),Z6947,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3326⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5158 u78 78),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1486 93),Z6186,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5464,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z6474,Z1762,Z1762⟩,⟨(R Z2784 u120 120),(R (R Z7800 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1118,(R (R Z5694 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1974,Z6664,Z1974,Z1974⟩,Z3038,Z4388⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4816 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,Z6020,Z1362,Z1362⟩,⟨Z2329,Z6988,Z2329,Z2329⟩,Z3399⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),(R (R Z6268 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2575,Z7536,Z2575,Z2575⟩,Z3724⟩,⟨⟨Z980,(R (R Z5503 u56 56) u120 120),Z980,Z980⟩,⟨Z1824,Z6518,Z1824,Z1824⟩,(R u113 Z2933 113),(R Z4130 u78 78)⟩,⟨⟨Z1146,Z5786,Z1146,Z1146⟩,⟨Z2037,Z6734,Z2037,Z2037⟩,(R u64 Z3063 64),(R (R Z4455 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1404,(R (R Z6076 u44 44) u108 108),Z1404,Z1404⟩,⟨(R u45 Z2384 45),Z7099,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3506⟩,⟨⟨Z531,(R (R Z5253 u79 79) u112 112),Z531,Z531⟩,⟨(R u29 Z1569 29),Z6404,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2617 113),Z7585,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3811⟩,⟨⟨(R u20 Z999 20),(R (R Z5561 u103 103) u112 112),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1863,Z6570,Z1863,Z1863⟩,Z2984,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z1180,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1180,Z1180⟩,⟨(R u109 Z2121 109),Z6810,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4576 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4611,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1195,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1195,Z1195⟩,⟨(R Z2159 u44 44),Z6821,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3183⟩,⟨⟨Z255,(R (R (R Z4885 u56 56) u72 72) u120 120),Z255,Z255⟩,⟨Z1410,Z6086,Z1410,Z1410⟩,⟨(R u45 Z2395 45),(R (R Z7111 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3533⟩,⟨⟨(R u76 Z547 76),(R (R Z5286 u79 79) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1592 93),Z6414,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2662,(R (R Z7613 u44 44) u108 108),Z2662,Z2662⟩,Z3821⟩,⟨⟨(R u20 Z1004 20),Z5576,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1869 u108 108),Z6579,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2989,(R Z4247 u79 79)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4695 u56 56) u112 112) u120 120),Z35,Z35⟩,⟨(R u93 Z1293 93),(R (R Z5870 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u108 108),(R (R Z6866 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3261 u128 128)⟩,⟨⟨Z308,(R Z5101 u78 78),Z308,Z308⟩,⟨(R u76 Z1455 76),(R (R Z6142 u44 44) u108 108),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u113 Z2509 113),Z7235,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5309 u56 56) u79 79) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1723,Z6450,Z1723,Z1723⟩,⟨(R Z2757 u56 56),(R (R Z7715 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3888⟩,⟨⟨Z1096,(R (R Z5639 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1948,(R (R Z6634 u44 44) u108 108),Z1948,Z1948⟩,Z3025,(R (R Z4355 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4775 u72 72) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1343,Z5994,Z1343,Z1343⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3351⟩,⟨⟨Z360,(R (R (R Z5167 u78 78) u103 103) u112 112),Z360,Z360⟩,⟨(R u93 Z1491 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),Z7506,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3682⟩,⟨⟨Z927,(R (R Z5477 u56 56) u120 120),Z927,Z927⟩,⟨Z1789,Z6494,Z1789,Z1789⟩,(R Z2810 u56 56),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z1125,(R (R Z5704 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1984,Z6680,Z1984,Z1984⟩,Z3047,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4823 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,Z6052,Z1380,Z1380⟩,⟨(R u45 Z2334 45),(R (R Z7019 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3454⟩,⟨⟨Z465,(R (R (R Z5218 u56 56) u79 79) u120 120),Z465,Z465⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6358,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2589 49),(R (R Z7549 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3758⟩,⟨⟨(R Z986 u84 84),(R Z5524 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1834,Z6538,Z1834,Z1834⟩,Z2952,(R Z4156 u78 78)⟩,⟨⟨Z1164,(R Z5797 u112 112),Z1164,Z1164⟩,⟨Z2048,(R (R Z6741 u44 44) u108 108),Z2048,Z2048⟩,Z3087,(R Z4483 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,(R (R (R Z5843 u56 56) u112 112) u120 120),Z1201,Z1201⟩,⟨(R Z2185 u108 108),Z6825,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z267,(R (R (R Z4899 u56 56) u72 72) u120 120),Z267,Z267⟩,⟨(R u20 Z1415 20),Z6106,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z7122,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3564⟩,⟨⟨(R u76 Z593 76),(R (R Z5291 u79 79) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z6422 u44 44) u108 108),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7638,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3847⟩,⟨⟨(R u20 Z1008 20),(R (R Z5581 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z1905 109),Z6590,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2994,Z4314⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4711 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1315,Z5958,Z1315,Z1315⟩,⟨(R Z2240 u108 108),Z6893,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u64 Z3270 64)⟩,⟨⟨Z320,(R (R Z5122 u78 78) u112 112),Z320,Z320⟩,⟨(R u29 Z1473 29),Z6150,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),Z7320,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3644⟩,⟨⟨(R Z745 u16 16),(R (R Z5427 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1736,Z6458,Z1736,Z1736⟩,⟨Z2777,(R (R Z7749 u44 44) u108 108),Z2777,Z2777⟩,(R Z3990 u72 72)⟩,⟨⟨Z1107,(R (R Z5647 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1962,(R (R Z6642 u44 44) u108 108),Z1962,Z1962⟩,Z3030,Z4362⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4799 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,(R (R Z6004 u44 44) u108 108),Z1353,Z1353⟩,⟨(R u109 Z2321 109),Z6971,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨Z369,(R Z5176 u78 78),Z369,Z369⟩,⟨(R u93 Z1495 93),Z6242,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),Z7516,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩,⟨⟨(R Z932 u84 84),(R (R Z5490 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1814 u103 103),Z6502,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2835 u120 120),(R (R (R Z4036 u56 56) u72 72) u120 120)⟩,⟨⟨Z1135,(R Z5767 u103 103),Z1135,Z1135⟩,⟨Z2001,Z6704,Z2001,Z2001⟩,Z3051,Z4414⟩⟩,⟨⟨⟨Z139,(R (R (R Z4834 u56 56) u72 72) u120 120),Z139,Z139⟩,⟨Z1386,Z6058,Z1386,Z1386⟩,⟨(R u45 Z2339 45),Z7083,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3460⟩,⟨⟨Z478,(R (R Z5227 u79 79) u103 103),Z478,Z478⟩,⟨(R u93 Z1535 93),(R (R Z6374 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2604 113),Z7572,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3763⟩,⟨⟨(R u20 Z992 20),Z5531,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1848,Z6546,Z1848,Z1848⟩,Z2970,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨Z1171,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1171,Z1171⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z6794,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,(R (R Z3101 u108 108) u128 128),(R (R Z4498 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4660 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1213 20),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2189,Z6833,Z2189,Z2189⟩,Z3211⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z5068 u78 78) u79 79) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u96 Z1440 96),Z6122,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u49 Z2492 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6430,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7660 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3861⟩,⟨⟨(R u29 Z1051 29),(R Z5593 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1925,(R (R Z6602 u44 44) u108 108),Z1925,Z1925⟩,Z2998,Z4334⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4716 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1327,Z5978,Z1327,Z1327⟩,⟨(R u45 Z2302 45),Z6903,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3319⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5148 u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),Z6162,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2517 113),Z7489,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5439 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R (R Z6468 u44 44) u108 108),Z1755,Z1755⟩,⟨(R Z2781 u120 120),(R (R Z7797 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1114,(R (R Z5682 u103 103) u112 112),Z1114,Z1114⟩,⟨Z1971,Z6656,Z1971,Z1971⟩,Z3034,Z4370⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4810 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1357,Z6014,Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R (R Z6985 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3392⟩,⟨⟨(R Z378 u16 16),(R (R Z5184 u78 78) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1499 93),Z6258,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩,⟨⟨(R u20 Z942 20),(R Z5500 u112 112),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1819,Z6510,Z1819,Z1819⟩,(R u49 Z2895 49),(R Z4046 u72 72)⟩,⟨⟨Z1142,(R Z5780 u112 112),Z1142,Z1142⟩,⟨Z2032,Z6720,Z2032,Z2032⟩,(R u64 Z3057 64),Z4419⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4846 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1395,Z6068,Z1395,Z1395⟩,⟨(R (R Z2381 u78 78) u112 112),Z7091,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3465⟩,⟨⟨(R u76 Z501 76),(R Z5234 u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1566 29),Z6386,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3794⟩,⟨⟨(R u20 Z996 20),(R (R Z5555 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1856,Z6556,Z1856,Z1856⟩,Z2978,(R Z4202 u79 79)⟩,⟨⟨Z1177,(R (R Z5813 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u109 Z2110 109),Z6801,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u45 (R u29 Z3115 29) 45),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4679 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5863 u56 56) u112 112) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2212 u44 44),(R (R Z6856 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3256⟩,⟨⟨(R Z298 u78 78),(R Z5093 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 Z1446 96),Z6130,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u49 Z2505 49),Z7167,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3595⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5305 u79 79) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2731,Z7706,Z2731,Z2731⟩,Z3875⟩,⟨⟨(R u93 Z1077 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6618,Z1943,Z1943⟩,Z3009,Z4342⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4731,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1332,Z5986,Z1332,Z1332⟩,⟨(R u109 Z2313 109),Z6948,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3327⟩,⟨⟨Z354,(R (R Z5160 u78 78) u112 112),Z354,Z354⟩,⟨(R u93 Z1487 93),Z6198,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),Z7495,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3674⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z6476,Z1763,Z1763⟩,⟨Z2785,(R (R Z7801 u44 44) u108 108),Z2785,Z2785⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨Z1119,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1119,Z1119⟩,⟨Z1975,Z6666,Z1975,Z1975⟩,Z3042,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4817 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,Z6024,Z1368,Z1368⟩,⟨(R u45 Z2330 45),Z6990,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3422⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1508 29),Z6270,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2576 49),(R (R Z7539 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3733⟩,⟨⟨Z981,(R (R Z5504 u56 56) u120 120),Z981,Z981⟩,⟨Z1825,Z6520,Z1825,Z1825⟩,(R u113 Z2934 113),(R Z4132 u78 78)⟩,⟨⟨Z1148,Z5787,Z1148,Z1148⟩,⟨Z2039,Z6735,Z2039,Z2039⟩,Z3067,(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,Z6078,Z1406,Z1406⟩,⟨(R u45 Z2385 45),(R (R Z7100 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3527⟩,⟨⟨(R Z533 u12 12),(R (R (R Z5254 u56 56) u79 79) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6406,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2628,Z7586,Z2628,Z2628⟩,Z3813⟩,⟨⟨(R u20 Z1000 20),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1865 u108 108),Z6572,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2985,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1181,(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),Z1181,Z1181⟩,⟨(R u109 Z2122 109),(R (R Z6811 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4632 u103 103) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1196,(R Z5835 u103 103),Z1196,Z1196⟩,⟨Z2170,(R (R Z6822 u44 44) u108 108),Z2170,Z2170⟩,Z3201⟩,⟨⟨Z261,(R (R (R Z4890 u56 56) u72 72) u120 120),Z261,Z261⟩,⟨Z1411,Z6094,Z1411,Z1411⟩,⟨(R u45 Z2397 45),Z7112,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3536⟩,⟨⟨(R u76 Z548 76),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1594 93),Z6416,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2668,(R (R Z7615 u44 44) u108 108),Z2668,Z2668⟩,Z3823⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1870 u108 108),Z6580,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2990,(R Z4250 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1304,(R (R Z5871 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2237 u108 108),Z6887,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3263⟩,⟨⟨Z309,(R Z5108 u78 78),Z309,Z309⟩,⟨(R u96 (R u76 Z1458 76) 96),(R (R Z6144 u44 44) u108 108),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u113 Z2510 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩,⟨⟨(R Z693 u16 16),Z5422,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1733,Z6452,Z1733,Z1733⟩,⟨Z2768,(R (R Z7734 u44 44) u108 108),Z2768,Z2768⟩,(R (R Z3958 u56 56) u120 120)⟩,⟨⟨Z1098,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1098,Z1098⟩,⟨Z1950,(R (R Z6636 u44 44) u108 108),Z1950,Z1950⟩,Z3026,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4780 u56 56) u72 72) u79 79) u120 120),Z88,Z88⟩,⟨Z1344,Z5996,Z1344,Z1344⟩,⟨(R u109 Z2318 109),Z6960,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3352⟩,⟨⟨Z363,(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),Z363,Z363⟩,⟨(R u93 Z1492 93),Z6210,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),Z7507,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3684⟩,⟨⟨Z928,Z5478,Z928,Z928⟩,⟨Z1799,Z6496,Z1799,Z1799⟩,Z2828,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z1132,(R Z5753 u103 103),Z1132,Z1132⟩,⟨Z1987,Z6690,Z1987,Z1987⟩,Z3048,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4825 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1381,Z6054,Z1381,Z1381⟩,⟨(R u45 Z2335 45),Z7045,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3455⟩,⟨⟨Z466,(R Z5220 u79 79),Z466,Z466⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6362,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2591 49),(R (R Z7550 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3759⟩,⟨⟨Z988,Z5526,Z988,Z988⟩,⟨Z1837,Z6540,Z1837,Z1837⟩,Z2959,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1167,(R (R Z5798 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z2053 u56 56),Z6742,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3093,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4644 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1202 20),(R (R Z5847 u56 56) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2186 u108 108),Z6826,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z270,(R (R (R Z4900 u56 56) u72 72) u120 120),Z270,Z270⟩,⟨Z1417,Z6114,Z1417,Z1417⟩,⟨(R (R Z2457 u16 16) u44 44),Z7124,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5293 u79 79) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R Z6424 u44 44) u108 108),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R (R Z2679 u84 84) u120 120),Z7639,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3848⟩,⟨⟨(R u20 Z1009 20),(R (R Z5582 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1906 109),Z6592,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2995,Z4316⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4712 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1321,Z5962,Z1321,Z1321⟩,⟨Z2241,(R (R Z6894 u44 44) u108 108),Z2241,Z2241⟩,(R u64 Z3276 64)⟩,⟨⟨Z323,(R (R (R Z5123 u56 56) u78 78) u120 120),Z323,Z323⟩,⟨(R u29 Z1474 29),Z6154,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),Z7332,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3645⟩,⟨⟨(R Z746 u16 16),Z5430,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,Z6460,Z1749,Z1749⟩,⟨Z2778,(R (R Z7751 u44 44) u108 108),Z2778,Z2778⟩,(R Z3992 u72 72)⟩,⟨⟨Z1108,(R (R Z5648 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1966,(R (R Z6644 u44 44) u108 108),Z1966,Z1966⟩,Z3031,Z4363⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4804 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1354,Z6006,Z1354,Z1354⟩,⟨(R u109 Z2322 109),Z6974,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨Z372,(R (R Z5178 u78 78) u112 112),Z372,Z372⟩,⟨(R u93 Z1496 93),Z6244,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),Z7517,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨(R Z933 u84 84),Z5493,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1815,Z6504,Z1815,Z1815⟩,(R (R Z2836 u103 103) u120 120),(R Z4038 u72 72)⟩,⟨⟨Z1136,(R (R Z5770 u56 56) u120 120),Z1136,Z1136⟩,⟨Z2002,Z6713,Z2002,Z2002⟩,Z3052,Z4415⟩⟩,⟨⟨⟨Z141,(R (R Z4841 u72 72) u103 103),Z141,Z141⟩,⟨Z1388,Z6062,Z1388,Z1388⟩,⟨(R u109 Z2360 109),Z7084,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3462⟩,⟨⟨Z479,(R Z5229 u79 79),Z479,Z479⟩,⟨Z1553,(R (R Z6376 u44 44) u108 108),Z1553,Z1553⟩,⟨(R u113 Z2605 113),Z7573,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3765⟩,⟨⟨(R u20 Z993 20),(R Z5543 u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1850,Z6548,Z1850,Z1850⟩,Z2973,(R Z4194 u79 79)⟩,⟨⟨Z1172,(R Z5808 u112 112),Z1172,Z1172⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z6795,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,(R Z3102 u108 108),(R (R Z4499 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1229 96),(R (R Z5857 u56 56) u120 120),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2209,Z6834,Z2209,Z2209⟩,(R u64 Z3216 64)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u76 Z1442 76),Z6124,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2493 49),Z7146,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3591⟩,⟨⟨(R u76 Z605 76),(R Z5302 u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),Z7661,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩,⟨⟨(R u29 Z1056 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1936,(R (R Z6604 u44 44) u108 108),Z1936,Z1936⟩,Z2999,Z4336⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4718 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1328,Z5980,Z1328,Z1328⟩,⟨(R u45 Z2304 45),Z6905,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3320⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z5153 u56 56) u78 78) u120 120),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1484 93),Z6182,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2518 113),Z7490,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5449 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,Z6470,Z1759,Z1759⟩,⟨(R Z2782 u120 120),(R (R Z7798 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1116,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1116,Z1116⟩,⟨Z1972,Z6658,Z1972,Z1972⟩,Z3035,Z4374⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4811 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1359,Z6016,Z1359,Z1359⟩,⟨(R u109 Z2326 109),Z6986,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3393⟩,⟨⟨(R Z379 u16 16),(R (R Z5185 u78 78) u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1505 29),Z6262,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),Z7533,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3718⟩,⟨⟨Z962,(R Z5501 u112 112),Z962,Z962⟩,⟨Z1821,Z6512,Z1821,Z1821⟩,(R u113 Z2921 113),(R Z4047 u72 72)⟩,⟨⟨Z1143,(R (R Z5784 u56 56) u120 120),Z1143,Z1143⟩,⟨Z2034,Z6723,Z2034,Z2034⟩,(R u64 Z3059 64),(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4848 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1396,Z6070,Z1396,Z1396⟩,⟨Z2382,Z7095,Z2382,Z2382⟩,Z3467⟩,⟨⟨(R Z510 u78 78),(R (R Z5242 u79 79) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1567 29),Z6394,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),Z7582,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3795⟩,⟨⟨(R u20 Z997 20),Z5558,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1857,Z6560,Z1857,Z1857⟩,Z2979,(R Z4206 u79 79)⟩,⟨⟨Z1178,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1178,Z1178⟩,⟨(R u109 Z2115 109),Z6806,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u45 (R u29 Z3121 29) 45),Z4553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4680 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2215,Z6857,Z2215,Z2215⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5097 u78 78) u112 112),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u76 Z1449 76),Z6132,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2506 113),Z7206,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5306 u79 79) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,Z7707,Z2734,Z2734⟩,Z3879⟩,⟨⟨(R u93 Z1082 93),(R (R Z5627 u103 103) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z6622,Z1945,Z1945⟩,Z3011,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1335,Z5988,Z1335,Z1335⟩,⟨(R u109 Z2314 109),Z6950,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3333⟩,⟨⟨Z356,(R (R (R Z5161 u56 56) u78 78) u120 120),Z356,Z356⟩,⟨(R u93 Z1488 93),Z6200,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),Z7496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩,⟨⟨Z883,(R Z5473 u103 103),Z883,Z883⟩,⟨Z1765,Z6478,Z1765,Z1765⟩,⟨(R Z2786 u120 120),(R (R Z7824 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z1121,(R Z5700 u112 112),Z1121,Z1121⟩,⟨Z1976,Z6668,Z1976,Z1976⟩,Z3043,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4818 u72 72) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,Z6030,Z1369,Z1369⟩,⟨(R u45 Z2331 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3427⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1509 29),Z6350,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2578 49),(R (R Z7546 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3735⟩,⟨⟨(R Z983 u84 84),(R (R Z5505 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1828,Z6528,Z1828,Z1828⟩,Z2942,(R Z4134 u78 78)⟩,⟨⟨Z1154,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1154,Z1154⟩,⟨Z2041,Z6736,Z2041,Z2041⟩,(R u64 Z3070 64),Z4459⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4873 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,Z6080,Z1407,Z1407⟩,⟨(R u45 Z2386 45),Z7101,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩,⟨⟨(R Z536 u12 12),(R (R Z5277 u79 79) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6408,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u20 Z2644 20),(R (R Z7605 u44 44) u108 108),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3814⟩,⟨⟨(R u20 Z1001 20),(R (R Z5568 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1866 u108 108),(R (R Z6574 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2986,(R (R (R Z4238 u56 56) u79 79) u120 120)⟩,⟨⟨Z1183,(R (R Z5829 u103 103) u112 112),Z1183,Z1183⟩,⟨Z2136,Z6812,Z2136,Z2136⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4606 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1198,(R Z5836 u103 103),Z1198,Z1198⟩,⟨(R Z2183 u108 108),Z6823,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3202⟩,⟨⟨Z262,(R (R (R (R Z4894 u56 56) u72 72) u112 112) u120 120),Z262,Z262⟩,⟨Z1412,Z6096,Z1412,Z1412⟩,⟨(R u45 Z2398 45),Z7120,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3540⟩,⟨⟨(R Z564 u79 79),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6418,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R Z2675 u120 120),Z7635,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3824⟩,⟨⟨(R u20 Z1006 20),(R Z5578 u112 112),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u45 Z1873 45),Z6584,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2991,(R Z4251 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4704 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨(R Z2238 u108 108),Z6888,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 Z3265 64)⟩,⟨⟨Z310,(R (R Z5110 u78 78) u112 112),Z310,Z310⟩,⟨(R u29 Z1470 29),Z6146,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨(R Z694 u16 16),(R Z5423 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1734,Z6454,Z1734,Z1734⟩,⟨Z2769,(R (R Z7741 u44 44) u108 108),Z2769,Z2769⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨Z1102,(R Z5645 u112 112),Z1102,Z1102⟩,⟨Z1956,(R (R Z6638 u44 44) u108 108),Z1956,Z1956⟩,Z3028,Z4358⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4782 u72 72) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨(R u109 Z2319 109),Z6963,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3353⟩,⟨⟨Z365,(R (R Z5173 u78 78) u112 112),Z365,Z365⟩,⟨(R u93 Z1493 93),Z6218,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),Z7513,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3689⟩,⟨⟨(R Z930 u84 84),Z5480,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,Z6498,Z1800,Z1800⟩,Z2831,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨Z1133,(R (R Z5757 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1996,Z6694,Z1996,Z1996⟩,Z3049,(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4830 u72 72) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z6056,Z1382,Z1382⟩,⟨(R u45 Z2336 45),Z7057,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3456⟩,⟨⟨Z469,(R Z5221 u79 79),Z469,Z469⟩,⟨(R u93 Z1531 93),Z6366,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2602 113),Z7567,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3761⟩,⟨⟨(R u20 Z990 20),(R Z5527 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1845,(R (R Z6542 u44 44) u108 108),Z1845,Z1845⟩,Z2962,(R (R (R Z4173 u56 56) u78 78) u120 120)⟩,⟨⟨Z1169,Z5800,Z1169,Z1169⟩,⟨(R Z2055 u56 56),Z6744,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3099 u108 108) u128 128),(R Z4494 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4648 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1204,(R (R Z5848 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2187,Z6831,Z2187,Z2187⟩,(R Z3208 u128 128)⟩,⟨⟨Z283,(R (R Z5064 u78 78) u79 79),Z283,Z283⟩,⟨(R u20 Z1422 20),Z6118,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u49 Z2490 49),Z7125,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6426,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R Z2680 u84 84) u120 120),Z7640,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3854⟩,⟨⟨Z1042,(R (R Z5583 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u109 Z1917 109),Z6594,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2996,Z4318⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4714 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1322,Z5964,Z1322,Z1322⟩,⟨(R u45 Z2297 45),Z6895,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5133 u78 78) u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1476 29),Z6156,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2515 113),Z7341,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩,⟨⟨(R Z747 u16 16),Z5434,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1750,Z6462,Z1750,Z1750⟩,⟨Z2779,(R (R Z7769 u44 44) u108 108),Z2779,Z2779⟩,(R Z3994 u72 72)⟩,⟨⟨Z1111,(R (R Z5649 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1967,(R (R Z6647 u44 44) u108 108),Z1967,Z1967⟩,Z3032,Z4366⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4805 u72 72) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,Z6008,Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R (R Z6975 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3384⟩,⟨⟨(R Z374 u16 16),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1497 93),Z6246,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),Z7520,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3710⟩,⟨⟨Z936,(R (R Z5495 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1817 u103 103),(R (R Z6506 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2837 u103 103) u120 120),(R Z4042 u72 72)⟩,⟨⟨Z1137,(R (R Z5775 u56 56) u120 120),Z1137,Z1137⟩,⟨Z2003,Z6718,Z2003,Z2003⟩,(R u64 Z3053 64),Z4416⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4842 u72 72),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1390,Z6064,Z1390,Z1390⟩,⟨(R u109 Z2361 109),(R (R Z7088 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3463⟩,⟨⟨(R u76 Z488 76),(R (R Z5230 u79 79) u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1564 29),Z6378,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),Z7576,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3767⟩,⟨⟨(R u20 Z994 20),(R (R Z5547 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1851,Z6552,Z1851,Z1851⟩,Z2975,(R Z4196 u79 79)⟩,⟨⟨Z1173,(R (R Z5811 u56 56) u120 120),Z1173,Z1173⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z6799 u44 44) u108 108),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,(R (R Z3103 u108 108) u128 128),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5858 u56 56) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R Z2210 u44 44),(R (R Z6841 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3237⟩,⟨⟨(R Z296 u72 72),(R (R Z5071 u78 78) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1443,Z6126,Z1443,Z1443⟩,⟨(R u49 Z2498 49),Z7147,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3593⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),Z7674,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3868⟩,⟨⟨(R u93 Z1070 93),Z5608,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6606,Z1937,Z1937⟩,Z3005,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4719 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1329,Z5982,Z1329,Z1329⟩,⟨(R u45 Z2306 45),Z6946,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3321⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z5156 u78 78),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1485 93),Z6184,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2519 113),Z7492,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5450 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z6472,Z1761,Z1761⟩,⟨(R Z2783 u120 120),(R (R Z7799 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4003 u72 72)⟩,⟨⟨Z1117,(R (R Z5689 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1973,Z6660,Z1973,Z1973⟩,Z3037,Z4386⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4814 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,Z6018,Z1360,Z1360⟩,⟨(R u109 Z2328 109),Z6987,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3395⟩,⟨⟨(R u1 Z408 1),(R (R Z5186 u78 78) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),(R (R Z6266 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2558 113),Z7535,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3719⟩,⟨⟨Z979,(R Z5502 u112 112),Z979,Z979⟩,⟨Z1822,Z6516,Z1822,Z1822⟩,(R u113 Z2928 113),(R (R Z4122 u78 78) u79 79)⟩,⟨⟨Z1145,(R (R Z5785 u56 56) u120 120),Z1145,Z1145⟩,⟨Z2035,(R (R Z6724 u44 44) u108 108),Z2035,Z2035⟩,Z3061,(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4860 u72 72) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1401,(R (R Z6074 u44 44) u108 108),Z1401,Z1401⟩,⟨(R u45 Z2383 45),Z7096,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3498⟩,⟨⟨Z512,(R (R (R Z5243 u56 56) u79 79) u120 120),Z512,Z512⟩,⟨(R u29 Z1568 29),Z6402,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2616 113),Z7583,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3799⟩,⟨⟨(R u20 Z998 20),(R Z5560 u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1860,Z6564,Z1860,Z1860⟩,Z2983,(R Z4232 u79 79)⟩,⟨⟨Z1179,(R (R Z5823 u103 103) u112 112),Z1179,Z1179⟩,⟨(R u109 Z2116 109),Z6807,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z6858,Z2229,Z2229⟩,(R Z3259 u128 128)⟩,⟨⟨Z300,(R (R (R Z5098 u56 56) u78 78) u120 120),Z300,Z300⟩,⟨(R u96 (R u76 Z1451 76) 96),Z6136,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u113 Z2507 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5307 u56 56) u79 79) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6444,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2754,Z7710,Z2754,Z2754⟩,Z3880⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R (R Z6630 u44 44) u108 108),Z1946,Z1946⟩,Z3018,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4765 u72 72) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,Z5990,Z1341,Z1341⟩,⟨(R u109 Z2315 109),(R (R Z6952 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3335⟩,⟨⟨Z357,(R Z5162 u78 78),Z357,Z357⟩,⟨(R u93 Z1489 93),Z6202,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),Z7501,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3679⟩,⟨⟨(R u20 Z894 20),Z5474,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1770,Z6480,Z1770,Z1770⟩,Z2787,(R Z4022 u72 72)⟩,⟨⟨Z1122,(R (R Z5702 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1978,Z6674,Z1978,Z1978⟩,Z3044,Z4394⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4819 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,Z6046,Z1370,Z1370⟩,⟨(R u45 Z2332 45),Z7010,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3451⟩,⟨⟨Z455,(R Z5213 u79 79),Z455,Z455⟩,⟨(R u29 Z1510 29),Z6354,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2579 49),(R (R Z7547 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3741⟩,⟨⟨(R Z984 u84 84),(R Z5516 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,Z6534,Z1830,Z1830⟩,Z2946,(R Z4138 u78 78)⟩,⟨⟨Z1155,(R Z5793 u103 103),Z1155,Z1155⟩,⟨Z2043,Z6737,Z2043,Z2043⟩,Z3080,Z4462⟩⟩,⟨⟨⟨Z244,(R Z4874 u72 72),Z244,Z244⟩,⟨Z1408,Z6082,Z1408,Z1408⟩,⟨(R u45 Z2393 45),Z7107,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3530⟩,⟨⟨(R u76 Z542 76),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6410,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u20 Z2648 20),Z7606,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3816⟩,⟨⟨(R u20 Z1002 20),(R Z5572 u112 112),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1867,(R (R Z6576 u44 44) u108 108),Z1867,Z1867⟩,Z2987,(R (R (R Z4239 u56 56) u79 79) u120 120)⟩,⟨⟨Z1184,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1184,Z1184⟩,⟨Z2156,Z6813,Z2156,Z2156⟩,Z3158,(R (R Z4607 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22746 ok22746)
