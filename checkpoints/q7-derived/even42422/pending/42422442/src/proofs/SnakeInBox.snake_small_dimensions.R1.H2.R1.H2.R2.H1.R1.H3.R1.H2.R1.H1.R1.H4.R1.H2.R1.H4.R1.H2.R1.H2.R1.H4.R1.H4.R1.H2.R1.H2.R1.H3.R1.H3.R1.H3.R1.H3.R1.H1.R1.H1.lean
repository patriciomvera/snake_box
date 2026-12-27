import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 130855172161606) (lf 57349)) (node (lf 128105521160329) (lf 1135012670153392192) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943860034904130) (lf 117659019165774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 1044949473161969744) (lf 6778560549) (lf 6778560549))) (node (node (lf 145136138895364) (lf 3514795) (lf 145136138895364) (lf 145136138895364)) (node (lf 35737416622125) (lf 112160655638556) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772246155) (lf 1116998268757852224) (lf 15772246155) (lf 15772246155)) (node (lf 13503584176538450182190) (lf 82472767504396) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12147925139) (lf 1335374) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 109963242962996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 1130531059214909452) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775538391) (lf 7305649324896429572116) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1581213) (lf 878297596391964716) (lf 1581213) (lf 1581213)) (node (lf 1548349) (lf 7379472334386467536924) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1130511269750145062) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678910) (lf 130852890460196) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335435) (lf 3391803) (lf 135255903092846) (lf 1335435)) (node (lf 1417261) (lf 1117004865827602499) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 7379508371979579588652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 1071984265065775208) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 10603839518) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 9372062992111659581512) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15973613744) (lf 96766418878476) (lf 15973613744) (lf 15973613744))) (node (node (lf 12282159251) (lf 16912449603) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 136351656640566) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617996332616565440534) (lf 882790748645785614) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9372063017957968363702) (lf 130851816718356) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10773348923200854310916) (lf 864786796906020910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 7527046288075924013086) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1130512369932877872) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 135251071254566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 1135023662652096579) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 9371765740242601426990) (lf 1646665) (lf 1646665)) (node (lf 1621361843598311524) (lf 90169080578056) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 14362673238) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364581849158054887438) (lf 738675560167014408) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68727597867061) (lf 114358605185036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1515669) (lf 810734798842003486) (lf 1515669) (lf 1515669)) (node (lf 136901614297257) (lf 136352864600136) (lf 136901614297257) (lf 136901614297257)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 8560172038198548529174) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10846928735012479320070) (lf 963869282075697204) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523341855) (lf 900814494748966956) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 9076870037741356564528) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 1135043453861691459) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614601) (lf 9371846808334429126708) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 134149546344456) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95668115988618) (lf 11678277678) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 738675560435449868) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 7231916388498450808846) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312397) (lf 107214062026798) (lf 10537312397) (lf 10537312397)) (node (lf 1564861) (lf 117661971955796) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130534358420930582) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 101166076067876) (lf 2056435) (lf 2056435))) (node (node (lf 97318121824421) (lf 900827140743299136) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575601) (lf 1008911880922333248) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 1107993270875504708) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 8560181070686570725444) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 127557308317776) (lf 286739)) (node (lf 8560118005452542083208) (lf 1144019866924638272) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111747322053) (lf 1117009267095699540) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1130538760359821392) (lf 16443547845) (lf 16443547845))) (node (node (lf 145140366778374) (lf 3178857) (lf 145140366778374) (lf 145140366778374)) (node (lf 167130062790700) (lf 123155772080156) (lf 167130062790700) (lf 167130062790700)) (node (lf 42336231399437) (lf 9298113881832055013440) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7231862344203410636812) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295474325) (lf 14362001443) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 117659824472116) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1130534357749841932) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672183) (lf 9002803822876323872788) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 123158188507292) (lf 918841537910636588) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 7527055294175667142684) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 16845684774) (lf 16980353237) (lf 16980353237)) (node (lf 8523849849) (lf 96768163708966) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 1144026468625399884) (lf 59926403964965) (lf 59926403964965)) (node (lf 56630687948871) (lf 900814488709169196) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 130852286480492) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 136350046027806) (lf 3691405331) (lf 3691405331)) (node (lf 990904631520952460) (lf 1144052852273938510) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 7305739392490930634764) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 1405158271937331252) (lf 112163071557696) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 118211661586583) (lf 936833944174329870) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372058511608756486326) (lf 6789140491931134230550) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 95119098552453) (lf 107214061289518) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091037) (lf 9150395795362336374814) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1130531061630828592) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 107763951239216) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123788) (lf 1008923977362178134) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 57729796874311) (lf 7822338317239982850094) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361843598295112) (lf 101164197019656) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1171471) (lf 3244417) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 17047027838) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 1130512367248523272) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 134149814779916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 918821190502998046) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 116561923440716) (lf 136902151184565) (lf 136902151184565)) (node (lf 104576584825608356753915930) (lf 1044920335634071572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905708437736) (lf 10067214358) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 100617059377319) (lf 1135006070465912884) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114341567) (lf 1008901985317683246) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 1130512371275055172) (lf 843843) (lf 843843)) (node (lf 3293463) (lf 882806689282687032) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 1144050657881211000) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 7379562420672666271798) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764498567338) (lf 7305550241306580729868) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3422740499) (lf 12215148598) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 105564793733166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 828739305504964620) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618382004) (lf 7305739393590442262542) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960965571011592206) (lf 112163273637964) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056381) (lf 139652204838996) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 882795697320525860) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 107763145932836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 97318121824393) (lf 105558351306816) (lf 97318121824393) (lf 97318121824393)) (node (lf 1597507) (lf 918844286421270600) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 16845946950) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 127556503011396) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 135253889826896) (lf 1204357)) (node (lf 3154485291) (lf 1117002671837872200) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 1117015864165466208) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 2056300) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 3309929) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751783081) (lf 11275583518) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928820162573) (lf 9298276011418640646208) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 9002749775282748817420) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626117) (lf 15033720928) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 139650057355316) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 1130485979371716622) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421719) (lf 107762072190996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 417827) (lf 1008900885470511148) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 9371846795140289593372) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1071947981182058534) (lf 16980353181) (lf 16980353181)) (node (lf 8523817025) (lf 8560172046994641551398) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 136347495546947) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821735768159698950) (lf 9372062976718496792620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1130538762373087342) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 11678318638) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806791) (lf 9372081032898448162936) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880243) (lf 7305793435686459179020) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 1008895937198424092) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405189058732695606) (lf 123158187999296) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 135804116066455) (lf 1130531059349127182) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 8560027923010472411158) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99517413499013) (lf 1135002771931029550) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 963857187447881758) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1130538758212337712) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 108863462883376) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 1117015863829921888) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 9372080992216517935150) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 7674737322161552801800) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43432789794823) (lf 10469531676) (lf 43432789794823) (lf 43432789794823)) (node (lf 93091568025198314593337364) (lf 105564659515436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 85221278842888) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 81373390077966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 963857187447791646) (lf 1302683) (lf 1302683)) (node (lf 12953526441) (lf 138552156323916) (lf 12953526441) (lf 12953526441)) (node (lf 2056413) (lf 1130494776001740822) (lf 2056413) (lf 2056413)) (node (lf 136905708339384) (lf 7305658340891777351716) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 127005875314855) (lf 864791188510081078) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819226783) (lf 1116991674909655092) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 16845930564) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 9002947957855609290808) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 86871887822876) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 9371810780636921724982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 6124985642184786214924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 116559910174766) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 891797947766325260) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 114358739402766) (lf 2023543) (lf 2023543))) (node (node (lf 10671546511) (lf 136350717468792) (lf 10671546511) (lf 10671546511)) (node (lf 2056383) (lf 139652339056726) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 16845668388) (lf 6510321693) (lf 6510321693)) (node (lf 139104999932092) (lf 8560181053094384680996) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 101716705222821) (lf 963875884313002048) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 1117002670025932872) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 108862053908550) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 135253084520516) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 135255500439656) (lf 1204359)) (node (lf 11745452171) (lf 112163272900684) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 1144050656069271672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 16509788278) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812293645844612) (lf 3244397) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879686313) (lf 100066161770526) (lf 11879686313) (lf 11879686313)) (node (lf 114912724082885) (lf 7822338331533634011208) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638077617) (lf 6789194529629104635916) (lf 15638077617) (lf 15638077617))) (node (node (lf 47830836371475) (lf 16644333688) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 12214452278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 792718756098211854) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323383) (lf 8560181044298291658772) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1466531) (lf 1135001675037114412) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 864783498035593246) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 1130504673351368752) (lf 8523620447) (lf 8523620447)) (node (lf 8389402689) (lf 127554489745446) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238057828838834188) (lf 963886874261880899) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 963880284776317062) (lf 7527091332868290822190) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 81372987424776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 13423149128) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 1130480481410842632) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867123) (lf 108861046964236) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659209) (lf 1144021518205829148) (lf 10134659209) (lf 10134659209)) (node (lf 106115288719529) (lf 112163608428616) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108003719927611542) (lf 1130537656418992142) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131113) (lf 6789194535126662774806) (lf 8121131113) (lf 8121131113))) (node (node (lf 8412490009117514285188) (lf 864790088998453300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 9298275992726942973982) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 891813889544077368) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326217) (lf 11812044848) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 1135030264486920288) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 9150449850652492824628) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016073) (lf 936823496532164616) (lf 16712016073) (lf 16712016073))) (node (node (lf 96217938911367) (lf 1597608) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 116559775957036) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1130537656016338952) (lf 14027432137) (lf 14027432137)) (node (lf 136905641205973) (lf 9002749776382260445198) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478020865789331144716) (lf 1134993975838007326) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9150449853405433594024) (lf 15033172046) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 2056415) (lf 1130517865746268182) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 7305703376888051138596) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707362447522) (lf 1008906383028650038) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581121) (lf 1116992774421282870) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 138001863508036) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 134152767569976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 98966515908636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 9372062982216054931510) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8559955859918876213260) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633159703) (lf 138550143057966) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 9396248588) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 65428660084791) (lf 134149948997646) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 15100797085) (lf 138551552704636) (lf 15100797085) (lf 15100797085)) (node (lf 1400987) (lf 138555109113976) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 792724804284579878) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 9076689887159191650340) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128105521160357) (lf 1008913531800387648) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728707) (lf 954875282463555660) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 8560226107782356140102) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 134153707094086) (lf 155653)) (node (lf 6789194545579406164104) (lf 1135012667535679552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 136350717116494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1071971070926241872) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188989884648439812) (lf 3162467) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1369129474381430828) (lf 10469621788) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1053954476615417994) (lf 1135012667535769664) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13503516619794991923246) (lf 6125057699778824273932) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408787) (lf 639043) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 112162266251316) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 85221547278348) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538359) (lf 90169885884436) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1843357) (lf 810742495423397932) (lf 1843357) (lf 1843357)) (node (lf 4362575925) (lf 7527046286976412385308) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1130512369261789222) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443547838) (lf 134151425392676) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597579) (lf 3473723) (lf 135256305746036) (lf 1597579)) (node (lf 26941055131685) (lf 1117004870861127756) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 7527082324569524437036) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130534363923857512) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3244399) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 116558836432926) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 9298113888429124780108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857454665904) (lf 8781442889593360089100) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 138550679928886) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672278) (lf 1130511268139532302) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9372063017957968232630) (lf 134150351650836) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10773348927598900822020) (lf 864786790463569966) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091061) (lf 783713201815928862) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 936845489918836784) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 101166881374256) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 1135023667417153620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 7527136368864564609070) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 7305658325498614562824) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918828892453707914) (lf 3383707) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412501) (lf 15033761888) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929465358) (lf 1130494775062216712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305913909) (lf 127552744914956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416360585) (lf 819741998096760862) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 138551887888456) (lf 16711622839) (lf 16711622839)) (node (lf 680011) (lf 1130512368053829652) (lf 680011) (lf 680011)) (node (lf 136905775554745) (lf 108861718052886) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10847144907794593103878) (lf 1008905283517022260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575607) (lf 918828893258481708) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 1130534360702631992) (lf 942181) (lf 942181)) (node (lf 3162391) (lf 7305793459875714990136) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 1135043458626453624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 7822338320538517733428) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 135249057988616) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 11677491246) (lf 95668115988614) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 139649520484396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 96766553096206) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414155484147122316) (lf 105564391891008) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 123159530176596) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 828752498637864996) (lf 2056427) (lf 2056427))) (node (node (lf 101716168335525) (lf 918839882200670272) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953559225) (lf 1116998271979421760) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 1130538759554515012) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 114362363281476) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 13959528528) (lf 77978150488493595035746308)) (node (lf 8560118009301034123400) (lf 1144021520621748288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125907840344261) (lf 1144030864859971668) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 15570526312) (lf 16443547813) (lf 16443547813))) (node (node (lf 145140366778372) (lf 3211625) (lf 145140366778372) (lf 145140366778372)) (node (lf 97318524526761) (lf 136349911810076) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928551710733) (lf 9150593972437638709312) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 7305649320498383061004) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925125) (lf 14362632278) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418983) (lf 123157382692916) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364932) (lf 1130537656284774412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775440087) (lf 7674674278363839266836) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 303139) (lf 94568939372588) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 7822230220953321111580) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1130531060959739942) (lf 14832803997) (lf 14832803997)) (node (lf 8523849825) (lf 9076590809066900946982) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 116553870327875) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834057990151) (lf 7822338316140471222316) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 138004682096748) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3359091) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282405043) (lf 138549069316126) (lf 12282405043) (lf 12282405043)) (node (lf 990906280989720716) (lf 9298276029010826690656) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16443662547) (lf 7674674273965792755724) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 774708756574732316) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404404) (lf 12885540928) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 135804116164759) (lf 9530466318) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 7231862349700968775702) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 954858784151855150) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 9297969747952281223198) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114603743) (lf 96767426002992) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 882802291236175920) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 1117010363385823299) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535120453641) (lf 963865983540903982) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016103) (lf 7674728314962298044424) (lf 16712016103) (lf 16712016103))) (node (node (lf 25840603750411) (lf 138551552344099) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 10402988040) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641320661) (lf 135249326424076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 237595) (lf 89620801503262) (lf 237595) (lf 237595)) (node (lf 12416622761) (lf 117661435084876) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 1130534358286712852) (lf 1827037) (lf 1827037)) (node (lf 1121531563521933496) (lf 130851950936086) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 96218610196615) (lf 1135014320561684532) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292335) (lf 819754099502661684) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 936856485035114564) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 108863999754296) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 1144052854756982908) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 7527136373262611120182) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478797) (lf 78074720927756) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 1130504670935449612) (lf 16309199059) (lf 16309199059)) (node (lf 9150688575524852891828) (lf 101164599672846) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960982613777399830) (lf 11274928163) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 123159664394326) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 891802896575283236) (lf 6510321749) (lf 6510321749)) (node (lf 139105000128732) (lf 8560172045895129923620) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 101716168335497) (lf 107215269249088) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 109962437705800) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1044943975603830854) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 13154222148) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 15570141288) (lf 1335429)) (node (lf 11745468587) (lf 1135017065582231619) (lf 11745468587) (lf 11745468587)) (node (lf 125907571875973) (lf 1135030262674980960) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 16846274670) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342520453) (lf 3342697) (lf 11342520453) (lf 11342520453)) (node (lf 11879702697) (lf 94568603549726) (lf 11879702697) (lf 11879702697)) (node (lf 59928551661581) (lf 9372062987713613070400) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927441) (lf 7305658327697637818380) (lf 16040927441) (lf 16040927441))) (node (node (lf 117110136348821) (lf 15033172035) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 8560172037099036901396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351843) (lf 1116987276527599660) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 7822338307344378200092) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 8523620417) (lf 882796793678037030) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 90671650296583557193433100) (lf 136352529055822) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023060679) (lf 9372080991117006307372) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 12080971828) (lf 16308953267) (lf 16308953267)) (node (lf 44535523106831) (lf 2056219) (lf 44535523106831) (lf 44535523106831)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 1116999920441557020) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405189058732695604) (lf 136352327729216) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1108007568553951430) (lf 85221681496078) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147497) (lf 9076536757075279380502) (lf 8121147497) (lf 8121147497))) (node (node (lf 125906229502117) (lf 1135014320159031342) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 9150539910550412492830) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 882806692436803640) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 891809490490933296) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 1117015865977405536) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 7379562419573154644020) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 108860778528776) (lf 16712016101) (lf 16712016101))) (node (node (lf 43433863667727) (lf 10940039198) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 109962706092076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396644407632502292552) (lf 137997836976136) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104933028069) (lf 82472901722126) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269907) (lf 1008895937332641822) (lf 1269907) (lf 1269907)) (node (lf 136902151184553) (lf 139651667968076) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810587) (lf 1130500273559961622) (lf 1810587) (lf 1810587)) (node (lf 136905574121656) (lf 91270471270436) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 100617059360903) (lf 900827140072210486) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 900819992307105846) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1044942876092203076) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 127555697705016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 11275567132) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044945627757707400) (lf 900819986267308086) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788191944845590604) (lf 7231790286609372577804) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 117659421818926) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 1130512367516958732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511255) (lf 127552879132686) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140077751713934) (lf 136352529449080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466539) (lf 136354475212896) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054572732) (lf 891802893421166628) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 97318121808009) (lf 963875879145463872) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 1135017068535447624) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 138001997725766) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 1044942872938086468) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3211577) (lf 15972810860) (lf 1335431)) (node (lf 15772016811) (lf 954875276826345507) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 1144052855092527228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 16846340214) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 105563719991326) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 9371900862525073948744) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973810384) (lf 7231916387398939181068) (lf 15973810384) (lf 15973810384))) (node (node (lf 47830836371463) (lf 16643981379) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 1130500273023090702) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 9002947938064399990804) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 1144008871808360492) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 900812295054622750) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 882802294390292528) (lf 6510338079) (lf 6510338079)) (node (lf 8120967233) (lf 11140956198) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1008922875703066708) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 819750794927980590) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 6124994647185017716744) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579237) (lf 13691584588) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028197523471) (lf 698139315229851656) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528306159701) (lf 8560181039900245147660) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237129) (lf 774708756708950046) (lf 1237129) (lf 1237129)) (node (lf 12953526455) (lf 13422411848) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 1130538755930636302) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 96767089967126) (lf 8121131065) (lf 8121131065))) (node (node (lf 8412526037914533249156) (lf 918833285130903604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341879) (lf 9372062969021915398174) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 1130512370469748792) (lf 15101321425) (lf 15101321425)) (node (lf 3244301) (lf 130853695766576) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 1144037461594194016) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 9298023803242437673012) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016041) (lf 127552476479496) (lf 16712016041) (lf 16712016041))) (node (node (lf 783713206178758790) (lf 11544059948) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 117659287601196) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 1130538755527983112) (lf 15101206733) (lf 15101206733)) (node (lf 136905641205941) (lf 91268994875406) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164998020038606868) (lf 1144001175226966046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1007679) (lf 16643981390) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 10403102742) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 96768029491236) (lf 1007731) (lf 1007731))) (node (node (lf 8486285992611741450374) (lf 1116999922186387510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362543153) (lf 1135007172930797622) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 1071964473856475204) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 135252279214136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 100066027552796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302231115) (lf 7822320312737077985344) (lf 5302231115) (lf 5302231115)) (node (lf 69826438324271) (lf 666609717912698892) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 13691543628) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 139649654702126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 16845471756) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 69826975031351) (lf 135249460641806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1581215) (lf 139649252352126) (lf 1581215) (lf 1581215)) (node (lf 2056363) (lf 139654620758136) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1130500274633703462) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388927) (lf 114360215797796) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128104447385737) (lf 1116998271643877440) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 1117004869049188428) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 936857581392625734) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 135253218738246) (lf 286725)) (node (lf 8560118009301034123428) (lf 1135014321366990912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 138549740404814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1130534362313244752) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188989884648439812) (lf 3195235) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 167129056133164) (lf 116558702215196) (lf 167129056133164) (lf 167129056133164)) (node (lf 1679437) (lf 1144019866924728384) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 6493992581253686394892) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537312389) (lf 14228414548) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 12080234548) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1071941932861472780) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672231) (lf 91269397528596) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15101075613) (lf 878307491996762156) (lf 15101075613) (lf 15101075613)) (node (lf 4362575917) (lf 9150359765465805717532) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1130517866820010022) (lf 15101304989) (lf 15101304989)) (node (lf 1148555359906676926) (lf 135250937036836) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 1135019269370642508) (lf 59926672416811) (lf 59926672416811)) (node (lf 47834058006599) (lf 7822230229749414133804) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 1130537662458789992) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 3557187603) (lf 117658348077086) (lf 3557187603) (lf 3557187603)) (node (lf 936861435992506508) (lf 1135043453861691470) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15570960560) (lf 9002803818478277361676) (lf 15570960560) (lf 15570960560))) (node (node (lf 12282224791) (lf 17046986878) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023607) (lf 139650191573046) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038389123694614) (lf 891797947900542990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150697582724241866934) (lf 135249863294996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414894044026257412) (lf 900827139535339566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 7379508364282998194206) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 11812429872) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 828759095707631664) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123812) (lf 1144030862041055299) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729259987013) (lf 9371810776238875213870) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 91268592222216) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7527046286980775231620) (lf 3473791) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 16644374648) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929432590) (lf 1130500272620437512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 9396125708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1515657) (lf 864780749256523806) (lf 1515657) (lf 1515657)) (node (lf 106115288703145) (lf 139651399532616) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007699) (lf 10403086356) (lf 1007699) (lf 1007699)) (node (lf 136905775456441) (lf 114359276273686) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10847144912192639614982) (lf 1116991671687995444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575599) (lf 819750800967778350) (lf 12953575599) (lf 12953575599)) (node (lf 827459) (lf 1130538758749208632) (lf 827459) (lf 827459)) (node (lf 3211543) (lf 107764488110136) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (node (lf 97318524510375) (lf 1144050655733727352) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 9150593965840568942644) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1044909887589253128) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 98967723868206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7718232147) (lf 1130494775330652172) (lf 7718232147) (lf 7718232147)) (node (lf 9298276040563618513108) (lf 792711606990929934) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 107215269986368) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 136353669906516) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 9076626836764408348708) (lf 2072701) (lf 2072701))) (node (node (lf 92919941079177) (lf 918841539252813888) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953559217) (lf 1135012670488936512) (lf 12953559217) (lf 12953559217)) (node (lf 1925315) (lf 1130517868967493702) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 8560226106682844512324) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 130855843250256) (lf 1106053)) (node (lf 8560118009301034107016) (lf 918844288233209928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 112713432342661) (lf 1117010366607327318) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 16846225512) (lf 15369543845) (lf 15369543845))) (node (node (lf 11342520455) (lf 3228009) (lf 11342520455) (lf 11342520455)) (node (lf 106114751783085) (lf 138548935098396) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 9298167925027583557696) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718383) (lf 90169349013516) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295408773) (lf 14362001475) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 136351522422836) (lf 105015642742935) (lf 105015642742935)) (node (lf 990909030104334484) (lf 1107970729880502284) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775440055) (lf 101165002326036) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 319523) (lf 107213927071788) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 7379562406379015110684) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 91269867864102) (lf 16980353229) (lf 16980353229)) (node (lf 8523849793) (lf 101166210285606) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 117653516173379) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 9298077842039919706156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 138005084799084) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3277173) (lf 42333143932933) (lf 42333143932933)) (node (lf 12148170899) (lf 139648580960286) (lf 12148170899) (lf 12148170899)) (node (lf 44535523139655) (lf 9372063005305799114848) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 101164465455116) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 878297595318222876) (lf 14429905047) (lf 14429905047)) (node (lf 11511308769138242404404) (lf 116561118134336) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 135804653068487) (lf 16845488142) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147509) (lf 7305649325995941199894) (lf 8121147509) (lf 8121147509))) (node (node (lf 99517145063557) (lf 1116988373153112110) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 9371765731446508404766) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1071953478740197424) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 8781532981377116962864) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 1117010368419266646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 57729259986953) (lf 9298276001523035996206) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 107761266884616) (lf 15638257865) (lf 15638257865))) (node (node (lf 43432789794827) (lf 10469269532) (lf 43432789794827) (lf 43432789794827)) (node (lf 93089501971846011145191444) (lf 98967589650476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412365) (lf 16845438984) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641320629) (lf 8781695091172493295628) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 253979) (lf 86866653634590) (lf 253979) (lf 253979)) (node (lf 136901614280873) (lf 123158993305676) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810643) (lf 1098963531162615828) (lf 1810643) (lf 1810643)) (node (lf 136905708437688) (lf 134150485868566) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 127005338443943) (lf 1144013269854871604) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292319) (lf 864790095776448564) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1130517868833275972) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 114361557975096) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 1144052852273938499) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747652) (lf 7822284278442500816950) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792429645) (lf 639588120148426764) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 112161863598126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 882790748511567884) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 107761669537806) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399822) (lf 123156577935456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 136353804124246) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130512369127571492) (lf 6510321741) (lf 6510321741)) (node (lf 139105000128700) (lf 882795694166409252) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 128105521160359) (lf 954868685058244672) (lf 128105521160359) (lf 128105521160359)) (node (lf 581699) (lf 954873083440300104) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1044943973456347206) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 130855037943876) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 130857453863016) (lf 1597573)) (node (lf 11611234443) (lf 1135017070347386952) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 1144037461929738336) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 16846323828) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3178861) (lf 13490004101) (lf 13490004101)) (node (lf 12953460911) (lf 95668115193886) (lf 12953460911) (lf 12953460911)) (node (lf 100344237589254090412032012) (lf 9372081002112122585152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927409) (lf 91268860657676) (lf 16040927409) (lf 16040927409))) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 747682759824424974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805995245751) (lf 882786898073387028) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368227) (lf 1116987273641484332) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 9298113862040845713436) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 1130537658029604902) (lf 6510338135) (lf 6510338135)) (node (lf 8389599329) (lf 108862791794726) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 138546787237955) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118210990497927) (lf 7527082325669036064814) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 76974940848136) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 12215189558) (lf 16308920467) (lf 16308920467)) (node (lf 61028331806735) (lf 10402881644) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224480056519836713138) (lf 882782500026875916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 1144003926019784732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 138551351017536) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 1071941932995690510) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147449) (lf 7305658333195195957270) (lf 8121147449) (lf 8121147449))) (node (node (lf 6641602578041397330052) (lf 819754092724666420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 9298113863140357341214) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621446814) (lf 1130511270958104632) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227913) (lf 114361021104176) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 1135030262339436640) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 7822284277342989189172) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 114358336749576) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593105864873598982) (lf 10603749406) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973740197) (lf 112161729380396) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513254010252525640) (lf 1071941932593037320) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104933028053) (lf 6125057700878335901710) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269899) (lf 1008893184392585246) (lf 1269899) (lf 1269899)) (node (lf 16711688377) (lf 14227767374) (lf 16711688377) (lf 16711688377)) (node (lf 1827027) (lf 1130511268676403222) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 6789194542823244169252) (lf 2056315) (lf 2056315))) (node (node (lf 127005875364007) (lf 954863182198366262) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 100066833055798) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1130531062973005892) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 12348915768) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 94568469331996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249747592) (lf 9150593966940080570422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429788191944845590572) (lf 7305577262904345001996) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004465171) (lf 13423108168) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 123156980039726) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 936833944040112140) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 9530343438) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302685) (lf 138549740724348) (lf 1302685) (lf 1302685)) (node (lf 1466523) (lf 138553498501216) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 90170356236324) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 8781541981979301953572) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289445) (lf 963877535526600768) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 1144024267790205000) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1071965573368102982) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 1071964470836559940) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 16375513196) (lf 1597575)) (node (lf 15771984011) (lf 954875276826345539) (lf 15771984011) (lf 15771984011)) (node (lf 8412634141899923931268) (lf 6715398563727063498796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 127553751580776) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 12953460905) (lf 109961766567966) (lf 12953460905) (lf 12953460905)) (node (lf 114912724033677) (lf 9150593976835685220424) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973810352) (lf 7305703363693911605260) (lf 15973810352) (lf 15973810352))) (node (node (lf 47832447049751) (lf 16644595832) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 828740405016592398) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 127553281785876) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29140078338053) (lf 810743594935025710) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 92369580572702) (lf 16980123837) (lf 16980123837)) (node (lf 6376054863) (lf 1130511270421233712) (lf 6376054863) (lf 6376054863)) (node (lf 1729451534465302592) (lf 130853024677926) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1117009263874179139) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466154191170060422) (lf 7822239238048180518958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 7305586267904576503816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907278172292) (lf 3416479) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579221) (lf 1376334) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465414) (lf 1130484879457419272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329415253) (lf 891789699281633292) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1515671) (lf 878296495940796446) (lf 1515671) (lf 1515671)) (node (lf 136902151184567) (lf 116561655005256) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 101165136543766) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8412526040113556504708) (lf 98961281540148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 9372080983420424912926) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 12349300792) (lf 15101305041) (lf 15101305041)) (node (lf 3326223) (lf 134152230699056) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 1144037463741677664) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 7527172400960118521908) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 9127690248) (lf 15638012073) (lf 15638012073))) (node (node (lf 86871016292486) (lf 11543273516) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025301) (lf 123156845821996) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 698136016963354636) (lf 15101206729) (lf 15101206729)) (node (lf 136905641074869) (lf 9002758783581515202574) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020038606860) (lf 94569275613228) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 417835) (lf 16912449614) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 16845553686) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 9002803831672416895012) (lf 2072827) (lf 2072827))) (node (node (lf 8486322021408760414342) (lf 1135007169977540662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806208975238779568176) (lf 1144014372185554998) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1130534361507938372) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 7674737355146901635140) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 7822338327135587500096) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291503) (lf 8781316788803793485836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981059645083369476) (lf 13690830915) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 1044920335097200652) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 113039213253971786519593014) (lf 1071934784022609934) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1843359) (lf 139651064332414) (lf 1843359) (lf 1843359)) (node (lf 2056347) (lf 139654889193596) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1130504672680280102) (lf 8389369885) (lf 8389369885)) (node (lf 140204310257855) (lf 127554355527716) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101716705222793) (lf 1116998268757762112) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412161093) (lf 1135019267558703180) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 13959913552) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 127556637229126) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 9003056051943247773766) (lf 90119)) (node (lf 8560081976655523119240) (lf 1144019869408149568) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115943859833552900) (lf 139649252048974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1130537660848177232) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188989884648439812) (lf 3309923) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 167130062790702) (lf 117658213859356) (lf 167130062790702) (lf 167130062790702)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 6789140486433576091660) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147990677) (lf 14227767363) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669479) (lf 116560312827956) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 1071933685383413772) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204444672215) (lf 96766955749396) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843393) (lf 918828892922937388) (lf 1843393) (lf 1843393)) (node (lf 4362575901) (lf 6715398554930970476572) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 11141341222) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 7231916401692590342182) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1144026463994478659) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435608825863) (lf 7527172396562072010796) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577798375) (lf 1130538761970434152) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 123155906297886) (lf 7717953587) (lf 7717953587)) (node (lf 990906280989769868) (lf 1144050653250650190) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 111830139851395719213236274) (lf 7231952416195958210572) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429708439) (lf 17046683715) (lf 14429708439) (lf 14429708439)) (node (lf 66524816023605) (lf 109964048269376) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164807) (lf 1130512367651176462) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957162926262) (lf 6125057705276382412822) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517413531813) (lf 918841538044854318) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 7822230222052832739358) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 16845766704) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 9002839867066505691184) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 1008923975214694486) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 40136939708425) (lf 900815588220796974) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598311496) (lf 96766150443016) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 918828892453707908) (lf 3506559) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864357) (lf 16912810108) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 1130511267736879112) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 112434676557187077582389300) (lf 130851279847436) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 101165137297544) (lf 864777994370547742) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953526453) (lf 13690847308) (lf 12953526453) (lf 12953526453)) (node (lf 679963) (lf 16845537300) (lf 679963) (lf 679963)) (node (lf 136905641238713) (lf 127553416003606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88859811120685952352403462) (lf 1135006073083625524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 95668786544686) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 891820488761327684) (lf 876647) (lf 876647)) (node (lf 3277079) (lf 8560172056890246201400) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (node (lf 97318524477583) (lf 1144050653250650179) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455598217) (lf 9298167918430513791028) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 5460875833932270125068) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 100067235512366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151123) (lf 792718755963994124) (lf 5839151123) (lf 5839151123)) (node (lf 9298276040563618513076) (lf 9076590795872761413646) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551816850382935736334) (lf 109964250382408) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 138552693194836) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 792723704772952100) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389566573) (lf 7305793448880598712356) (lf 8389566573) (lf 8389566573))) (node (node (lf 128104447402149) (lf 105564055650368) (lf 128104447402149) (lf 128104447402149)) (node (lf 869299194305118384) (lf 1144019869743693888) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 13288824902) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 936856481880997956) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 134154378182736) (lf 1138821)) (node (lf 1400875) (lf 963880284506996808) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 1144031964371599446) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099005867796758692) (lf 1269868) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13490004103) (lf 3260777) (lf 13490004103) (lf 13490004103)) (node (lf 11879702701) (lf 139648446742556) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 9371954901322555981888) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 738667311950757900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670933) (lf 15033172003) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322663) (lf 138550545711156) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 1130538755796418572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775308983) (lf 7305793440084505690132) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 352291) (lf 954857684640227372) (lf 352291) (lf 352291)) (node (lf 8389107765) (lf 7822284264148849655836) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 137999850242086) (lf 14832738461) (lf 14832738461)) (node (lf 8523817057) (lf 107763280150566) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 123158389325902) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 9298276000423524368428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130537662861443182) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674757) (lf 3252619) (lf 42334217674757) (lf 42334217674757)) (node (lf 16308936883) (lf 11544100908) (lf 16308936883) (lf 16308936883)) (node (lf 44535523139599) (lf 9372081019704308629600) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880275) (lf 828739304498331660) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 864780749122306076) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405189058262908980) (lf 117660629778496) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 122609976533143) (lf 1044920335231418382) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393833) (lf 90170020102166) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125906229469349) (lf 1116999921649516590) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 9150449838557864919070) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 1130534360165761072) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 9076680886557006659632) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1135024762163740739) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 9372062977818008420398) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 882780301003620360) (lf 15638257833) (lf 15638257833))) (node (node (lf 25840603750407) (lf 10940022812) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337380) (lf 100067101294636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 1130531058946473992) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576213) (lf 1098955282677858316) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 954849988058832926) (lf 1286299) (lf 1286299)) (node (lf 16711622837) (lf 136353133035596) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 738675561106538518) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 135249997512726) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 100616656707719) (lf 864791194952532022) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325175) (lf 900818892795478068) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 13154607172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 936849884811231288) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746023) (lf 1144052856904466556) (lf 131404458746023) (lf 131404458746023)) (node (lf 936859236700815496) (lf 9150449851752004452406) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 59930162339885) (lf 6051198665889813790732) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161436819) (lf 12886237248) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 11677581358) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1130511268005314572) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040562678857908) (lf 108861181181966) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572064459407374) (lf 123158389915744) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 138552827412566) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 11007123492) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 108862657576996) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 128104447402121) (lf 954868679756505152) (lf 128104447402121) (lf 128104447402121)) (node (lf 614467) (lf 963880282695057480) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130531063107223622) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 134153572876356) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 134155988795496) (lf 1138823)) (node (lf 15772000427) (lf 1144024269602144328) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 1135043456814514296) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 16510050422) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490266249) (lf 3195245) (lf 13490266249) (lf 13490266249)) (node (lf 106114751766697) (lf 98966650126366) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827939109294114947084) (lf 918844280381472840) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040730801) (lf 747674511205515276) (lf 16040730801) (lf 16040730801))) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130494775464869902) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 108861583835156) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1400995) (lf 1116999921515298860) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 819747501761806366) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 1130538757541249062) (lf 6510338127) (lf 6510338127)) (node (lf 8389599297) (lf 114360350015526) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 139646433083459) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575462789314) (lf 7084369475098456277038) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 78074452492296) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 12886278208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556295) (lf 698134917183275016) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 8781532961585907662860) (lf 2007157) (lf 2007157))) (node (node (lf 1237141) (lf 1144000075715338268) (lf 1237141) (lf 1237141)) (node (lf 136901614297269) (lf 139650862661696) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951382) (lf 1130534357884059662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295481) (lf 91269531746326) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8412526040113757855906) (lf 864790095440904244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 9150593953745941037086) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 891813885987192859) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 127555160834096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 1135030259721961539) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101532530700077006856) (lf 8265006135112823734324) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449))) (node (node (lf 96217938911371) (lf 1376419) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 11543363628) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1130534357481406472) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028021) (lf 90169483231246) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 1116979577060089886) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 14362001486) (lf 16711622825) (lf 16711622825)) (node (lf 1827019) (lf 1130512368188047382) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 7231916400593078714404) (lf 1024123) (lf 1024123))) (node (node (lf 6715398561535624495238) (lf 963877534855512118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371810785588483047582) (lf 963870387090407478) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 107762542280772) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 130854232637496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 95667980976156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249731208) (lf 9298276005921082507318) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429720636300764741676) (lf 81373255860236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004465157) (lf 13422362691) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508503) (lf 136351119769646) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 10403020812) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 130851414065166) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12953313437) (lf 138549740404803) (lf 12953313437) (lf 12953313437)) (node (lf 2056371) (lf 139653010145376) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701)) (node (lf 8523800687) (lf 9002902910864219226148) (lf 8523800687) (lf 8523800687))) (node (node (lf 101716168319113) (lf 1008911880586788928) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 112161460961356) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1130534361642156102) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 114362497499206) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 16509747308) (lf 1204363)) (node (lf 8633859947400709554314) (lf 963882476215304259) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 7527055302971760164908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 138004279427176) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 864788446912544936) (lf 112160789856286) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121509793800333) (lf 9298276015816687157320) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857454665904) (lf 7674638245168773726220) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10256777044238822162438) (lf 16912769148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 1130504671069667342) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372063017957968363734) (lf 9932996628) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10773348927599370608674) (lf 819750794189783086) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058221) (lf 1116985077168799774) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 891809493645049904) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1117009268907638868) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 7896026214343152943150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004680) (lf 82472499068936) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918820095354028164) (lf 3539325) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 29140480991253) (lf 14228455508) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 1130485978969063432) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867093) (lf 9076689873965052117004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220745) (lf 783713201077731358) (lf 1220745) (lf 1220745)) (node (lf 12416639145) (lf 123158724870216) (lf 12416639145) (lf 12416639145)) (node (lf 761931) (lf 1130494775867523092) (lf 761931) (lf 761931)) (node (lf 8121032761) (lf 107762206408726) (lf 8121032761) (lf 8121032761))) (node (node (lf 1368103) (lf 954862082686738484) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 783720904437121068) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 16845832248) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195157) (lf 135251742343216) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 1135043456478969976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035271) (lf 900818886755680308) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 130851011411976) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95667109314694) (lf 13087637548) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702859460757) (lf 136350985551916) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159329734856) (lf 1130484879725854732) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461525) (lf 6789194530728616263694) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663780156267462668) (lf 107213927809068) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 17046683726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1130531059885998102) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 7305739405685070168100) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707295297670) (lf 1144021519950659638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 900825489865244736) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1130537660042870852) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 109961632350236) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 963875879145553984) (lf 13758980235) (lf 13758980235)) (node (lf 69826438094895) (lf 6789077436038792790028) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10537312403) (lf 13691805772) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 105565196386356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1044912087619141644) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672243) (lf 82473304375316) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15101075615) (lf 783720904101576748) (lf 15101075615) (lf 15101075615)) (node (lf 9224227824150015983770) (lf 92369446354972) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 882796796832153638) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678942) (lf 11006738468) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 128104984289417) (lf 1116999922857476160) (lf 128104984289417) (lf 128104984289417)) (node (lf 42336097181701) (lf 1144026466813460556) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 16846028880) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 13288439878) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p32327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463601f8098850f070c14390eba1d61fba8c5c62b03de462623488348f8722d43e1518785e60712044c18d011146163318676a307145c391518181ce047a0b8c17101b945868b08844a2ff0164043449f893e126c2b3517d8a4e159a8bdc24f01bd45e637f85ec910b22dc44285ce83bb06540ee51778c52116c41ac6050cc1020e41a8082a20f027c06f408b831a0164044c621220d00060448001011545d618381dca2e70fac0188404a1e31f343ec4835a1e220d28b8c18d0c420be40e2516f831a188c0e2516d8a9221c445e887b0b7145ae12981c2a2d3093c0725167809e051a8a5d14b0ff144de179873d0592206489b51659126021a8b1c0870c2e224e3dc88271126190a120c24104760dfa8b0c8770fed457e2ab84a0a2bb17c4322515b8c5a1ca42f18690a2b320f4444515784aa070a29dc65d08e914e629c85550a75423e03d908ea2ab13a429b51538d5218242f65149a292047a81ac3f32069454602b811f0006021a8a7c04702c2443a8a6c2f9226d452e41388930c8145263e38842a28f187c28e842ea28b44ac02d91439122021c8a0c8770f6d0c6e319806f08790c6618c836b063544fe30187470cc143760c590dca27b1b9415786e8a26f063489b513b831a0bd40e290ed0c8d44e63c18690a26f186403181c4a26b1aa43a18724886f0fd421b5133831a039c17981c520d7047c3fa87c7914a1f1a176c07508750ba6176836305d1305603d906a8b63049c2d885369827304c3cc87931835304e609878d182944c62a8854b079e1e0a897c70921791bbe0c9804903691ba637785d50dd11e161b483610f091ff645487fca25b1b043618c88a257185c32251298c1a06f2280c5010acd449e04f80bca24b1aa437351238d521824373512187960c4a88fd11f1dd5446688c9008a23f3bcc39e8ef8a23b1cfc779511b904e224a0d0c18b006a08c40d05119a01e1cf47e65117813e0302393c6a90dd51c8e39185dd0e4d44560ca81df8c6a077a868c3c521a1444e1f9857f0b02108240ac8b310294446390871f062214d2887c09f017d443627586b4a217027c06e5109832e0854013510785ea0712882c01b0bd9440e311842d87da10b2880d0230e7a3f6a87fc3ed00ce10ba456c8a5115943f6155837ea1f71cc47e950f9832a18c42f650f781c61ec287ac3670acd43ce8798b0f0d7e2c1a879c6c10d862d9a878c8b70f6520264578808a1df190c0e190ed81c62222875c8b51009216641e8858a16f006485b50e9842609ca430c8b310c11abe2f687610d5e159a873c35f1052230c40f50e5831641940d2440387d6100a41ec8b51079438e0c581a0a1bf1d8486f50e187d617d42278402a1bf1aac2b350dd858a17dc01c81a290330cbc3b7c7ef116a2062371c6e30edd031e2d983d50f09030e061800f018d128e2c3840909451c6e3af85af0e361e0a86dc781060e09ea86cc14d077a034c0b650d78cb2136435250d58dbe1b3c2f647718ebe0e742c18770a1a716ac86750d184260a3413c50cf8ebe0f243c250cd8a46432e3d687daa19316343b850c7852a1a72862c1930086182c16d81f703751e8e027841a8f43002c3d187a0a1871994241443f80f210fa860c75f0dfe1e0c2aa86b4887f0fd42988633087d42fe3028418a17b0f3c3c0450389fe140c2b350bb8b6e062285cc6130c8d42de00f80dca16b161c253474f8dba1d3a859c75117b142c67e690090e6e404240dc7e5103542be1d183a7037942b677d8ef30e6e3baa3c3c75f0f0d42ae198888f103b229440e50a98ea21ddc63c50a787e6064c0288026a14b13a42b347bf916e1efa44fc8b5113d34d669b8d350acd428e22c909ca1431834028841c907321dc41c47e5916e1f9284fc45f0fdb18a484e47ab8f561fb2053c155014d10e61fa8438a13b0fd421d508f87ea423a84dc295211142660d48026a1130f141f347d7a1121f5a84bc4bf20671ebc3ee4855a066215284ac5af21271d7c3c250918ebe077c31886350f0d423e31b843aa11b18d40ee508b832a077a14bc399052e4202844c8c310f1421e081810d004d42161098278a107161c286508186a20f9a83fc3f5087d41f61fa8637087d41ee0ca863703bd41e62c084d7094541de41b87bb915e1eea428c8c310a11f0645287c0913322bc44c50758d521b92839c5810945232645788c8a0e3160c1d1906f8eba1dc2836c8b7106941ae31b81dca0d321e4432c8c310c921ae3e6887a8f5f1ebc42a47fb917a1fea3d6c7ad10d1205e4358881102d419e14883e6a0cb20e443b87eaa0c70e648285061901e22cc3e747818ebe1e0282fc835116e222a82ec15102aa0372813c5cf204e225282dc21304e941662e88720a0af18b43905055863a0dcc13e5053832e06641bf505184260922827c47f0acd41361b28274a09701a404c800f01b941261d79036a08f20ac3e6c8bd0f9941160d3839f0485203645e880ca0870fdc1fc8566a083138c27e503f89c6148a81ec2ab04260e7c1bf503b829615f40ad50399676034c54e503785460bfa81ac609083d220e3f180e3916a1fba070c0e1002e038a3cfc79f1106173a819c8a91189200645488008fff230c3ff503189d2143a45dc8bd117540be414902d91861f5a3efc8810fbd230646188c0a0570d8c18a5029873e0912813c8b51105409656f80b1169d) (ReplayFast.packedGroup 6 0x1d04354877d0cd21c94795c373062522967818f85114a3dba455cb0516b60c9c5954647856203c2310ced71ef6188483588ab2312191a455cf7b0c4241ac45586469e4f07a403690fa91573dec310906b027601bc18d9091028a22ac02e8f691efa3e147a991c51ec122ae7988f291e563ccc79385f500be22aa8e2c5f5115541ae86d806f20d63da42278f7c8c43188476b46498c461dba310d1ab0c423dec323cb3b09663dba2e0c6490b82191a8e1c4b509663dd28dfc509206946ae037843891871cdc46146218c423b5a8c4c06f20d51886310806d00de023400d8045238a181420f841d0b0e0fcc09d91ab0c4a4624253855d0cca17b4365813f0a1d46ae7bd813f028a472c8d186270e8246228d1cf6106323dbc2598f5323862c62310c045238a46ac3104d719202133c4884621808a02648d191c520d60114302841d083e04ec100813f0c4246fc6b851cf8b6605ca8dfc5871ef2143c2ae84a69ef3189435487410e4a1c7c34283cf10fe066418946219e5e18847c28f03114b3d4c07388a48c430c647458f011ea23de40738621237d35c67bd8d71239547362d585bea3973d8417491cb09663d967818f651f05472e7808f751eee12d47b2c2c9160935c66b886270d521d04392871f079e0c4c1b182ab2192448a6b8cf2f1ae23d6c7c08f5301aa3dfa6b8c3191d163c047ba8f51013a039c019861d1ec935be6b78d710acd468e8e28045234547167bd91c500de44428e4c47f014d35b66b58d6d0acd41561e59054a38f0dcc18e51c59ef610e488851bf813a00cc7b2c05f238a46fc79482f91ec9471602f91bf23870bcc17a8f32a37f0634475917d235f1e9c3fb51a9a0be451a8ccc617085944ce02f9132a2a718640e151478bea190a8a2c48f21c13b563a986a90ea11fe676a8ed71eb63d4c31182530ff2440a89dc5f30e7a1922888cf6f08923df23fcc8470ff2070a87dc26921df18c40ed50db9ede110c7b450918c6e10f2835c6290879412631a911081ab017c06a48c38c3244ea45ec44d228922ce1e790da9163186487748af8c32191a455c619235d22a602c91a8914b019c8354887832a4242440c3f3237d21fe1f9915290ef0fb48a3487580ce4662439c72f21f51b8e3ae86e282b7052c0ad4167829a059a0b6c14d02d91da63ab8768833f062c0cf41a5831606920d1c18b034505760a5815c82bf052c0af415982960562200c3eb0801101e1f5840690630c84824416f829a05ba0b5c14d02d505a60a68168838306340e0442f87da10ba0e1c18d03851de63ac87788fc320c43f047d590621f52413c88110fd1ea641387a88f4f21dc3d3484590ee21123e4c8770f912136454884c909322a4424480f9166203a411c8bd10451e9645e87a4909722f442546a791861a9a412c8c310492046461881090e32294458485b915e216a353c8ab0d4d173e44385ce8a9321d42a4486f90e61522412c86f0a91208e438854886bf20941af482190460d7a3d2c82106bd002e3d2800a8f4f1e9c00547a98f52002a8e0c62f086d45be033916e86370fd418d42ed87ea0bb2894c193225144363b0910c834317ec0d0510380ce440a3c2c5ab0f09430e1fb90c2a1931d7486450d98b4a43623d1c3f30f4542be0c990aea17f0fcc85f40f182a603c235ac7610d69087e0cb821e8eff1d7c3bf47838ebe1e0a0edc19503b507660ca81d889070fdc2414163829e058a0dec193037906ee0c981ba836f064c0db41b9832606e20ebc19503ad106e1f9841a88430fcc21046698ec619a23b6c75d0ed91dae3ae876a887b0fd421e42b783320ada279c3f909e506d60c981b482e705440b947738eba1dca20ec3f3083910661f98418862301dc18847bd8c661ef238dc3cf0e35031e3af80c6a0f701ec83d50a187e6428276ac06100ce3b528dfc49d083946f61b9836d062946ee2748532a37318d4133508d83d20262133c6a90e51071630c818d211a0712126c06d032a07a413381da848f091c1b2824ca36f01bc84e51b580de46ce317909ca07b0f2c81e47d38fa60d7c44088248ff3209c3fc51b188fe129a877c18d04aa43ba876d0ed0c8521a62a488690a4546be39b8089211b43b43224311832a0c4484651ad88ee427283ec19520f9217e45e885e8f6f224443b87b70001411e01880868a0b411c1ee45018a0a14028c3c18d04ba070a202c3eb080945f60c681c4a2eb063430c9186982b0e8c1bf41df80ee065418881de916b065460a47ef916a1fba8abc18d22ad21a643488b310e530561828c14a26718648b5511b8bea184c321507d8c6a45d245bc07b20f91ee688d87b8916b22d43d88000914f17c432148a3a1ee0202296c52d22f91ef61fa80790a6210f23b7c063226510c62c3850e838f1dbc19840d584a6188c0c683ed097622dc45188a7115e209c42087f30f7a10c40e3811d01a922de25d86630d05225e45b8896a35707bc04c51a985ea206404451a7915e228a8d2c22f0bf2124c8c2506b85f21474835916ea34707fc04c4287831a0a1a8d0c6830ff2209c453481f9186207c1af516b831a45aa8cfc6a90e3d46760168086a3370b2427b80fca3330bcc8b7519780c61884899443b87ea18a4231843aa32b065460a45158e1e0c62288c5110a9a14528c9c70f0a71107e1f9841ea32315742ab8532a31f44841e5837304e5)) (q (ReplayFast.packedGroup 6 0x4b062eb83f507e64b0411788dea58333b46788ce10bf206e40f281e7196e33f4018845300b6458a95fcd051a0617c41b383790492339c0a9836f02aa338c13a825512fe08b46708193214e009c67683f519e2019c22288b092ff054c0aa898112fe009a95ec22d19c14aee0aa8153214e33b40148043196e114c3218891228205540a8924101ba3372371c58907461b8a95cc0b102b94ade0e4833f04154ad61fc83f50a6949fe266856d01620574925927e905b205441652b38ec64ac63328566881b13642068476a55f0b84952527f8ada49fa368c6d10dc217b2956c5dd0ba21baa955c47708de18a483f52a98aba155c29b4fe585264aa272bcfe51cae111c7fc52a9839209da953c3a90ee54a0e2c89282a5430e1414092a0a54b182c0de45438cb61d42243c543090e13ea951c3d304f71c1c2d7878284ef09ec1b68276a543084411b529f89c6209294ec1c906314a563469294a53704242865299a37a09d294bc5ab252b0f4c84952938c6a0762948c6c505a14a3e27880f0a51b0e74837528b8a9a14da943c5af219d088e11182cc84c74a1c13152898e121e0a943c7df10054a1633885790ed14a0e1d4906ea5031a34897527f88f6125a93ec6d70ee5074e0e99120a4f7069c15682e2a4f30e9c9375277834e0b8a93ac557094d49ce087850ea4e320543ed526f8b0641ba936c609083949ae31881d8a4d313b407848638faa218a0b7c5a501a605ba933c4e90a69499623d84c2a4c701cc0135261811a083292fd033098509864008260a4bb18cc21b525b81a616943ac867f0986214c42b87af10461f84462816f0a361de242ac85509794966274850aa4af0db4122525587f6428424a80a9048d215642a8778a4a70f1413c42c18546207a11cc2c1047149461c585730162493e07d815ea49b057c925c84d0fa1492631991b6a48f182c0db52458906159a0dac04d03693cd60e482729c87181c0db4e3d80f210e271dcf351c7a019c0328e3a9c7b3cd472180631c793cd602b805900b63cd2921c607008606e28c4c46323111f068fe82c70f81490602a8080a47f03b4853523d8c46070a60ac6eb0dca0aac60a523b8f6e17028a2c073228948e61ea85b30f0548de2d58782a46b01d48d945fd89ee17f24a5c51705de252a919d16122f943be03990eea46301240dc521188aa190a40bc60d2421148e40b8522a40f0134903522f83ce06ea356c37f0d5a0ada916c60d00a24752915c1db207a0772914c077060a0772913c04d0c160b840dd522590ce147a911c04b083514be297907ea44317dc01a521f8c1a0144210521d8f1a2ca290dc617089a00bc2fb916497d745044488beaa433178c2e986eaa42f00ac02a8084916b078c45a52158056021a909c1f105b606ea908c051083d03f607e81a2a41f09748a9520d847e1a7a905c5f522c905c60388170a41318142328880a37f013c8df4881809622028ebc1e723ad455e30e9156a40f07e4303920585b206ea8fec2c723f9480e8a08080a40301e43f651ff8c02100a22fc62908bd47f62ff81a2a3f7043c17351f988fa19a28fbc2ab062d1f0640d832e81fb1f0407e445f88be0bb28fac63703b547ce201905f0c8500d601a822b21c547c601d82c5034547be03182f322f921be430886ea3db182c0dd51eb85560f2c18b51e98a9614da8f3c5d1213947961cf9050a3c7048c07851e183f6010c03691d6a3bf181c0dc51dd8fca476e4458642a3b30b1486e881b0665475e315860723ab07740ed81bb207a06e28e9c60d037547461b68248a39701142338098a38b18340dc51c3847e06e221dc06f087546a603784630131468e3f2888b0c811f063e087e8a31f01142348098a2f70c7c18c82f317ad12ae40982fe894b12942a784aaa2eb188c03380e322f6070a8a2c271222318c484550ef84e243ba6b7cd6f1e5d3cc68d48c4689ab135476b48218ffa208226acf311ef612cc26a50fb85560b8a83bc63503b541ae399863e9e633dec79884d589aa025c55e4f79843617b27bbc5090841087e050821e9eeb17e404e8037045e02cc83b84029e633dbc0378f309ecb12348704f5f879e0dfa7a8c5830ed53cce03191749e6312d483f862f1f013cb641287ca9e5715fc2864f018b021282639c5f30e7a1912623c03722892fae39f85c08bfb17f4202494ba2fa4584217485b86c20c72420c0450ff3181420e46218c32188c7b844ff8c4e1d1433044d59dae13548d584ff0c4200fc09d8f7b028a2294420885b09661fe242dc4d503fe3dec09d84ff235618840a2803f114a21042598bea90833dec7968f5f1ea20bcc42086951eea09748e18c73188e0f2c4a548419ebe3cb47a882f31eb2094c58a918f15d5135676b91ab09fe188401f8f7b1ede12cc0308f7d0c2e10b4420883d10b6222426a91470c8612147b485ef083935be28e8f8489ff3dec8358ed70c4200fc09d8f7b23564444302841f083a161c24d88a509fd312e625811d1875252e795827c914b07bc036809889ff3dec0a28f61027e22948d184ff1e011df62aa85be89ff444427f8d6f1ef235c48e185b312961df2452cf7b028a3d8409f88a51e030ba428785550b7e3d9426784b316163c041648f76914b444427f8d6f114a16ac8d18d718c4e1d048cf48a59ae205948888f2f0b6a1df47bc88a48efb44448d1862710fe) (ReplayFast.packedGroup 6 0x2cc82e822f09123482059c9871b9d00d6003822f029200a44c6849119ea38040288f7b24421f9c3f5880922820a14127893b248234a2003c93d01ca05242fd80350fd645043f387bb045e00a44c580b3000e02024c6c22f06ce0de412485650aa6129c56a498b89221a4c6fe493d81ca08bc0a4802906ce0de4124856502a6154c2b081551316269449e90a7009a181c0d681f9095226344d384931b6635fc02c80810f62038c0448de10d521d0428686ea934f053c5c18c230aa615846a280fb0a1a30aa4c6c5530aca12a41b3814f0ac21dcc289898d18462e0c6168c2b0d8a03ec6a649a5845e03941b38379049215942a989a50d26129c7bd84911785269611780e506ce0de4124856502a6154c0aa90a709522f0c4c6c69319e9262e117836706f2092455781e701ca24f6117893c930f124c7ba493d8d260d9c1bc82490aca154c2538f7b09222b52496c89b1072100a3dac0dd04f112262498ad481cb0de41b780e520ba09e2072c14906ce0de412484891316039449e898d19821ed44bf8d648f6b122449e898d19820d9c1bc8249029203944c5802902aa05444d2908b134e1ed440489871259269e00080290aca156c2a985610882020402d80571ada353c0969090934b184431b862b1ad635cc02d85f1089a45924c6ccf706ce0de4124814909120394331898b0bf606843f38899101219d4144898b06ce0de4124855b06de424c3c68ae29313015c8c0493d86ce0de41248149091203944c5893d1276337412b8093177d24f62a9856502920114254836706f2092424480e5131605540a8893d03421f9c44c8809234a261c06d8d20930f095c142493d808a05540a88d690926307c12b892d81b6344a072c98b1aee2abc2fd8d05005206843f387eb0f76450441c892d008a33542b2855b0aa615840aa81512482039469a492d9a0a00a42b2855302a212a46ed8493183e2e84201892d01263352496c5650ab6154c2b0844708a2114c0598df51c063884065845f1a6912261b38379049215940a9855302aa429c25484891bb63414249822f15a9237e31581da8913154c2b2815502a6429c2548149008600a41b383790492237c4968ced196e17e42448ce303b6184431592bb19f924b61178aae91bf01340218029035a237c496893c92ff095430e8059050a43ac0e1493d82aa054c8538dce925b08bc0a784930bf2469460f8b831846226c12a88390806101c07d8d3d1976079c2298d4891bf010c0aa8153214e00a46768cb70bf2122467181e719fa184c95d448982aa054412a861d00b2070c3fb914101ca490466e414986ce0de4124815306de05540a484890326066c85389891366009c1fa88df125a08bc9608d0519da33c467192bf04ea095467e81fb0cba32dc22389a4925b0fd42a9856509520de40a7836f1a0638a46eb8df1127a09d46c68255134e02c4496493d8c3600dc0f281e719a23874223805b2415237e1b38379049212240aa81530326237c013448982920d9c1bc824902a60dbc0aa8489131a24f413a8195004e262c46f493d931605540a8897f127a38a412b80db1a6524f64bf815502a203940a98155130e065401383f31279262e4c592bd1a052636244814906ce0de4124856502a60dbc2a9815509520fcc013819504ea24ec4c3897f13162634681498b845608bc6ba4987930e095c1298d90930f15942ad85530ac2345412a8d34927705540a880e4891305241b38379049215940a9836f0aa605540a88dab19ce36b46b38987046212a41f98027032a09d46bc897f04ba039468c414986ce0de4124856502a6154c0aa8151029236ac67389b31ace08c44c384a907e6009c0ca85e1127635e44ae84890342367c3f1862300ce038c0e1824f01ca262c0698d18930f359c118815302aa261c24884931b46366c1f98027032a176465a841c9367339c6d5856502a6154c0aa8193214e009c2548d9b092623fa4c6cce319ba3384129822d12fd26260a98155131905260a4836706f20924961815302aa2624116822f19c2064c013822f02aa054c1168ce1214e154c2b284a919c60de41b7905d04e633744d982530ce2269a4d9cce306f20d9c1b7855304e63374129906f136526360dc81930bae009a4c4c36706f20924961814922d2154c2b284a920ba26324c3c15302aa261c4c4802699eb33d4248848d19d933d667a84931b9526361bc815306de05540a8827312fe24f4013898b12764b144c3493d82a226344c4893d258b034c690849319b945a61b383790492054c0aa83f311b6009a65ac46508ce081c4ae414982a605546818149004e064c6ba822b06ce0de412488da8913427422e845b040d05261b3837904924b0c6c68d030cf205540a883f307ea375c6f880370c46019c0a48d750456180487184890fc505266c683f51be2019c31183f31bae00dc2eb815502a206e40a48e1d03f6334422380850f621226071916b22d105266c683f51be2019c31183f31bae00dc65a83790292053c1b784450bea4b1441c8845080a100c623842d085e15cc24484e30b3a208c42984c30192094c139892d01622602962c0670c4605540a887f7226645a60e191691a654b0e0a98155032a009c1f983f50bae4b0c6818dd71be200dc9628d75037207940f38cd11c3a114c02d92c78c2e482a962c22b11bd4b0e960822d11bd))) (q (q (ReplayFast.packedGroup 6 0xc069388300a64311043225293841a08140369114a22301b488841d78e1248e203bd29320f6075c03b8538910f16cc1ea8886a63f0e8c864531d8cb61d4a98dc1cd04e94c6636e9317821e0ba298ac62d0e514c4e37886790ef146061cf918105c532ae3c88caaa6230c5c0928188a61f196423a530d8cf244ba985c6d7209906be36d81af05d1368e06386851b454c260d682e2a28b06b41744887910e45143c3530786da092a982ce0303114c0e32f8752a60304ac21a8538a5ff15342ae84a8a5fb196c34e52fb851e084c1e9868d1b5a4ae431a905aa5f3152c93a52f78ec6085c1bf52f5873e06cc36d82e4a5d74bac2a1458f80d2026205dc0bb0b1d4bce8988162a5e31b3417352ef8db6194c3a952ed8cb60a7a975c65b0532069c975926122294bae32d8299034e081212dc35d04b60bf2950d2a125d31ff43e852e789b2487a972c1df04114b8e3ee902d0fbe20044148d9aa5c303246cf52df8362443a96ec13b08e54b6e03b81daa5b31b9417352d78cb21c243a852d58a96058a969c58724794b4620484a4a59f138c6f5488783be221c0398d9ea28b4514443807702e54b3620592409ef30dcc1b283791ef14b2e1b9836505c94b2615786b4a58b1b6c3a950c1855e1b3486052c3855a009a960c6db0e95098e86c83bd04c54afe45d87688b1f163c0b1522f8e3248ba95ed241001a011483f8474a57309d495c82789ef3414c7bc837ea3bf01248ef52bb8cba1a7295cc07303b94abe1e99084a54f0fcc1fa846ca53704740b352858baa1744392527f91321f9a939c37f20a6085c2f642d5873e0b52931c1b3048d490e81783dca48311dc236806f20fd48f620484a085ab091416a837e8f0f16cc1ea8786a45f1c4c2f6522d842e47e2632c79718c948862d0816ca4370ecc0b652138b1e484a90bc3a501760922909c3a5017605040b1520f8d1a0a3c34e4dd38532069c6e982e2a417085c3344cad8f2e32b28e1c0492385480e08e91ff8b4205aa8fac39f034e0a646e982eaa3e3157425051cf821e14428e2c5ed0e1a07560ea8314a3030dcc12546bd8d7a2212386c7030e1a17b28bcc6590ea145ae343868b0bd93dd62c68f749beb0f146fa4d7383ca35ca8b4c619114d121e29f8486a2cb0e4493f4f31889e3cc249dc6dd127540fe2ca903ea2c7184c8ae4d6b8be635aa6b4c5ff1ad133c602d8cf0a2a713a494d51298b1a12a2882c059241d1d6e02f916a8d4f1d6c3534f3587223cd26ebc3a31bad371e1ca8dc69af301bc6bc5101807a47fa87ac067247917f601d85fc8a5f18bc29750ed87264a12866c607245d21de0328876a123440439787371fb135de3048d76a11b01448e2505d873a49ba826c591254d40e60fd9242908311a4420502580f642427bbc05122513dd63ae849921ea41ba79ac57b257114162bd8505257124ee155811312753be60e491209c5316ac1e787829c43160426d85be9c3b1b742874e038d1a031a700ccfb19ee159a6fed0cd02d537d614a904d07cd37c61e58f349bd711ec2b985489bcf152c2aa8de18dba49ca6edc125079a0c4a6ebc6d70ed9374e1b98363034e09126e5c27504f2027c9314dc78afa05726d9c7070e9936b61e9868d0f0136ae2d287830efe0eb433c925f02d9369638291789b470f542d980c70f061a248bc4d9f87aa473a6cdc3af050208441ee835f05e30bc412f4d9180da42326c6c6630d0135fe02c91529af311848c64d77809e3dda6bac63503b935ce0368635245935b677c87391de535ae30a872f0c8935a616581a29acf003484e4d65a1da070a6a7c2f3038935366f38dcf088637f26a4c145040920ee300883a9a8b04ec29b4d3d807a18048714d3580e6442a699c01d220934be30091f09a5317d4692c6190c8534863db911a9a3317d42014c4b88da02625d1c25d0976312c5d140fd8bfe0b2c07e4d15959a02c45814d139106438a41dc03d23fe20ec681c7ab21c533f61bc8367029e055405f80c319eb01241224cf1888e10b2676c03f017d09ae13580e099cf484c0dd8ce385b2143a670c5a702d9337666a8b3116e61e445bb4cd599aa2cdc3cd8b7a99ab1e4c3c78b3299a301ec8fa4cc1a04a2a2a65dcac9158e1e3455b4cb795562a6c65ac78d155930b60a78151031130ae3ca8ac698470d1c1f34bc586260bcc5e24c1f89662bba5e1c7070a652efe81c8aea974314dc8d54b839b9e382c2228de693670f6c4f049a7858a2aca4d2c343025a1c3c18b498d967229fc0588ad2931729cc55d80b1155d261e1a58202927b1b2435a48a380b2228c8ab493b866e0b9a449c04d255d1ece6e784471bcd15960588aca89131ecc040437580b6486a0a4c28115a5039602d842e816714dc83f40418daa1dca01ac62b0cc1001e6d28e0f02920d9c1bc8249000e15842a98045008214342b284a9008633dc1178035092630ac6a2814f17060d9c1ba80fb184605141714035808a373a003cccb19ee03940a4802906ce0de41248007006a02cc24487bb20ba34ba3ddc05b0be211348b1448980b600a424487bb1ba601446b981a124061faa3ddc447130d12262f8844d0c2e224c90b40b3805202cc1178deb09121ecc4038285049e24ec9208d24891317c42b281530ab6154c2b0815520da1f940d08d6d214e371c2498453080502ce2b285530c5e427422084590952) (ReplayFast.packedGroup 6 0x49caa1bc85f09f150d627787110a6d2e562b785710ad62e52a19c7cd02b950c633888bea85f06541014b9f8f9a3cd25cccff72012113472a42eb86d60d841754b9797322e7c1928b96a85b0f3c38993c8a85733f40035429800e159aa13c06f284b010c04c54238fae05aaa10c0430b1d3d7e3af82ab1ebd507e30486e4a82b505454d541d86e60d9417544ff8c0e13faa0dcaed05022b52a05d40b156d4b0e82992c306fd3e7612b82531f393eee12e8fbaa83317742e886e485cb064c0cc82e4a82f01c40348146930f069c4c342e58bd61764172541595260a0454a54139d4208c47ad54119f120bcc79d540f85ce1aa496cccad25b1502ea058ab0a81b165428f540b85022aba392c5e90bbe1c92a04d38b21e2480aa03c019001a04520b3c3bd029a059a9c1c6cb270550062f485d70dd54e862c493a08447052c07d8223271520462c490d50ee50b3607d82cd27150966361938482cf40b4408881f02ce096417d430386fe0c0c139433987360ce28a9c60b0dcd162e2c59152a23b447477553d7a7ae50042f641af869a06ba416c3af10594e7e007939ea80b003c00680dca80706ec00c85d5056d1c9e3938782a80334cc01180daa7ff1b4c3b653fd858e0b147845247a48e1daa9fdc33b07cd4fe635882b6a7ef0a8c938c3b924e14fd61ab8752a49f0e342bb924e86bb04841ae48218dba47ea07bc14b01ee20840af40bb874a02ea2cfc3bb0b3d4dc635b9384836b491c3778f77036a4dc29f9d2470ed94fc61ce93bd87864ef29f7c2a327094fb61ce804085a30e0c1685145856245129f5c70109de14ca9f4c25105f51abe31986aea7cf1f649f2c21107161e929f1c38f0ed145161a08ef890031f643ee87a510020a848a2825ea4870c8492153e1874e0dfa9efc1ab048d20b6190882ca7bb06ac10253db86ae196c1055385871a4e129ecc60918294e169c2938aa7af008400d80da803f007c00c80dea7ab1c1c8aa53d3a246143a160c3b705814f461db82a30fa54a461c6938b20c24a429e7c6b309e20ada9e6c35507cd4f2e9bf876ca7930acc18a42cf85460b3a145c28b03920f2c82d42678ea2099c3a95361803e004405f459f8b3e4d829e3c6f10a714f161d390c8835306a4049820ca787064c0ca8204a78306ac37653bf8e1e1d429b3d36714a94ef619e83e680831624020538581f64e129ddc0df02e546be1f691aea6371aa43909057263544a61f983f726ea44a29dcc021002602f29dbc58d27514ed61b28d34a767136432e86a48577081415d820a85a704946cf419b83360b4a9d8c6a90e4142061e2829121014ebe1e28291275b0d4c1f353ab853a0d449a553a98da61daa9d3c3c306730ce41f353a58c5217b29d1c6d50ea54e8636a876aa73f003406f4821858a0af4410823281ef0e2c07b539d8d524ab439051af80ce46bc87a53998782169c14883c503920ce49cc87df118e0f9c1b18365062a4c4c13a539b8cbe082a9ccc33905220f042d38ce102d6032408b87a98f5237c29cbc6790d394e5613a833f0f530dcc77c435d85623be2111c7cb0f9e207c407822281ef1f2c3e8881f0ffa03da15dc043254903de1ae82bb046503d607a80f70f514e4e10990512723091402491bd8c0e06ea886c2b30d964432132c26523794e3e387812d0a2a334429c52d189b24b42418d3690aba128a416c82d10614a4607d9290905b20b41ee538d8db21d4a9c5c38d0aee03ec0ad52038772480a9c4c5d10dcd474e02891d2859b1f3c40782cca4e304742d082ff24e205aa9c3c6030dcd4e1683082d0a7071b642f653818abe156429a48bf8afa0e5445f8dc6a6ff0924122937d809247b29bdc021002602fa9bcc3f907e6142a023c049008e0b8a11ac385046908de1c28236a46305849185377802e00340605067878a419a9bac023002a02f29b9c5a7078205aa670c3c119c14dc62c384a90aba144a880c44122014dbe2198474a6db0ebc1ee536b8c0e180c17453698812420a9b3c9f70f1a296a9b2c197032a09d274ccfa51eaa08c474c4d3584f234d413a536380d2442a0e6c1cd04ed4d8637d877882670aac36d86cd238904be099812f004d42261cb9088a5c309e413990a58c620772657c3a324f9323e2c390a4991b323c6464cab822e4b82646ccaf19563232647cc8b191d4c2635490590dc904461d08111261148c6656923105c54a261e79288995b0b8c30582e6991f32b46474c8b8f1a322a9afc7df06bd4d764638778a6b70814106806d21154ba69748236a28b06fc18a410b821645129acc0970cba082a9abc04b224d4d563848316a6a719643a952ed8d424bb434d47878e4a1e1a9a8c6330e414d3e32d86a4a69b4ba411942f18fb21f743d2880105e122fe3ea88bea6970f241f353498c061a6a9a3c6890f014d1634291f8a68708443e953418abe1544286533f8dee4cf62718dfd8b4237f299dc213051609120e9c899111904a609481d285af0dcc16b8244a4af495c1f35339878a0a341f3532587924c926bac53900da35d281dc39520754b2627787010d9a4b2299bc13f05c54cd61cf810701754cce2b0855b0a6939462228e50a6630aac189532f8d12031a45fc8bf0ed14cb609d820285cb1b94172532b8c4e1c82994c4f30acd322e3c48c8aa64f0aac3848314a64b0a6c1f3507780da41da991c06d03b9)) (q (ReplayFast.packedGroup 6 0x3a0e32280e303ee07cc0f287630ebe3a0c09d8e930c32357403191ef229a070c8ab8dc31b8a093c7364e9383ca3622747c62f0d213a2639b8dbe9d0735ec0718d991e6604ec6a9464583f607940fb88890c8a383273ac13b062539b631686909cd31d8c3b0819307e618342f64d2983f63832613c24f0d2119163b1856306fa15642a88193184e0fd4322860d0d5e36fc453c5c10e6e386a322c6451afa34a46da464587ea1d8c2b1876106fa15642a88193114e1abc2f686110c5e19146ee8de30e6e42e2322c5f52236191439b8e30914f182c453861922763652453c8a718e638b26a4c6170c32360a613cc271bd133ee39f912a984f185c3218b818be2384247ac5f50be6377a2fbc6230eb60dd64418d3c82bf1a4c0af84db19f5057e0af84db018638d426d80c30d261a5c26e91b511ea0dd403485f71702352475e8e971d6a185c2fa8643184e22226a4c5f101862e0474a86190c86222475c8c2781c643d412794a2970301a42fb8c288c4308b487145f7a14235248e5437591ea13748da84db01860dd434985f71cd630a4022841d0c1218842f78ecf1d7a3a5c39c8617229644ca310d1b51852011420e8609214217c46138e830c4244cc5c08e9098533ae42228eb2984f17c48da822d18523a4c30c91330fe21f9469e8c271d6130a630b84451d66309e022841d0c123a54764913317031ce48a545f789b6030c26e84c9185217dc7348619184e190c736888b045a1f945c04e698bee3a5c749822d0c2e47745c04c2989b613746148e971cda3a3c61390a10bea3ad2614c5f118523a4c7348c2780be309a614ce6b0be2018474a8c2784a6359247ac4dd236a136c06183750d261eec47a8e751d1a185c06184c90bee190c44587e5170208b47624b81984e2e04614819f21c634f423d857b071a00e492684949ceb1eec75e94af1d1533de1ed828291eb1eec0368eb9088a3b147598045083a472c20d860903d615fc3b587531d921d9c39c8c2f109f08b474647bb80da010c0f2809886eb1a5c750415f89b6030c34b8ea106ea136c06186930d2e137426488f519ee39d403f80c315a62cec59c8a7f157211ec1c882072142057c01887bb1d89057e2bd84951d6a213c3dd87d5005a057a73ac4db0d2633ee0618ec299ef113476148f589b6030c34984dd11ea3ae431791b3086e005c00690c31d86114c2d48eb319f633dc20d841d0a0239be304948291eb0dd403f84db01861a4c34b84dd099223d447c8ad316762ce453f847b1cde19c45a1858320de41743b5836106ca0e8c5938b0105022ae457582070d0e1a2c139889321aa48d473a80fb167939be2bd8497109e1f5479a437589b6030c26e908f1d72136c34b80c31d42137426d86970d26030c761844d06ea2ae45698b392962078c74787bb0ce200c40168b431d1239bc2c191bf0ed552c62268b3900fe083485094b1164e52cc3dd803107b63a9aa59c3db1d5d52c6226905d168619c476254af845a2b4aa56c349213544ae2fa84452255322e24284db191619caa55c6190c8952a63a09124a94f0b643774d658c3235920b3c3b307060a8c1ee8167105152962d383bf21b219fc9aec7df26b949f61d1858324f9101e3008406a6fb0b6c9be52c780624b1a40cc81922dd43ae033825522ae43ac14154a382fa0382a50c23f211943fe31190fea93f00f48fe5065807a4192a4ecfff0ece400a7e8cf7b1fa23c2e1658f0aa93710947295491a9223f52a4cc36106c61ef48128312a92f111c7b454958b52499aa49c57f0efa142a872d4692319101e87284069f071d9c7c154918ece3f62a47c7671f3d495e1cc9256a0cb4194203548d9fde1d9c7f5548b9cba1d9c730548990d616e2a43c58122be16faa42c39d0ed9520e2bf9030a9030d549a9547fa07643c40b5547d85560cd48fd547b873a4322a3cc6f3202151de1e98780a8eb18a421b54518ae251442b58a8527422a2c2b4928d0f3629f2a39c0d324bd237e1c6815a80e701cc46f5327866e4c9aa38c29b0d39322e3c58c8aa8df0d5c98152d7866e4b5a9b2c3a727fd4a6e1dc929a86bb0cfc1ae410b8696042a49dc3a1127535a601c8d688a5f01e42974d9b86f20d9c12448039006366a6e5d3651b95496e1e0925aa2f7045c8bd4505872214121ddc3bb186d50cea1987d898830ed41d883af18813eee726844f1cb53b8e7ce8edb1dee09547714f9d9f3a3eec7c45319872205728c9c12d23250ab61a7931882030404156546d8c121082a35c5990b362ab2a1ed43d152951a600b800d0179519e31b85eca8cb08743345463a8a6515672694551cb510f62e8843ca8c315742a7850ea8bf016446154578326515a96fc39f048a4b7c12454518ade15c45465441a8821e3ca28545d88a63f8a47fc8ff09a223e2a24c2552891516e025841ea8b30e1c0ae5453a8a63fa42238ffca8af065c1225455888a394aa29c44d08a63f7a63ec56d0ad631f2a28cb5309a22d12156c4f10559513e2b6856b169151360969330a897506c5945441a8822d02a24c61d050d511e302841e991315bc2b58c88a88b3cf47ed82f91f19510e5718afb05022cda5c9c5710ada15ac5c942d7873e0b5aa17c193285d51062688b4ea87f238414088daa3c70aac1e78312855b0ab48f1543d95ce480c579543b8ade15b45a85439801e003406d5273873e) (q (ReplayFast.packedGroup 6 0x1c602c8509038a07c40388453089a369c8ab8c6e80e314240e287610eba021416d91530e5603b403888ae81db00c4076408580b214240428639112245045d0807180b207140f88509010a369c4489141242a22248ab91331afe093c6ee8d2319de027c3d8914d1aaa01c432291751b911ec66ee87630ebe39b46f1463991ea3492076c5f50ec21d7416d860b0dda454c27a872b080a417ca554085838a07c46d380590a1218640e281f922ae021407682db05b238bc6a585f3005a190c3dc917e81db01648ab860d07e618648be82ef0ec6158c1be85590aa21d7c0c980ed1c621abc6fb80010f62450441e889121fe170428b872b0e4503b602c9157226634dc73487610eba1bc48a686391ac201d40768d09242a45044488d6b0b8238bc395915281db016404f8e2b214e45a407688911a9645048ce40858a12071430c805922fa39a43168085000218643b0875d0f62450441e889121fe1704321872b0dee17cc4d98e32810b39a4316862f22661d843ae8d271bf645346ab8085228222446b585c11bf21cac4d9c2db22a502160388059242a0214679802d013e48fc6a1494b85b23dda37ec76306f60dc43af862f246a09cc3484509838a07e470640838106100a0e2c5091c1a193c0c9860713ae07d44a58dbf038a07043b187611cd217b437e8dc9006234a43b0875f136631dc65f8da09367360c6fd808b0fee45048bf46fd9366111c37e4c778e3e04b439049b38ec21d7c6c0862318ee378c4d9871f0e42145c1778d2922de458407249b39b3a0da41b8865f07ce34a44d94c7798ee36024a5c5091b7e07040c98ccf03ea181c3278e6913ae332466187630ec217b463c8cdb1a52188c03387610ebe331438f894b0e4133166628cbf86d20dc432f83e7136531e66618c7786e20ddc37882f5062a196c39a89da93af1d8c3b083f52749142628487ee91871214438c049047e445a284c5091ba2230c22985f510e2450444894ab1b1121c64388d8891871cfc6df487180b22e823dbc7630ac60df42ac85511bc637241fa86ae8a1336fc43887ef0a121edc447c73d1c291ede6df88710fde1edc284c88f0a12230a3dbc7b713a717c42f98e2c8f6f21c43f78d89089a1edca55488f9b12113402d8e690c221d7c447872b0e6e351c70d802d010e1ec4071883d22de10bc1779182911f223c0168d46911f113402d888e9187108c30680510c760704210881709b211d245ec5f1117922a6015802d19bd21c630683f3038218ec6df87630ac60df42ac83710aa20ddc0c9887119863324357831519b61cdc17a8e690c5e335c2ac860d03260fcc2a887630ac60df43578cdb0ebe42a2447d1430b8121c67088dbf1bd239a42ac860d03260fcc2a887630ac60df435785f10c22386c6c487372296022a3a5c44d0f6d1bf63ae875f0cba196c50a8a170f1228420e2c1c51b7d170e2498402838b274c0e285c28c2b1cd445445c383ea38320e2c9d3038a1d2c39b86150fde0a6444786410b8617c46c782f501161fd443887770df9223e39b8889111e2244071881d2282022c6a8805705ee0cbc5d082b91eee36023a5c1c50c2a274c3f786f103ea0ddc1b8831305320a744618d511b26015c17b86971b0a363c22a89d70be2190c3a58891112645048ce8d3e918701644618453089a31be6f48dd11c2618bc73447ef838233320e2c9d303ea0ddc1b88313038207146668d890fde18cc70d4ba188a6411a3f7c05907ea1d8c3b0875f032639a42f685ef0c161fbc7068c6f17421ca2637cd631c661cf46a74ba180b21d842ac875f0abe14dc390872b1a9e35723f7ce0d08a637420e2c9d303ea0ddc1b8831303821fbc7348d291c761d843af8c771742333c6618cdb198e0bcc39085f50e5607125d0cc7718de2e8263bc7610ebe357c6b18d571aaa352439487210a2e1cac2179159225531be1798c6f10ea3ccc6f74c6f8ec21d7c3fa87f70f8e45048a880870a2e00c43948de297431d843af8d8b1b06365c6c087210bea00c439588bc8fdf36240e089d303ea2e843168e2719b6358c6fd844d0fde3cca5d0c1c11c76274c0fa837706e20c4c3af863918de0bcc65f8d5f1aae11349c087230f6e2e82637c5590abe14d46f4875f0e461cac308917d01c622243fb91410fea20742e881f503820a6450781c10b82333c1978087057200a40de4ba18e5632fc6af8d61089a42e2507ce0d089a33324e9c1c10416193c4e949df85ea275e3ae875f0e6a31bc63b878d18f1274e0c9837706e20c4c0e0820b0c0e2e843b187611cd217b41fa837706e20c4c69489d30cbe36fc6c483f50ab2157c29e8d5d0ebe0bcc4ef89d713b61bcc70d49d38ab2157c1fa853d06ee0dc4189875f13a6283c50b86fb1b8a365c1798d629a5333346f484471ba12e863b187610ab21d7c3138729256a17b20e0c1e503e607dc0e084411a5204ec5d0924906ee0dc418987610ab21d7c2af8d490a6a1c8c394872b0c5a36fc6f48d891c22388c03388751aa6455c6b04e838e5619025d0cd2903ee07945d08d491d0637a25d0c13b038211042ac855f17413a3e39f87331b893a0e6c48dbf1c36384403387370112388e2f8914a984f37a42228dd08c8b1d8c3af8e8e838307ec0f281f303ee3a0c6d4864501c637046c581c10276357a0e0c7630ebe018c8f782f322ae18440e08c271c45) (ReplayFast.packedGroup 6 0x1cac31f472f8ec21d7c31a83070e41187e182831d0846383470d8617178a38546e88e0d08621cbc30f8ba31a8d2f163a18084974710c400085510eba157c91382d90a1638545c0cbf317da1b145e748778286351a30fc5f50c3d1cbe6e88e0d0bea10c423990c51c2a050c6a3861f8bfa41b444587390c7d0c1618e842317020c14706872f08e50c1630f831d086238346e885f5060a357443b8845112241aa182cdd1063a38345c084310002156421186f10abe14cc30f875f228e2fd45f788890df6038c8b78bd3060a362231ece11238618f25c0c61f063a108c21880011ba2383474485f50c7e222441e88771aba4b747068e890de21d445f84a0f97ce2f843c58be493bf2f7c5f284dd0f162f82397cdd10bea187c21890c51c2a1cbc31f888b111241b441e81c510ee351c4e9c1391ab926ce2fa8dd0809b0134902494b8e561cbc4578e148e630c7470646158e661cb4712431d8c2a0c743038423086200043b187610ab20dc42a8875f06ee157c0c9894b0de214cc32c88af0a16374470a89b31a8e481c6df8731183230344b986fb0bda2f6431583149367187c02d875f09ee17f4419883d085e302c3798c089297181c00087630ec2064c70d862711b217b2457c0010ec21d7491393410dc918f62498e008c2b000430384310ec61d843ae875f032614f65fa896717e617b43c4864b17e10c766668607084600043b1837b0ec20da42ac837106ee157c021846b0d26508404c806b0f7609f469986990c4e192c29e831d028a0f9c4578d7b1b62277c6cc4431888210c430a863d214234a231ec6150862110431e88171a511bf62b18551094118f637e863d0002013408791bc8dfb18f430384410002252c33086250dfa477c11f89b324121a824d9c615086234a237ec0010ac6154437e908d0951252e30a84310002252c8e98d28929715442af8e1c8dfb0dec2b183690aa2129c34c82488c7b18f430a8431141e37ba31ec615086233342268de88c2b10c400080430c2a46f48e9863d184e37ba31ec431000218548e98043237a18f42228e0c8c7b309c6ea46158862110437e863d0c2a1fbe30890a08c7b10c437e86151b4e18f40368d8900d234b44d980010c7a1bf4734837106f601a4036827300d60ddc1298c1f1ab22f1c25d8e050c4a252c3f749b3886218f437e8e6906e20dec034806d04e637946938d83136636841298def15de189425a8df68dfb0dc431e806900d601b400e84310ec60dec3b0837703261bf46938d831aae26cc6f786070d3217b41398da10c4e094c18e8dfb05f22b9a4d9c63d00d610c46ab806d1b0600041b883771297252c18f82f306262ad237ec63d05720dc4035806d00021d743af83770dfa252c18f83131b123574179881917b61e245ee494b886211042a8855f184e36fc40b90c519c51bf637e86991c191bf631e837100d21564035817300da10c4000837b06ee157c13986fd0fde189c312831d0a7a05144578daf1a3635ec5d18d52915f0dc41bb831d0ab205cc4578d511ac2344412984bb178d22be4a58d171a3e22bc69d494b929635f46cb8d930a3a0bdc12b8c3e92972e8c6e18e31115f14748bd47ef86e20dec1398d311b52362c12981451abe362c1b88377178a370237ec63d003a1d8c3b081930bda181c706463d88820004a124639831a46ba30acdd11bd2110c6ff44318882000421894271999184600085630aa2528425344318c22070431c8dd50ab20fd40c985510ec6158c1be860d0d5e389c3a58d8b0002110440b90a123a618542188e248c2b0ae416d861488630ae42af86b708620b6430ac6151b81184631c84410c7a18446e887330ab20fd40c985510ec6158c1be860d0d5e386a35ec72b0e6e1cbc6da80851bbd18466e88e690c5e384c73486110c8242842428001211a08844458897230a384231ec63907ea11043b1856306fa15642a881930bde17c431e874b0d5e363c6e8800106e20ddc8e9881713a60b6c36e83151b7e386c17a8bd88c73078c2298441199a0004a1341e39c1a07060c9860713ad01c634b86fc800301c40008441211e07046f44001838201c40f181e70fde00046dd8def0d7a182c31c8df88d7b1af403881e7038200046f781e103c61fbc4578d211bed22be3b1876121f236846dd836906e20f9c1ed88f2911f015c5d0400180e2079c0f187ef03261d2c3058e0d1b7e00048a08891111e170235ec8af0fde070403881e303ce064c6e48db51baa1d2c30586bc915f1fbc0e0807103c6079c0c9860d1cd21d2c31a8dbb1bde37ec39b923a914f132431b807b23591ec60188f648e971d8c3b083f528cd1af66ef86398e7a48ea284c8970d7a19ca0e0c1c1199a142403881e71c191426038844d0a1239a431a86390e96229a31cc07103c636fa284cdd1089a016c963407180e236220f8c7610ebe4d420e2c4450bf902163b0875d136501c63f7850900e2038c4448085089a45a4708408580e2038c44487f72282142430c81c503e21d843ae86390f620fec04282db22a61cac6ff8c6f08aa42e2042c60d07e6064c4e980848c7318e43d8c0591742374231ccb810c321d843ae863905b63a0c8a946398c72110422c91691be518e6306837b06d215442af88171102143c124894a81db37e43978dfa810b48443b1856306fa15642a88de51c0e1abc704872f0c81))))) (q (q (q (ReplayFast.packedGroup 6 0x1403f88a7010900de708808b038200140428431006e01842f880831b3a360402c80ed1162093c3228ddc810702147088431000a022c0e080610f6241b444591691b1100de708808b038200140428431006e01866ea8d8b006217e42468059010500de7088005010a132437e843100021d8c3af85f100c236048b480ed1112093c0718037092233bc8e188710ba2348c88286911bb9018621880051c2202143d8906d111645a404581c10a26170201bc00500fe022c0e08085099211dc04284c90dfa10c40008be8800b021426486fd00c210c43b1837b0ec20da40c980050c0e07046e48cc9207200dc6f98249091a050c6fb80e5036607120a1c7630ec218942f6875d0ebe0c7201bc00500c207046649039044237243038085086200048e18df319e617e42468037106e22648c286951bed001604284c900c200040028cc91bde010c0a18cf3189601b46a481d28287050c021808509921bf4000823f26ee312a0e9c08500c23cc46e441c5896a349a0a1c0850167132435240059c2200146668e0d1ba2064c059874b0c1638540c980b30e96182c2af85510a16021424684c90dfa050c27b813f1a8d050e0008bf88167384c042848d0be236240c987610ec60fd431785ed0c16021426486fd000215443ae855f0c3202cc18f8bfd0a161d4c5fc8bfb0d7e3852059c1930ec21d8c1fa862f0bda182c042843101664384836888b0c7e1ce470a40b3807621dc6df4005999a3744059860b1c1a157c2a8850b010a12341f586130be2198c26486fd08621d7470a80050802286c651883320da1e7c44586b922b9001624683eb0c2617c4331843109ee351c0a18dbf0e7a458c445906d0a1200147b240b39c1a010c0428679099200040dc920d008600040dc82210be202140308431032602cc3db8cef0d7a12448b181d3230902ce0218001037208842ac83f5032615443b1856306fa1abc30985f1010a10c424691851136225c41c888b188e45744a58d0e810b021403080b30a7a37ba059c1e3010b37fc042808b060e3332045c0611bd102160308de9010a38442f8808b1c261d8c3af862f0d22093c05984311b1203b602c8d64811702146ff808b0d2e384a045c0851bfe00041b483710eba1d7c709807109ba21a2042c6f91b4e37fc37c808501da19443098e11199a071483682d91c2217c40308431032636fc321888901c617f46ef860b0e961edc0458d808bfb10c40188d191c2a182c31e42d99bfe384437c8085000236fc35b863b0eba1cf43b38753182d071630985f10862476a042c0ed0ca2184c70885f108620004042888b111241b40718da7038a02cc16c8cc719b200dc2fe8cb90c2a32f216cc1c520da38442f8843100020b648828d811b2a00dc2fe8ce51a7e185611f94a685b3384433c906d0dde07142f884310002185439782d91afd1cbe6c08d17006e01d48838ce48ddf17c4218837b06e2093c13e8d7f1b0200dc0188ce51186346230ac5f11b2a18541278d7e838b00043b0875d038918566ef8d39006e01d48838d0a85b31d743af8767183619fc60240859c2217c4218863f0e560214708843105b21ce471991690e5e365216cc72b010a18ec30a40ed8ca2184c70885f100c210c46e48da119921cc416c906d111645a431f8d830e561cbc04280ec85b310c4000803719e608fc9be86ef1bf20b642fe8d428e6300c430985f1086200041b48377228e222c83680371a3233cc242823f018648c4377465180c237a4183c0010ca102ce00085590abe18dc8ca807b116a0c1c05946f98c7609fc9cb4071a11e01c2328c461284d187e39586150e6a02146e045138e56362c39c873f1b2a02146be431d941a28a451286590f12288a0d9c0690086443c0ba910a81cb325c50c873080c3039437e843100020c746e681b31a82489c29e8dd50c2e23d42898cef0c86222441e8061229e348a030c06109664662289c31d000206cc6a092271bbe03946e686fd0eba3764248865083670c746ec80f301ca0c746e686fd086200043b187610eba1d7c0c9853d1baa185c2f886431112187c4b38bf317d219c42488bc119de08fc34f81b3174643e46f186f91b0106ce21880010aa21d742af860b0366144c5c08dde8c3f14f430f46f9907a038c1f6818d22de43fc37c86fb0f3e306c3358bfe8a7b10c400081930c0e14f2434c3e7115d14f63b187610eba1d7c29e86590c9a17b44bc897d0f1225ca3aacc070de63002398c64d0bd919463b38bfc863b0c740728dfe8b8719642364037806e170a18ec31d091a384230fc0e5084611b218ec00101ca1bf43ae8bfd0ebe2ffc4b4843117d2108c3b18761032611b430385ed0ca21e245fd43058cb24a9a0e2c60b244e0b6c9a086ec81cb0c7421883050c3e21a43988dd11b7e386c65985f30c2e1adc21187610eaa15643af855f18e6222c444889120da038c41e9141038a03946a38ccd136636243a9904893673ccc4e948af9826283a447d0690b7121a618e8e0d1366187c457888b20da277a072c617006245cc44780e519e2100c271859d08f615cc4344ba3907a038c3b187610ebe259c5fa85ed0c6a18b46c08ddd220619fc87a49df886200041b483710eba1d7c6e88dbf1c2a182c9138d470076100c31e8da707ce0f6c4ef8be68c7b00042b185590aa2157c31e48af8c2e10c470a860b115e) (ReplayFast.packedGroup 6 0x1cc8c2431d8c360c72144c28908820fcc1fa8b8306fa137a199cecb0a3a3a02144c3f507e6309c7064287805e0fd40dc82871f2a07ac7e581e91f6207947b781ef1ffa0f6c39f91d905110a1e1fa802f050e05147e5428787ea0a1c7b781b9005e0ccc1fa8f6f07e63f7c1ed813b027e3d0c78b82f31a5e0b1440d832886673ec40ff8ffd027604fc7a18f171e66220c86e4289827e3c5a143c3f507e63f7c0dc802f03f63ff430c85f503ee3f2c09d8f431e66076e07188890e7e19020dcc02f0882007400a809882ef11147d440ed9f6a110c7d4408587ea0fcc86d8f7a80e73df4116901280b708ac762403180623f8c2229008806311242218fe8805f0fd41f98d290a1213dc04287b328a6016c349869908ca03b4289802f12de00c42238feb1fda17ec116861b0cc601cc87187e30fce227c40486810f260a0a018c6990bbe0fd400e801500463ffc1ba822d03ba076c4af903d2726091c01883a5017d03b627b83f307ea0214a2984410bae177c02d869908ca1a4c33087b30a1234a400e8015037606e48ea8dd7073e05dc2238f9501da40020bbc3f31f1e3fb4076c25512f225bc4b08799295a259202dc3f307ea0214a2987b309ee34a400e80150d321a4c23280ed0a2607e48eb83e907b605dc223805b1f1e3fb431181ed84aa0a1a0bbc3f51f2a400402c9448822705dc64540ed89ee0fcc1fa808528a61a64232802f022607b41f483db01da0ccc22386011ffe068c11687e710120a22199c3f307ea0214a29811303da0fa407684f70d3211941ed802f0cb61a4c28485d70bd23fac7f685fb045a198c0d187e70fd2226440e86750eca523437381c1922a07041994113810a00bc27b83f307ea514c34c84650d260dd4223805b1f1e3fac0898fec86eb0fd41f98fdf1f2a3ffc8008059045a0dd48ab40ed857213dc1f983f5010a514c34c84650cb61a4c18f83db058e0b14283844701da3ffc80087650cc60712283c5d70bd20fcc7f78f111fd61bac28386e7045a4a3483783a71309144e04283f507e6525c7b74465810a0fd41f984079f52111c7d843e9810a0fd41f98fcb088e3f12089c5fb045a344c8ab408582261d941fa83f309ee34a42eb801d002a008c2328e4d1ca614f434c8693250639747238e5f0cc6071472091d7215e39148648085112a469405f8e34838b17e401e822d0cea22743d58620822714241fa811307d2294c2038a5d038a29242898e52880f142408983e914a6296427b853d0d26522c72f87410eee398a1f4c509022629641fa87970f1227e452e8a2f07d2526c52443e989ee16bc86786930a79044e22085df0bae044c1f486610a790fa608983e9080e1e2c4be4407880e0f2427b853d0d26522c3a08780880f0fd43c58799141607144fa8e53084a27aa1f4c979022713dc28484410226137a0e0c7950f361e3c5028a6f068a0e5c9a54113890a175c1fa801507ee17a41f983f90046158c7268e530a7a1a4c72e8e5f0c36198c2e382b903821b9427a85872106044c25482e1017a3904110803d080d07061f98e4d1cba17e424283e90382522c7308a631196290c33986bb204d171e2eb85e90dce0704a458e6114c6290c36189ca8ac7196c29ec3f507e65152289c425145d07162d781c48a130fcc1fa8d2908ca13dc1bec3f707f20df227bc3f507e613dc7268e530886395227bc3f507e613dc22584511fbd13de1fa83f31fc6111c7fb446587ea0fcc3d98cca8863177c2f481270f0d100614e93ac86fb16f42dd8566863b019c12a91a122ad0c1e93f918485b7114c72842d9866a513211fc18f03221e920f1c28f23c9074e1cb94ac838b0fd41fc8bc28383161c9bc41b387ea0fcc32f809708e5050e3af85ab208503b62eb85e90dce0fd47e59003293a1cec531403187ea0fcc1108485006217ec07691851fda4004223883a81db00bc1108d03113900c61fa83f31f023da47b78663006217e4223892d0ced039612e89a8816716ac710408b9f7e147479d40878eb6171c33b4073849e095c12a8eed00e63e3a042c0e300ce455a030c50d24da143a026c73d17a100de2fd8620800b1cf43e04001806e37fc00084db010d00060268001000a474c03086dd05b636fc7348431010a021e000804d244e351c00291d305b636fc21890a108ce119422c8ccd1c1a37a4016805b17d6021a042c75d0ebe102404287350e7e386c3138e0c810b3274650878b193d0186000800523a6013416d92270ec20da43ae8377102e487c96c846708ca116424e872b199a38346f48e11115222f2026c001000a18342a8855f00c20134287808480c300140308085a5ce205a030c001000a474c1b4837723f500de70880370166001401b84c91cd21894350403780c213240028e690c1a10c400087630ec2064c3f794a10c2200dc23481c10c4a332465c8cd7092212c407240378992001473480370c5a1a6a041c5350e4500de00284c90c22487c01b80012942474c2b185590aa2157c3a78083169e124470040839d1e187c713406189920014734800123a6183484683f308621d8c2b1837d0ab215443af819300fe01843f794a10c220a6c326921f08ea00dc3a586af0e9e020c2488b4f16a61e4459440839a023394687945f19d5018600080051cd210c4059864d157100de002860d00a200042a8855f19cd001604580370382)) (q (ReplayFast.packedGroup 6 0x196435241eb806224520a1c143036623620edc67122c9071e36e91ce83870f3c99340e58f361e645314031830600c40c388f28063050c072865d0cb225cc0a184dd006203b4072865d0f2e25e2018c14309ba039432e86590386160c93c81c1006216fc2c985a9038e24e43c88932838f052c4be87590f2228cc5268997144628fc2718f35038b1f546f541c3838629a43cb8a6e83871e343c88a628063050c1fa83f309ba00c423741c187ee0fcc25041bb83f606ea018c13f006106e6146906281cb03940a141a18b5214ca0a1c02f11f103b62c191cc81cb0fd41f984dd08d9037e37687528117022c7d840898b5214d2042cfb31eb208c474e40738f16281201ec3c521d100c61f983f91e5500be01783f303720a1c01e803103fe0804076807307b60fcc143803d006206e432d8089005e080403981fb010a07fc07681ef07ea353406f80e513fe1cec7f781a1028607041d38feb045a26120a1c9ff0bae17a450286e50f2a27e42bf8142838303941f9803d01123f8c86489e5099627aa0d0c9ff0bbe17a4505871f0f121e3c50289f9033f160c089c5a90b7d03960dc802f07e60a1c01e803103fe07bc10080730112196c06f8f8f03f6021407685df0bd2044c072873b1fde067c9a593a70e41067e1ce8397270d044e1f9802f03720a1c01e803103de02247c7820100e60bcc09d8f3e81cb45bc4ed87f507864e9c40e833907320e741958933132e298c163822d045622fa06fc3f31f1e3fc439a82f513fe276c1e1902b274d02261438443007a402c143803d005e06e41f9803103de110c7cb820100e607ec04281ff01da06f43f180e310ea04ec7a240739f8a110c7e6403d850e06e401783f300e607ec0f78201034200f47e28f8d1faa3d840de80670fc6038c8ab86931fad00f60d081b9005e01cc0fd8287003a00541f9802301be019c311803d1efe3da42fc83db0cb61a4c7c0825522ae198c87587f10fe60c74110822f112e469c25d8e8d1b1a3b5c06093750226037201ec1a1037200bc039820103f607fc1ed803d011208b432d89ff24ae265a044c03d03420f6c14380df00ce067c0dc802f00e608040f780e50e82407c04482f5038d03964ff86931bea406c12a89ae807b06841ed828701be019c0cf80730bd20fcc39587350d2603947f5901b0c0200f48ab90eb0fe2088411587e51d8a068c9ba82b925064e1a072c0730bbe1a4c14380df0c46019c0d081b9005e07ec00e85e907e6008c11690eb204207ac7f687e301ca038c77b81c322de21d412782ef1e96036c218872081bf068401781b900e607bc0fd81ff003a0fcc0118f8f1ea63e6c11681bd07b61f9c4048283049e1a4c7ce80df1db5067e0d081b9005e01cc10081ef03f60fcc0e08f8f1f1a3d4c7cd8f9f291e17e4163873b033e1fa40e288ad0b9a1b1a0e0c1a1037200bc0398201050e019c0e087f122ae076c349902101123f5a0e0c20103f607ca0cfc1c103ee17fc11681bd033e0b1c7e241f38fca225c00a83f30d2607ac0f98f7f1ed23e0c33185f9234a0c7433a86731d1a0884242911709763b5a0f9c7e5038207cc0fbcfeb293e3f520f9c7e5038217fc44b822d0cc606f4a46867483d73fb47c081bd2035076e143862300ce068403985df003a17a40119157038645bc3ad824f05de076c39086931dee031c06d41db8372196c03941c19fde06f480e41a1837200bc039820103de07fc1438fa31f1206843f180e322de04eca0841a187e606e4017807303fe3ea40fd8f5b007a3ee42fc82011f46175c2f48d3d1a5e06848fe81a304423c1c7508fbd05724dd494181090dd906f61168d3c81cb08b42fb407383b609b477981eb1f320a1c0dc802f00e63edc34b829301ca4052039c62320260fcc7f485d7002a008c13f875b0fea20740f9822100e608bc0de81f71d860ae47e980c126ea0f6c26d9283038107ce311875b0fe6202412985f705063df41ed81f71fa507ae1f98fe9037200bc2ef801d03d607a40f28fd31f6e3df41ed80731a7a1f9c3f48809103a0a0c127908b05de04fc19482c51e39076e1368287037200bc2ef801d07e6185c2228eed1fd617c40ed8f6903e60a247c781eb03d23f147d4830706ea093c84582ef07b61cfc8558640860f0fcc1438445037200bc30b826d1dda3fac2f881db1ed207cc1448f8f03d63f143f390dd060d0dd64048cf6851306e401783f305123ea43ad87f10fca438c01c8307827e3c42144c3f30d2e0a641498fed04ba26020f9c287088a0fcc01781b904da3bb47f581db1ed2110400a822d1f52364434b82931f1e3fb4072c4bb01c9076e2f8861703ee07cc0f28fc51f523e3c0ed875a84db007414381b907e6008c06e80df07a20a4c14484451fd617c434e86170526093c346827104da3e3c03381c301c62224320872b0e7e1ce43998fc51fde3fc419f931a8513008c00e80df050e0a2430d8623202a09c47cc4289a02606e4011801d005e0a2406f82931f6e0fcc7f4824f01ba0a1c18382711f32019c0e187f10fe61f9440483751efa01cc69e437583ee3f4c1ed8283044208bc761817526e90c1e1f98fe9202617e47db824f07a2121400a8441005e0a1c0dc901506ea109c18387bb1f32416c0e187f102ea225c89391a51d850c1e80985f91efa01cc1838d3c86eb404c331831d0d063e6445081e5112e) (ReplayFast.packedGroup 6 0x22f6748822d1d4922d645883e3285e235a458c197033222241bf48a79c1e229c82948ad889e47ca454cf631f4a08ac75748a791ae0f8c441891f030e24443ca89189113004c00d8021029e02f4003487d874e515a42cc41d0a19059e43e818710b2247c4448166914305f4469416782ce23ba44fc6fb24e1059e3ab88e5030605f446788d30f1a24942d58731252a23a447082a30642059c9488117023a241441d890a913b060c49a489b84ba2b2a44cc5e10036428a251d36902c2128a44ac2a32521222e2bf85be90b3060c42c487589ba16fa42cc17d11a6225442c887510fa222c46748958026008405e93c526f5222e445927911b5222e1d9887711f61414444c8d704fe220e32d93c290fb0d5c46b48778b06388426d927490eb061c47748719ade3dba434c4e307d1216642c88e5030e0c7c0ca8199032623bc19088e911ae0c4c09d865b041121661b0926e8a2b04b428a483d8daa40c241dc5af27a920e60a7875d0752414a40cc2c5103120de2f0801b213a14e240dc5ab252920461b083128fe71fc4500879513f51fc63cc879b14bd1fbe19093f68fd31fa4849854b0aae41bc1b286688fd30d841b6906f0fcf153c33447e38d7642f238bc7170f3d1f5e19093ee8f832dcc5bb86f5163d1eee55084cd153d1ee6102895c817f005c00680be8f6f047419186f7077240da3dac1c721420ab23d9c2ab066a0b9a2bac7570aea208a3c3c7870f951ec610d91f88d1f1c1434794768f57180c83a47118e2e1c442f6479f8b5e1dfa3c3d02d21b11d6ea3990d887d315dc07d83e88e9f189c35885ec812b0254047802689a71124269885923311d2e2fa805917421ee4a5547358bb60cdc15585dd0ba21a0a398c7091c51020603a843880ab437c28186ec8057015401580808e5f138c2ca85208e4b0ddc3ae836900020b8c376470d8b5246ea37ec59b284616e200ac01524e51be600a92c28ddf005440846d1802a4e0a097c015025d04ce00a81328d8f00547bc46bd802a368a35dc015245d1ae600a8dca8d5f00546d24683802a4712340c01522d519de00a870c8ceb00548434673802a1b42328c0152211191600a90d48bdb00542f64027802a009a27fc1f909fd18fe84e85db090518f62d787070efd18863108ef709664002310c4b1096a3bba0ddc04303751856022841a8ab318643b740838ab21d7c2af81f1010515463b085510eba157c37386e90c1214322fbcc25171602c463145e58c5607bc99145df8c32468a2e1c25d00be3592289d3e5105509c6138869088e3189c38f43f78ec21d7c99543f597962f341928bd087e7174438f4305802a0924122809f213103961b9836505c500c601880e51d82123475940e58922124c7f14031a0163b142478fea802b00c448a80e500290a46083927683d70cd48f540158062245430a80150522282c07281ea852300543ba80310c7a24520d9c5ab0efd049e1e7909280e70f2428940239dce3e2c12e8fc0803b0a749d3401591b2060414e8187024e0f2400a801d0366191448a401d830e01cc48a4015803a177c01181270786422c0c38351002a0fdc9ac84de824f049c148839d27590a4609381b307e5049e1a88187122a0f9c1ce807381ca1882011c351078a0a44039801d0046419c1b2817b0f6900be1e48780802b0c140178187122a039400a947b0c7d00560c38915060a23fc00a8305030e245401780e5142e1e3c508865b12cd0056182801d002a170c14e8099024e259a1f9c187122a0394322430587ea007400a83f3060a11c42e1829d18950c160c38305122a039432e867312f9170e03986a2890f0dec2fb407380e607aa0e0c487104901ce2f281c100e603943c985c30ca117960e085e50f16248a2f2c5e503820e7484d835506a219ce3c7897283830394494407380e603940e086510b6e137c0d989650f2625f22f2c0e50bca177c34846518ca2282c3c789fe8ca31e4c3cd8a688c7b23cc30ac7931251070607285e50bbe1a440e0928d0b120e74a42909b06aa0d1ca0041c181ca185431e81c08c3f0d5484d461580e616dc26f41c192fa1e2c4bc407381ca070426c861f0c2a01ca30fd28307ed1856072947b0c89070607281c10c3e185418280e503821916017863f942a1e2c50b463d8c3e06cc30a407380e629bc3cc8a0a80e71e4c03946218c2a187e3c7879514dd1856534878b14c5184689a87828bfb166c2dc45f7800209122b1c391045e0572289c39d07cd00f6146803c8a0f0e5c28342dba9124e2a144c11d2679049e1fa83f3024e395c222844d1c95050e1a18288824f0fd41f98fdd05b63fe2072c143024e4a0c072851286730f4c19c41278a260f642db81892472158c09381250e4917a61ea827a8baf1ebc43e85b88b9b21e481692028b8f142486c45c387ea0fcc01785c313c116ce1b2934a8ac7007401185b307aa380c9dd453da65a0c4a289c8f30a26248c1ce93ab11b1144e0a18795123914263eb85b88a0f0d241f344f7a1b211ec06984cd24bd119600091d4886315dc3619040884f0e9c3b643f9874e41ba1fbd3c5225107062c681c087d34e2c43184fc87a30a041bec21104c7034c13143758b124a3219cc68d04f10cae1e4827a86530ea40b1431d8b1a32ba183c3a305cd0a2615583cf26a90a1e15183230dee49c2136c51d1e9907de2c4850c83e7))) (q (q (ReplayFast.packedGroup 6 0x5420b3c1790049004e00983e102ce06641ea817d19b906660b3891900260f8447781990f7223a20ccc01307c223bc0b389191196004c1f0816711e6234c1d688ef0306233c1c3827f12320c941ee8829205a0f4c47090d91201059e00983e102ce16441b0906e82cf247448888ef03120f544504151830e2442009c83911ae09fc149829d053224b447788db1256054418f827f11ae0a4c14e8839125a0a6446d88ef125605443ae8013032e006c010816707461be49378c2c82cf23bc0ca819911ca0c8419388e91232376c0b3818882a323bc47083b11072233c3ae850507ba23ec414882b205a1f3448090d911a6054482983a311ca21dc9c58911120a4e843f948f391de24443f9c79b123114f63f9853d13ed226644c88f3140d27660d5933a93a71e4c5be40d98ea21a543bf40d781b2035c013812f2289273e32d82930416010c102446580da010c305846486130c34184837e93970ac494749c780d207fc8c749c38e060acc18b49b38ca64e324d7c57908f615224d4c28f20a12666301876a85ef039c17b811e932f1b749a987b4932744bc1a187090d0a1a24368874c82670cdc09943e38b0e0f8a392c7610e4903161dc80c4886303ec2184991800235ca4c2c00123ad044e2bf81128e9f06643a745158686145241ec589107926061cc933892fb15fc92c497b8c0652a2363c36d0d8d25e600091e08377181c0dd448786d2121a4b9c4612369088e1c8822281ef0e4407b42f1876e0bc2401c82f10050c0e1e583028d070f2c3414971874248c2099c3cb026525be0a6925a905b0e0c416425b876e096a410c34f104125a61a193be8d8f0dec36349678b5e1c443c146b585661ad24b2c213242d258615881212241257e0cb81990ebe0f241bf495d8eba4f824a9c3d306fd24ae1c283871255252e1d99243240524e637887ee926b1adc3eb493386420a8c16848f9832a065c47c493186421412496c013004202f414c887c9253050428644f389e6491248ed27d02cd24561a1938e82b70e1c2bd815a9217009452a48c3918626da47cc3d3123923660cc8193073e0b8a461c02511b2270a444d28b0b7d0096461802502ce0d3c0c985e100360664444870704f61d441b0865905c6427409b8538804b0094461c91f0f2e2462012c8890166230c1b785ab02ce1d7c2f381930042120c01282ad11f100960b380250bd6064c2de82ad2651230e4448025003616ac0b3875f0bce17ac0c98021212602cc9bd8483055a13cc46185bd0d2e50a2461c5d90026108446148f98bb2004c210937b118700c447d48b58d221a6a444c91f0f1a2492113c14b105220ac40f87cd044e4c62441c88314d61e5c53248838f221e3452f483786ae220a172c10f05c9127e14083dc878f054441b40c5823a4cfa003c0c5069622241e380c5093e001a450c79312491ee61e788ca893f23942ec80130bd6008419f8357027a05040ba88e90dce1bac48c855111a60ea42c8828702c6242c24f80c0800f239400388ef078e031418f85d9002617ac01080bd119e0cfc1ab88e90dce246446183af11420a1c43b890b11f616a445a43c7878e1ee40be89108f7323e43cd87b891f323e448c43c78f7223e4062831f067e0d2c0a083c7123123fe2c6876a878f2454494904d078e1e6c4e143c7878e23fc3cd895291ff0a8c14388ff0f3624c247fc25911fe162428784e90f36291a494c18311ca23a446988cf05460a1c12c890b29062412491c2810a0924763468274922b1e5c48f48ff8f3628ea47cc357018923d677f8f4d05963cba479c78b140123663cc89c691331e643c98a6a906f1d7c1ea90528fe3273c4db89fb0bc217642f5817d0afe251414389f10b5213a4a41926722aa14343738721113203b229ec7f114a21e5c52a449f8bc217ac2c584e90812127c41b85af0e4103160ca8199032650bc44187b9018a14f41e7891911971e4449240c592320314461c79b1221031648c88e9064a0ebc46d813b0326060c45093b9119e031408e890b0b5222d445388fa916b236c2828791287e4a5449248a78b5238823dcc00711dd0ca62c88328878f1e6c4ec40c59e723ca41158e7e800f03141a388d7285e03140c9800706c2066499b40c58f72001c1e4897b078e229c3dc80c4914f1ee400383c912f6059c3dc88a7078d1ee645a83c70f721e2448c48b5800e0f2449247b986a6220a1e3c007078e234c00383c9124a1ee40c389190f1e24423dcc8b5000e0f0c0c088e511d2001c1d6891f11b64fb43dc8904916b001c1e288e091631f4c92847b9854605341c587590422207c3e5938b119d0f8e26c923c800f061c1f180070ebe22c43dc8a510f12296a458c00707c6061c3ae875f14d6297c3c78a548f731e543c58a6487c7001c3dc835307c6059c3ae875f12ea25ec453c78b12d91ee6003836907cd0f8e0038369184503163c48970800f004c0cb801b033200841f1839d10720dfc00390c901890f8e3dc8197003606641f188c28f7322d445387b91332232c45889929197196c46547b9832a064c3dc48b18f2a061c4c848a7914e22c2465c6590026006c04c48c386fe053c9dc8006914f0e6c1cb88a72772230c44188d6918717642f581930dce22f446588d9045a230c74348d98326230c74c48cb832608c41178f5511871d9c39d8a5e917b22f4118822f1eb9) (ReplayFast.packedGroup 6 0x2872495c92b11ee28e2495c8d1070e233c2ca88d10ae223dc49387cb10f2057479a85b90152287426490c9276e0d841b292f9268a14f43c14927919e0fc41f6902d10ca503437892391b5a253c4d590d9145523de46788d1271603ec3e7886111ed249646883f1148a24ac4cd8925144e163465789270ed524ae46883f1084e375c493c6b707d22732492c8d1119e3cd43e7886111ee03ec48fcdd713990ab646787930f32247c9d088cf0f32293c33b89dd038e272449282ad06ae25da492c8cf0b2a48e439a8958855b1bc44d987ef0bc225620e3c34f038e0ab436e860d0e9a4d4c3a9853d0f6a196c342922d2119234e469923891b7233c492827b0bd20d841e984a10082253c4d590c91456236c50e4925948a247e9d08a6c923b1c2c3808192825f08640974919850224c212cc2a306460962489c6850fd12446049835d011a009a485d033098d241610b82152489149608e920321961492357c4090d5d24061ea827b145923ee86c89a291f31a1429e48f787d60fc42b584fa8e2f1a2438b48f3949e0cac50144a18e0e16bc2508a5707da0fbc94a863d247228d44d888750cf225642cb80d3098e40cc0b648ef8b2e23a626685d6897b165c25e48e78d1218f246dc4cd1185234646d88d091cb0d548bc48dba506233c490818111b5214e1f583f107de15ac42948e38d6e50da2ebc3ed07de175c25e48e18f321e4c53648dd92421e2c49348db8f3223c246cc4691ff90c1e19b830691af12844aa84cd1299234e43286f12819233e48984a1830e128447846bb87e20fb435d48cba06612f2461c3bd1071228623e81928fe716a48aa44a18fe612840598791124d0afe15f8027082e143244ed3b71ea21a8443ec6c9078d128e02590348943246c25187f30b02136c0598e210aae21f49d093b7094221da3f9c7f311f91286a2d84a0913310dc21c85d1001a10723f9c17d0fe5220e20e897c8fe71fcc2d592950946220a436c43724ba21b2441c8f710ea235448188e3099620e243ec87d124d21fe20d8419001a479a3f9c17d124e23540a685a70eb21fcc43ec78d124121d61d883b3127d21be378851e8d771aec912486d8d1206ca42bc5d3090510f620d8419001a10f2429c86f09f520e60698838906f160c2df47118d860fa2251c4a302fa2352251c4a307da0fbc41b80ed0992135c47e89030b4a1c44471929724de19e41d483a7097a234446e8b9f10a520e61f683ef0b4a425c0b64837924e20dc41c84d711f920e625185830b7e155c41b85a70eb205341f883ef11fa43241d483a325a623444738907271615dc79648378946169c3ac814d0fe70fc41f787f30af620943e592790fe33cd446e47b98b4e1de2251c9210f72240c251881b11c51ee649087f10f711fce0c188d08fe31e3449347e388fe0afa3dcc18711e11cd61f883ed023a148443687e124051bbe37b83b9023a37f2251c4dd07de053437785a507e21d5c41185790afa15a42ba80d307da16fc2aa85570b5643643ee87af098e19fc513893709462912388c5a501a60fb41f784c9097e215c3f090d88ddf1f6486c41ab853206ac32b820c8a7f165c414882f10a2209c261853f0b7108f6646823d0f321e6c3c98cb0847b32343778c910f1e3252060c23d01811be65a884cd16b91bbe3c5879519251bae599879516691b9e5988b750da31e5c5b9430785560c1a35ec213051e0f1c97e937e8d770fbc1f888228213042401246af8cb2136423b46838432029a06bc03f0306443a003c00701ad1a0600389668cef001c4c94675800e1f8a04ac007012919ce00387108c8b001c39a4305800e0c122f6c00713ad17ae00386ee8bcf001c368412f800e04ba099c0070265178600386bc8bb3001c35d453d800e1aba1f2c0070d050f1e003868085cb001c33b42bf800e19d2128c0070ce50666003887e832b001c3224193800e17b2013c007004d059e0319170804b0f8c2ae9368802719fc1be40078026235c003887d11ae0f1c0b3853d0026235c003887d004905462d4907e804b004c46b8007078e00941a588d9073e0b92012c1870306009450088cf11ae0f1c0a880130bb206542f581930dce230c0cc8f5d04a2080c7d3813f27f909460c3815111ae004c09e8141067e1fc478480fb13d905460a883c711ad05460a881678026235c003839928ad054600988d7000e21f400988d7000e179c2f085d9032a17ac0c9853d02a223e40b38a0113421d5c0c1892f02960e54375839f11861b9c0cc89e702fa4f5c4a283e5077a436476e8ed90fb209443e687a5057e40ea375c01311ae515c00343e59202234c06988e0878f004c41b419993f61b044db419787461baa0a8c19911062802010c3831295006e05892a11e69004e0cb801b0042054414a8013078e1e3401281571139065e0a8829511dd006e00d8150804305441f2801b832e065434683d304fa006c0108e0301b90f960a88013052a280444c83e5078d05460a8829900261be44ba879902ce25b237cc15105320a6c4b143e58306242a1e3c89926cd066644189fb0f12281a0bcc57f10e9059e0c1802482a3004c48f88db11c21d5c1c9815111de1e643cb878d1222246449281670e62234c48088e9029a034c97190d882a3238446d82110026247c13f83e107ca0544492895f078e156c46990930cf2098c48041518f16)) (q (ReplayFast.packedGroup 6 0x44bc9e6870506ca4ae432d90c68bfb2a941ca814b16ae0f243ab824f21b2034c10880e10fb21e9456087cd11760a74200835320760e5c58482c3857a0b0c76f85630ed117ae1e382788baf4a349418589150e17269c58b608b8b0e749e644bd85364ef21f8c29b07320fbe1aa934a87db18cc46943eb8b5e0d841b3909325661a021f4c5af09d216243ae876b20de1b7c1b083670d024ac484943d58c121062156c5c5119e1e3c1f5867907da0f544688571055a51ec51388ef146d0ab6156817b07a90ab615683d5119e0fac33c83ed073a23442b890c91292253446b8874855b0f541e483eb07d20ab43428680855b233c2cd83eb0cf20fb41ea88d10ae20ab4a3d8a1f11d228b2156c2ad0de20fb41ea83c907de1e0a156c8cf0b361cd41ea83c907d60fb41ce875d07d20ab4468857102961aec4758e190bb21c4c83783750cce154c60a948487d70fb41ea83eb219e0fbe2a5928c87d70f541f6947b11a2233c2b883eb07e20fbc3c79485251a1adc2c48a45097a13e414d817b10be1a844ad887b099217f21f7c2ad11a2233c2b8814b07e20fbc53387590b3220f441287d510ba0f541f6947b055a288446888cf0ae20fac1f88f35132a4a3421385890d6e13e451e44bd91a2233c2b883eb07e2289c522899b09f2218c79a43ed92420f5425e83c9119e20e41f482ad0f2a175c33c86850d1a1a044d683ed0b91175e46787950eae12f441c859707aa0ab446885710296433c01785af0de21aec52545c9897a233c41c8597055a1d5c3ca8a4b0b92255a1f6c8cf0b2e0fb41f78866897b0ab446784bd14c21e3c53644bd855a233c3ca878b14cd0fa615688d1119e15c40a583f107de0fa425e88390b2e175c530875722d9175e46788390b2e23442b883f107da1e3c3ca8a6d0bae256446185b9136221e46d6929510ca1bc42d7940d149d175e46787950f1e29b42cb88d10ae2031c33c85d6897b0fa42e985d107aa23444678571073a52142f5928d0d6e09442a588530f1e12f452290cf145619e443ac5970bad12f6467878f07aa23442b883eb07e20fb41f784f910ba214447b89cd219e26f433c84bc90a70ab451e88f713890fa61f48902907328d415688cf0f2a28c21f4c8cf099a0fa42e2879512411716156891a8a4b195435243e98ba617441ea88d107e20e74a3d94850bd61adc1288a1d07d226ea1eac2ad119e0f542e289fd0f1e1e545048a0313d2165c4299093018e1e043f485af128e1bc44f988390a4a132426689d113c617649a488fe90a7171415688cf13fa1e3c504879514061a2434287f1055a233c2e289fd0cf227a43ca8a0313de233c2cb88d10ae223dc2eb89b9099a0e8c86489e28fe316240ca876a8b8b233c156879b12350f5615688cf06c223c43cd87990f26298453390c907aa0f4c5108957135a17142668a308b8b0ab4467879b118628c2156c2ad119e171446e42ad855a4fb42e287f10faa249441ec8d1119e15c40a583f107de1d642cc85488fe30ab49f689070b8a23449c5891f055a51ec46888cf0ae20fbc1f8859902961d64412885d07d613e435b842711fa1fc446842ad8b8a0ab446888cf0ae2052c50487590b321e2c501883d13e64e844f788530d761bec4e8485391a2233c2b883ef07e2052c412885d0f960fac429938b09f203cc4dc86b7060d20f646888cf0ae20fbc1f8814b104a1f2c43a88d1119e15c4371883d137203cc46f487593de4e2c6eb89b890732344467857107e20fb4447940c8b8b0ab446785c50b2a166c2cb8901128e0cac4a845c590ea0ab42e288d511b60d6c3ab82ad0a2e0cac47993a1107227ba46dc2ad10ea171446a8757121a1cd44a3895927da375c4a788f71281235646888cf0ae2052c1f883ef0a921f8446d88d491c3133c2dc48db865609ec4a389e907a623ea46ac8d10296233c2b883ef07e215243f0890d240623522e2c7750e5617a491c85e10e0a194c46985c5121a1726468814b119e15c491c86f10d7517162e485c507da1d5c3ce88c9111a19046f648d3a0fe10fc03a8d9e8a4b233c2ca83f107da149243ac8eb0a870d0c384912f079e36b4344868510ea150c0c948758ca61d422a1c9c32792150c96d4867a1b2034c48544a18e124a242aa82b3226244bc34486852752064a159c2b312790ab646787990f260ab41d983af094223844ac81d713b9128625083af07620ecc43389431c06267a433c1d70e1236b443a44a1a7422492156c8cf0f261e6415688db0942219c6eb88f71399219e15684a1119e1e643c988db107309ec1e983610bd2375c86488f7119e26f44a0899d1376133441c44a1919e1e6425088e0855b233c3cc88d10ae20ab443388e11482293c47b859513920d3c46989dd0e6a256406385e10cf228d436d85d7099e4d4c50948d391a2233c2b8912f25ae28d433c8a13099e175a433c2ad119e1e4c49288671bae233c469859511c623dc4c183f926ca152c2f0928912821cd44da48e3919e16544c783f926ca152c2f09289129e1cd44ea48d3947223dc4e048679bae24ac49389c11bae233c2ca88d310ce48e46d68941133a26f439a8211050226d4986826290cf2344467857107d60fc41f686f1281a219c471876a91a7233c2ca88d107e20fb42a5858d251226ec4da8f350e6a1f2c4698940924f234451c8927137e1f2c6578f350b1a) (q (ReplayFast.packedGroup 6 0x109c489871704a126ae14c934e93470ebc1d88ae69343199c5ad499f842e4d124cec39f1ba5266e5a984cd16bd2656319862708e9264e05f8248931f19cc3cf498589d214cc03c915492cb1c1c3a4865912c9260e1da83af175925de2d7928892eb2a742678aa092db2c042678b0492cb13a42d78707107625943cf456b8ae215ac5c749678a6e2596299812b2365258e40b824692bf4274a03814692b7245432d896892b331ec5c6938b18a51bb6376874892af2d4c5478b1101f6056a024c049221d25569c58a8a924343cc4908b6492a71aac2994413882611ca44ac321112925466308b9101f6326a477c8ef016e009a4a7cb5d21b22be24a6c59b0b2e2a824a5cae921b22caa4a4c2170491251e3af821312a525161d28027016a04140b14943827a1d42471c8e3156523f64a188fd2271250e2ee85e3227125064788bb2927f082490f8472926f069c14c9028926b24d462c8c910d8a321a49ad12d18b61afc62a492f8d0a19a2496d193211e1452495cb49099a2d52493c59716bd24962a691e892432de43628b0c923f19a40c9491b95362aa4488c797155523be4778026921b15bc2b58b66846708cc070490b8d221a72484d1bd23a611ca483c0a72552120448e43bb876a0efc1dd490389de14da480d1d323da142a47ec2b725ed23be32891c883d704b40f548d3825623ba05ac0b511a523ee4ec83c691ef120c2f185db0e4123ce27485871bc123c636286bf175123be091802691d723ac5bd879516f923ae3c5878f16f123a6474879913a523a659b878b1669238e1908ab485230e9414848dd85361ab61e193fa87bf0f7c1a286ac91b714f4344802e91af072419f93c880830e9c02046bd874e109c9b286c90d791fa634687e9252a152c9d488d48fc7261413b43e3a6ca14f2012d2d107c60094a3487e291ab14f4a3b48d38172009a468c0e7119f047c3e3800a9187196c907489d8c6a1ca2447c1cb011a4f6a0d4c65b06ae06a2442c3570cb61d4497587531daa4f0494946f597ae303437a8c0e90eb0e340ae48678bc2214e329834f258920f626d92f890730ff424a480f8cae0a4c48892b68dbf166c36f47a7851a0d1c84445cf8bae173a3d0c59718fd1e0e35b94808e6b0a649ee46df8b2e2ec2156c2930d4903d615680f480170ab400545cf855a173a36ac2ad1109175e15687a68b930ab43d0459189ba473227cc29b21ad12f61cc84bc87e311b4319924084b70fec27c4233851e25920cdc39304220bc20c2c591251905fe0cd825b16da0fc4597879716de05fc36a8a8682ff0fc4597818515b60e1412d8b6d0f2e2dbc119819b10362bcc1d8817f04fe17220bfc17f15b6175c0c2c25b16da066c3cb927916dd05fe12d8b6d033605fc5438185165e1e5c5b786d5875249ba0bfc25b16da08cc0cd839102fe2cbc3cb83b105022dbc2e4c6d507461e1458486890d0a0c9c1ee882b0f9a1fc42e446d58336096c5b6879724de2dba0bfc25b16da066c11990d30ee219e45b78b570daa2c24360817f0afa084486c82630fb21f3445d856327c51b5611983c9072e0f9c1a28ac089871f643ed87a5102a4fa212dc25b0306066a12dc4c315e6096c36f8b088987066c40d823284b708cc0cd83f1165e05f45528731163a0c8415186d5150e0e1c0a583af0b5649e40598b6f16961d5c9488b610afe47345ab84c921b2034c2d2847b0fb21f743ed8dab0f4a1ebc40a86f104b6130a36fc6d5033608cc39885ab252a0d3c9758ac08dab2b6c543819b04661b7c58486d510362bca36ac3f1165e066c1198731163a0c84151838702960ebc140821107ba20a4415881f0f9a1d5c9c586d516dd1b7e54383f1165e066c11985ab24fa2dbc94a8af301662d2c340c671003508ce5b8868116de066c93c8b710d022dbc3ac819b15b60fc45978791076a2db493e8b0904662a1c36f8af30e6a203c3c18b4b163a0c84151850504461b565608b610cb61b549fa478383361e0c560480f89b622723c1c65b24fa07241a082bb1ea11b7e59782810f061b7c552478382fa066a119cb710d0208ca39ac29315811b7e0098b5682ff05fc55246818f1a175e59783f1830e066e5b583f116de066c5b885d7150e1a0436f8b2f0f362db49d08dd70942109c5b08b09126a2c7236fc3f116de1a040cd8b7107924a3414d84270a9601cc3c190930c5a0cec89a46bb85364f32340c5d7150e066c5b883f116de2dac56d83910d022cbc3cd8b6d2742375c2508b6116122c749c583af06421f3441583dd05024c14579468196d6175ca288a8707e22dbca3d8b4b16ae3cd426685972911175e1f88233a5062dba0cdcb6b0f262cbc0bd8681150e0fc45b78b6b0f262cbc3c78b6d27da2d841ce823315b6375c14d842716124fc49e686b7071a175c07d8b1d06da1f3c1518245101e066a119caa507821a04543814b16d61e4c59783f116de51ec5a5839d0f1e2db43ac839101623cd43e587d1205a1ff49b98ce106aa08cc84d8af284670ab402e89090422032c40f80e91bae2c241518b1d023e4fc43e2827f0f420674119468196d61e4c0c08b2e8ccf166426685fd88f64364069867f24bd0fc65b5878b0f321e545b88b2f16da17f41f88ada8bfb2dac3cc8b2f02f62dac3c58b710f322cbc3ca8b6d03022a1c2b78aa50cce2bcc1de85fc8ccf0f2434682951b5a) (ReplayFast.packedGroup 6 0xf9a52ac29325f9294e9e38778927b13bc49e4a51955a1e4c54d4a4f955a1e2c5554a4d955a292e3c78aa8839b0a4c34581cc94931e4c53e4a4795a21e4c5714a4596221e2c5874a43964a1e2c5914a418392082251fc3cb21f928f653880b1152528ee0e491c71be128e65478a378f162a32268cf3509a2522251acb4904b22a02519ca8d0f2a2a2a518cadf0f2a2b82517d02d14011ff679a80b125d108e61c986710eae3cd405887cb0fa222fc40f87fd047128b66e380a9049128ae266948889ef166c27b4a2989a22b4a513c4d113912896387833d22f118c631892da8acb159453b4a23951e02c457149ad8ca226b24d7c757135d288601d919a8ccb0a743324a1f85324eca2cbc4cd0b2d236e2ed88da91af0f2c46b4a1d873e49ea148c34b0521223e149888e83530a640d448d988ba2362232c1e508c9260e1d9898294370e9c4d446bd9bae1af2456c03d02fd0ace38182b28f571d043d5464587961912113c391044d0156304805490070e1440144878bea22b216ac48705a903f601c80fc876b0ec41da8afa942f00f456a49f192260e8c4cdc2510ed925963c9899a8ee70e8c128877291631c3c4b2474b85464d0a370c3a30dc21db227cc39102960a8c458448185022be21f3cb29099a2caa146d2c90db6064a0dcc48128c90366229874a807b03641cc84f9051a0f141f3817b21020d540dc803c93b7500c970499383ca051a442ccfd1b3513e606c84f9110a0dd447583c912170a5c50448ef941a034c3ca8b5c8ccb025c32e89f089f3036444283750656273406c839903020a6c9e6836d097a0d5497e8665012e13e44c9939a8ccb0364442837502f60cac1cc85b705364f3497e83550cb61d444d58a1712162474332836d049206a4070837106de0dac26f88810b0e23bc29689db14332d143c58b42942f28443c58a1595f22aac509c0d316b9284657d8aad01a62d7a4e6c9cd1591085e35286a10c9646f410b869094172c843ca8b2293bb2bdc3ca8af893832ac433f8abc910b036414d8399141605ec442834707ce0db44e093c51bae24dc564878f13432bdc55489a1169d270650588eb01b222141a3839905361ab497589c1139b1e2c56349c181b222141a3839905361ab49758a0b1591221650580d902f651ac1cc829b0d5a16dc4428185278a4a3421389c113ea48649ce89dd14220db49e589cd28821e3c5b28a8b13922c32508c3e7027a24924eecb7b16d22c445478259164927069e2818507320a6c3568355279a0db49e589ab25fa277426f4885941623ac06c839905361ab40bd8a0b03022214564878b1381273634889cc9403280457d4a0fa122405a505c0d905360e64195934b0e360d440c083471415283657b80d316b5282e55f8ab5158a29cc12c8ab2941330ac5624a0795ee43645ad4a0595521e545554077922a01da501cb5b16aa2c645418259160928065af90d9155927764c989dc93ff513c9f6943a93fb02d40b0928e8f4f2a5c9c58a7083731e9c03a910b03711e9e4c0813d07320a3435687a7078a084c29c8083216e27f201ec981078a0a34109839921a200f43189229090e1e9c35692e1232a14e400c89fda7f24ccc1bf49fb8d0a064a0ecc1d924d618ac34e48ef827604fc046928f11dd279e4f385388b2f165c93249f98cae064a4c9c6311326422a4fbc48707320b541f34217842e0912029c1370276014c46949f5a0de1db42c492ac93e70b1c78549f186a2082a024c28d04260e6402449ef8d862ed20fbc4e903ed27b621986270a7127ae2a5915e81e30dcc078865093d3175482c49e789de1c824f2c1a701ca411210ac6332761029e10a80a680d701ac037926693c710d403e49e1a11e492418c49df8a9a152c49292490a69272e05a8161026304c44e543058ca20c12024c1b9009209124eec0972735276ea298e3693b34e4412449d7923a179c3a649b98ea226e43a949d5808a51b24e9d2010a65216636c8858937b41ec88a853893771d1435240df9daa037a4dcc60b123926b601380b5014d259648e93f925ed03662db80d919ba1c6c4ab842725060fa435b89ad12ca267e5998a7d16262cb412c8afe92cb1e6c5b28b2115161f5c58649578dd616c63cd879916f1036606c92c91bae23a44dd8707137a26e206cc5b1278a23a42d7929511ce17a4383827b133e0db44b280d913821e6457f8ae916562a6c596895714f927065878af916ba2d9c5558a8d12af1e1c9c545b193764a0c0209365084e1af436489c10b62255c5948ae916562a6c3338b3692af1e4c57d8b6916be2ab43c389568b6326ec9b284270d9227041fc854d25061af402089d315fe2ba45958b2d14fa2cdc1df85970cfe4e2c3e588c10ef21bc42d849d393764d9421386c913820104941879316222a3c5a98b6916be165c26689c8937723a42d792950bd21c1c4e9879916522ba45958a9b099a26ea4e9cb510df22be45ae89bb15551cd632b873493a3244c33981930d121e7a4e6c299257527262b882da938b196c1ab87349217174c2e8829913b2242a4e0c8e71226064a4dfc34d25d525962f3896481b302ec90b814101b126f632986db0e9126ee23d80d31b5526e6473899f032526de6368c6b07fa31a23f1c5af2529078e1478213073e078c12292df0d3a02fc0d887e2936b48b434e864b032526c62a691f0935b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc34286890d2a4b040c9437d89620df2470c17f05e3238447982f093ef1e3c5c248f38956030401e89f7144a06044798ae10f162b8a479c8f313ee28941de859b14723cd43e5902d21b205b45af878b142528be3e58f35146d289619585b093ef23cc0c086c313ee199c3c78dd716b527de01e8a8f15c63cd451787ca91e723cc5278dd714962ab4479c32b0d862812178c9f711c203042558a2505e223cc5a9878b16a123ce6eb8b530f1e2d3a178c347030251ec47588f3172a0bc2512c32b0d8616c61a28a088727166c86c84cf0a110bc6a3d88eb01c200f42cd814d0b621d5c3c58a1116be2804571902d04220e4c43c85b9099e2d1451290d7164a3bac13f82f08b6300f42cd8b5d15c22df486c8013205a09fc43c90d70b6128ee2678b4293ef238425589f69457192c34a91f9032527de4fb8a9f06560c7452749f7953e51ec5024345872e0d12470c17f13ee219c47049f799aa1b0c4ab486b81a62caa3d4c6530e91158e86c87d90f9a158c1be40c195ca03043d4886b0f162bea3d4c7a901820f24283832b095627dc54a81c7053a070c578814d02fe16542b784e3287a2b9c57787d90fb60ee408e85750f5a1bf4256872e94370ee44fcc11d0df927de43580c0924f2be49f68af090d7375c57c47a98f521e645744867869e239c6d9863d0d0a0a323d4c4ab0b6e1ea40c4486390c62ba23d4c0c10e561ea2375c70722f1030657b879509562a5457c80c10d672bdc3c78afa81831b8c2ec86c315ee05fc57380c515e1028619a82ab0746053c08383291ebe0b8c02380a101810d161a2829d269515ae2ee9388895715ac255817b15fd0ade35982b68ad705ec25589270ad6219c52e86ea8ad705ec255892713ee219c0ba856b0dc6249c43389568ad705fc2ca856b0dd60e8c86483e7165216e443586d693ef17a40bd86c30dd527c632a92cc8a4b1364292499b89721cba493c92702f63352499c6f71649249e0bd88e19bae23a2462c6f30df62c822d8c8e1168512ae25585b111431e6c58645b189560f642db85b10746337406389130d12266a413c599124d096e35b825a8b6312ac2d84821904e16e2255c4ab1042375c1f1889f8f262c42431c79315f520862558dd7159a20840ba8a78904315c43c98b110bd206740bf8b051606165436eca2b1e6919f6381910c8cf70d3c36e882128fa1d343a982af0c961ca2255c4ab0f322c3a255c34f07b223a497785e0854f03cc05d42a58d1a37d2150c2a3076e4f9425540cb8b4e1d641de821107163cd43e5902d1182207c9b98ce105420a9c1528117062e1bc43bc867d0cf6095c065485b9c0608f20b7c3bd02dd20e61e5868d285a1b1c13a42bf8b0e0afa408c343028d1ff625290b5082a22823fdc36310b51fae008800d02690dfe1d5837e8e4f3eec72a4719809e107238bd2bd28d919be45b82088b9f05049e989288b3f167c9258ac08493091c124860b06da1c9a2c6c11d05631bec99e419d8b1a1dac36490c906c24edc489853d268e064a081c3631021033e158810324d1032e108838b0ffa2c24670866f033a033c06585ce8e27244c91c80c70c5a1fc2382c91308561c12388c3c1205a230467093730192045c7f293130e2117f62d385fc86030474180920284c309844624417894a129c20b847f004d1c461e58a3a8e0b244c3f846e194da4362361c71713e1176648986e10bb244c2005c81d001519b60548ac08863493c4318430859f0c8416745ff8bfe4184927466b924a41ba2ffc0fb0bfd12262e484888bff1b0c499419189c61c420c7c18f0322207a2ebcd050eee34322cec59d253d167e2b9847b099620e2273c68d1b5a1c1495c41c589c60712272c57f0a1d10a62cf920287bf194c3524303879e38a484987130e321a144fc86a485531f844d742378b4a132c3ad423589763a720d1c2a3113d02be3ab814d0a2619c4140821107120ec43ec87df0ff622ec3d28803046e08d487682a9019e032c05785ff0bae1fac0d140ad8df61fba024c213078a0a6c1cc875d030a4a3450d84272136154c02489f726c24dfc18183de81571f643ee87cd1176208c3d7887527c6139427380ad01561244336866b085212fa584c0b1269a3cd2289c3b106420a8c289849e81ef15ec05880f70a091e1e3c38f3495e70a040104adb8502004a560c57b28b10b5e16b937e954b1074007800d0c7d2a1e3178a6fa11e09da4a3c14f074a251a530c70703651dce1dc933c8dc3244c3b9842b8ba210aa2ecc6e10bb110ae3448674885310a421585ce8b670a5434685b287c7244c1fc842726ca0f8c2a58a6094db40bc24fc3850762127a318c67909ed070e89781c30c62050a535c67107261ff2534c3950ce208443fe4a67961e1e545864a6587324c92531cb5b050e2c622e3c4cd0b8d23f61ce88b3a52a152c83745b3867222cc2d94217897a0a6c21386c90d7a375c1fc85530a960e9c3ae86a113561a9498a93cb042e18941b6801111f9167e3ef88c70b3d2986364877f0d12064a461c68d118644bc97d4a5f950a3cd456c4a5d884e244c91c80c70c5a094252dc427251a244c128854b0d12433a4e7c219147d1ea657c930b15ed04be1b9836505cd001e1a082930392273c0038df1025e1ea236bcad11e6a29f2183c6d7060d29668de824694af1d4418b83150cb6192c96d496592ca) (ReplayFast.packedGroup 6 0x8440a582c104721f2c54f8a9111e64e2c46f829d0cb602a455180f326b63ddc5b643ed87321aea1afc21105461d5c1af43e7a52a155c2a5868d268a431c25486050ce90ea61cc88dc86030a8c1dc830087070a7432d935b0d3a1a143a887530c1614f212ac1810043151c12a928300420e0c5998a7d07521c4c59643a9832209640bf871b16250e0e3e983e3033a1e845958a7d15a21344594425587061c6c12a80210a8e1c140bf8b33165a06449418a7c8707008454d8b1307720a8c12a8b33050e05fc45687e315a22ba454d814d1656252c07080d30fb234ac9f242558042151c3e993a1094206740bf8c7d07ce2a6c50d8b128043151c3cd80211c0648e406392830c5a19e412a8af716b62a2c1c18b210e361c14169817f16ca03249c588690f961adc42888ff0b2e2d3a1c1c91305460c841c186b7032a4e145b24383876223fc2138b4f12462b7a12ac021018e19e491c86f10a8e380c2db87d307c612840ce85e1110e194c369825515de2b9c1c183ed0a7d09562db80210a8e1f4c1f1819d1c06128444385e1075205fc2ca86d30ca6268c063867924721bc49418255070614fc5678a7b09a22c5a1d4ce0307d90e0e26484cf099a1a9459c946f053d095658c8a8315ae24645a340218f36151c1c18aa900422c8438d870502fe2d945ad825515ee4a54459854b07521dac54582fb8d6e21a212ad0d90fb21f34941895480430c843cd838315522d6c010817f115a1f8c56f86e115ed00861c1879b16b60c841518aa9076616dc90180210fde04743ee87db0de21ebc40a8dad05f6038457b8a0d04aa130c37085971a3a2b7c5a7921303110e0e2a387d30fd20f8c9d084a1033a05fc36f89a3289e0e0c5768a9515de2b9c26689f88707268c407882d0706512c2b694148707513c01087bb070520b654c88218ada2c5a1c1c38306420f74410882e901f2c645508af315ad0fb62f0865307da09fca0586a5127e137a29fc82d19560c8429f886e8a8f151c4ab4275885609d239ac68d07a60a3c10992af0b8e34d4a02869d219a091a2e3c28f20b509d60e4833f04ea20e410c880e8a8f23542a3856f8d1a29522a3c9d115d2274446a83570cb6265c2e383ed03ae221c49f92390de2178439a817f0b2a2cac5898b35164e2b4421284cf05460edc3ab856f071e08442dc887910ca207c2a3851e93a31e6457c83830f3223541ab865b132e171c1f681d7110e24fc2f0873502fe0ec442c8b5d16862b841518321084a0a0410883dd1b7236dc873493f8bc2196c1ab809711c22dac49f49978e0e1d422e3c543132e23540bf89d102fe2a6c5958b35164e15bc26785c693a32ba41ab80970cb6165454d814d0ea21bc41de8b2b16262cd44a5856d054604743ab87d916524f9499e8a1f0d5e2b624cbc54302fe23541ab865b0f321d4437888590fde2aaa470c5d109b227c2435cae910d62a6a46acab70f322b1a437c38326d92166591879916251a3e3478b4b11a920ee7cc8f8f08a63912335c27b06c21c1c33547d384f60dac1b088e127fe274236ec2a304221f4c9c544d18ae21b72196c57109a1002e005832c8b9b0d3c4cb44c3a40604740a6838300420c8415184c284c708442e682628f030d9495c463d972616542dc86fd10f221ec08e902d0f9a436461c80c1170e30f49288c1c87db0fb491c45cd8cf212c443787808b8f16541c985b90b9a30da2b6c56d0b8d18461e4839d251a109c2a589f50c2112262ae854f10b251821ddc3bb188a0edc638409d813a122223fc70712ce18f215fc75f0b5e13a441d8123025611fc15f4a2b8ca628aa20bc587082d0b361c682cc96130f2c94c42d786e60b5a1c8c39116111d6e2d2875a859f0e0c1674111820e0442150c3b3054124f61ce909a85e3145c178442b8bb610aa024d47b00912386380893c91b7174446d42b785722382077c0ef056d276e1b989da89870edc2614b9f874e4f2a5cac54f20dd28a65148ad49723102446f887501e602a45b64b8f96a645945af4b8da2ca2d6a02dc05b109f504c117884e80b73dfc02d8fb897173e3c7f48f331e7d1c461498710970b1d6459b4a41867e29025c1c36127690a861e083bd188904860a6811d0541033e09080ce9703034c5744b7185464d7c901447f82aa11fa5b7c35516d52db697f908296d726cc2f0447f8b0e159c23f82be8a8b133c5af452394462d4a17fca8f14fa1e4454542a1876e0a8c2ca83230dee0a8417f85450a452d8619f929c96af288c2188b7a8f4316543d04b4b8d8e19a2597c04b25f12b965728b94939f047458c435d83ce09d2088c3a10696044400090fa86730d3c083888f05260ce2088c34b07420aac1ae89cf02520444013433987420ce494a910b25a92c763de875095cb0604644434787460d1a536c68d0d410ce619c8dad06e60d9410d8cad0a79297e1cb8347868e426a0f5c70f03d5292e8169372939f05544e741dd83ba09da2f5c2930bd51b5e52f8b488c8b1b5c59443e5878e0aac19b864507ca1b1c8fc46df8b2a1b7a36dd1951ae91b363798bdc8267191436d86cd02661b1c1e391f89477112c7fe4a37895a15d20e5ce631c7e147472940919e8a14747fb407d8396024403e4a259fe2147479f49e794762d72479cdc726322b82394c9e70a690aa6154816e869317542e88728805f0f2428390c10692)) (q (ReplayFast.packedGroup 6 0x892114c3530cb60bea112c0211472008400d817f065a05ec14a83c506be187c1aa836306ca26941c7878b0df21d641c6814b0186006c010838316a22b845278b5d148640b405883c122ca0a8c670881f0192089411482791d3e3a14343869313710e3e0108b5316fa2b8c33884ce86bf0084475432d91d60a541e2861f06aa435c1b2892d05f6194c32d864b13ae1a1c95c42fb8ea63b5436c83c7218d085e17d821700360a541e2802111d60e0c30f8355205a0d940bd8a4f19c24dcc90180c9022e290c13c89c313660f1a10bc02114721e2c01088eb042e2b8217dc02105f62a3c010859511d62d4c5be852315c619c445f86b729020cb450c42fb80422a3c01088eb15c6085e1aa802111d6145c00d829505820b6c10b42c189b20f9a10bc5710b2a0ae42dc887b0f9a21d446f80a901e62db47bb805a83830c8443740cb897a085c14d83ed06da2e7c26f88e5290246e4332401b819605d401082fb06be032c0bd88630b6e3374a28840902960e341e183ef271603ec3e587cf0f9a218443d801b0eb21e4c2cc8b29038205fc456895b148e0e3c10882c08383138c0e085b8803700841af80cb05f605ec20488630b6e33745a98b37076a006c0bf88ad12b6291ca218931071d006e0108b5308120f0c1f7938b0f9a21ec3e7886101f651442ca84e310d216e427d86b7091a109c00d8a46878700842db93a119b9006e5a9801b166d0e464998b7a85f70d7c01085b7250651ec86488ff278a102466e886307024e8435b8a4707de21a4108817f05f6256c1c742fba7161f2c0a587d7170a0b02065c35f2506032a11cc34303b70b943a840cba17606041af823927da0084254946b0572032c5568a9514e22a7c55183bf0f4e289c3e58a9d1182239437887790cfe2a82065c23909520084a35835f0eca032c5768a77124e289c57594810d6e21a44568acb09a22bba065c4a904720d7c9f683d9004251ac3b283bd019605fc456895b03b60bec540866715050bee3ac83bd029a0e3417d866707224e2c3e58b190582084456b439196362b643a586d685f70e3450b8b170dba2d220edc0c30e5600845a98a8f16d21e745718523164a289c4648211168a223427c86590b8233fa065c3bd06be08e49f684a9004251ac26680cb03b60bec542858d14f50bee3ac93ed071a0bec58d8abf072210a432d867928e10bee513940905f62c521c8c3bd15b22c6c108812083b72a0458b94091691032e010946b095208e41af93ed099a0e749f8801d04fe2aec53984bd07860d544ff80cb15b2076c51482fb85f65202065c14d0422032c0c58390899b2d4c5478b69144e21a43c18b44847306041af84a900421acc5268239115a51ac266878f09cd13365a98a8f15c613445af423983020e740108375047214fc3c78a8b16ca50245904239847200841e1833b0d5a0a6c2668a8f16ae2da229fcb7b050e2c9227bd46b09ce1e3c5a98aad15f615b45af44e793422dea11cc2391501133e5718b8f151d13360a6878f169e245c54580cb15bd12a6010835f0b6e4a0ca3d8cdd14a24e841f7840927161f2c8168a010f26252a204ca49151d0fbe596879316d10e3e592879316250e0ea28802114721f2c1c1887486bf0e3c1af43e78cb210241f89178871f00840bd88e886bf0d7c010818111d10d7e01082a50fb21f3481688eb11d216dc51c945110ea0d541af8383007a0a6c25e89cd0cb61d4476a915b113a1a8c33284de8707148c3c58b51145e2b821afc021054a1f643e68a3927160c04a2888750152237c079902d10f2209c2dc84c910620b6a180cb670f162da216dc9e714321e2c2a242a5949e28043c58ce114262be20edc59505b504860a68b70804304840bd8020824300841e481db0eca0e74a3d82a502420cac9f687e92506100454886df02fe2af45398301124e50245734301905a502455f42c3807a0c02090c021129a0a940ed818102422a645548a7104b20dd4551412180420604090835f058605fa1afc7e307d22b9c57b8a7704b22bc2161c021073a22cc573828715ed0486010947b05720b0c0bf81210603184453242c3804251ec15c928707d219e450184f7162e28d45a7412194c60b0c53a8a7b02422a2a161d45121b21f643ed87cd102a21d466087b710410a96010871b02fe1b7c0ed839d003a23f438284a128f60cec0c08a6505860a945508a93153e134453842c395ee2bc40c88a76854b0a94541856d15010a9611c825515be064456c42559e6a1f2c81690d9157908e65a781911691076e01082b9129a08e415282550b661cd4a028a310b660a540c086ad1466449c1b283e705861e545ad81db169d0b0e5a884d116b909561528a05029a08e44a689dd01c209541de816d0fb222ec3e68021067606045328a3328a228c41c688df1e6a282414e83010eae0b0c9f243018fb21f349c59451205a21e45a88b671722279c2dc42a58a8608e60108239141628141af8dad0fc61bc40bf93f706020c7c0df82a486bf08e4502814d14160a8c010894d0792277407083b704aa05b43ec890b14624f94504875706a22de41918d1c84ab23bc4ee423980420f2411c829507de0d942b784e6847300841e4825507da514446d835504720e0c55e8ab1029a0ef486c87df14e62abc55a8ac7071a0d7a11cc35505722aac54c8a95152629c43ab838f076e) (ReplayFast.packedGroup 6 0x3043c681c9007a2ddc2b78ac28393070c060803d0392006c3b2823d0f2e216c6d68c7512722eda0e4c01b038603043b2803d047a1e5c05d8c10834f0d5c98e416f8cb2238406f40cb851607244e283c681771a341e9829304e902860e49394807b060c00d8af5030205d400d803d014202ec131816f154e2c7c0d38add00360534598875724061f7c0658802834f006c1a7810707422b0c0d38a1d0532196c072824324c202d20b7d30b043d02ee0c08175014200f41318107060e087c05d81438036096c59840bb8742041c1a1893b029e0f3c7af87090286083c08b801b0eae2a9c5988b6316b205342d083bd0712138c069816f051220045a6828101762b7210fc01b16e902860ba80a103023372050c03d0142060400d821f00360a4413142a580360a465ba82258dc62d8a10fc6d10385028606280a1007a03040b4876509ea053c11283a1020e0aac7af8335281e4b642f1821f25e5098e00d8b0a814300f405080c500361d9427a83cf04c608940c08c5684c70e9408382ab066a1ecc148940f062a506496d91f6844b006c63240a18142031600d8aa716e6031458f40a1803600f411293350141089600d928318cd02860508b74807b05d40c1801b007a2a9a065c0d316b100f60c1801b044a00f4065825b8f1a2dda112c03d044a032c0c1801b15ea1d5c2618543163d08960c1801b01961b4401e4217918a0e420e7cae9164e2cac5948b2d07fa034c77641c7811a073c9ed41c380362cc20b4c01b03022cc2065c1830183006c9418b74807b060400d8183166100be4a2800f135900861d280b520a1006e017801b044a00843cd803d152e375c554403d80421e64112802f15550086112802f00422a6a017c02f004216dc4748cdd1bae008400d889f15fd00be017859b029a008400d80cb1bae098c01e88c302fe03040e183bd038e0d3c10b84e302d205ac99e87d90fb61bc43d6872f04b61e648bc89e6851305341544263805e032c6eb80210036071c433817f0386085c13180c11b5a4a04378877310b1098e0b48021019600bc433817f1bae071c10b84e30386166c0a683bd02d61f643ed87ad0e5e096c3cc8ae116ba0a041be425b965628dc59a41698042032c017886702fe375c0e3821709c6070c486859b029a16e437e887906b60ecc8168865104a2cac4cd8168842f00845b387991659070e0108117023a050c42c40cb805e166c010801b15fe1e6458787e9033a2c14060856d160500be00d802f042e0fe42a5929501820ef42b4803d02fe109c48980cb0bb209440e18689023a1dfc37e862709921a6a10bc2170fc605fc6d686f1005e032c98f86e30bb2070c1dc811d04b64cf4495425b838604741dc825a842f00bc941802f00360304065931f0bb20adc3718165042d096e06586e3289e1bf20e1c02116421e6c58940cb8042006c4508afe805f255c010c02f0386375c065801b0956008452641c38196006c0bd8a96819700bc0658dd70385074e901811d0fb24cf43e686d68387032c52f802f02ca51ec01084f6819700bca3d8021003616dc588878f161a070c01e80ca8387060400d802f159a51ec581859b14f21344582402f805e008447581d3056e0e5c00d82f10cf60c0427183d915ca165425582a50fb240b442f88790b72132416d88e50cb2520412d83f0805f008400d8a44804306040108225038605fc1ce94510792006c01783e31bae4e842008263159900be0108225038605fc01783750512176452d8acf15be2a4c0628ad88513008400d8acd07520b0a0e1d47b044a006c36187e3250e2c1454b8b030c620302017c02128f6070c1108225129a006c01785d9068e030410b8a711542134454f4217877a253410b892b09c60a245ad86ef16310a26416856d018a2d3a10bd4510dfa18f44e7402f803600ba0e1c225129a006c371802f94f22c142688b0280430084195817f044a0f241f6801b042e2b3454981d3068a00bc0e380c103861bc456c83bd05122b3a112c01b0955085e010832b02fe085c2ca835528a2006c131829d068a15bc53c8b05152e030426883931606089458042638656006c16084c90a860ae40608263152e1eec4ba802f0cb2238447c869a85730a54536426385721f6c3d685950792006c559802f0a0e1bc413f8263023a40fc55f426396362c64271826285832a442ca85090573006c90182b915fa2c640e990d901810ae600d92810182070c86c8b04842f0d541959451003619dc0e38b6f15fa29e454b83b9240604743ec87cd1e6a2c0c160896d0df900862d88a670037085c941802105720bec00d896506590bee10b93a105f5006e00d821705f60ae447f93a1276e1b241e387b10326192c34d84c9065907561a182e503a90cb6010840907de209c4e442fb8572008466a42b98036085c024947b03020e7415c893d06a24fcc0bd813d0676187c14a82fb09ea030c01082b9149a0cb494694850a9a152c35b939d0a6e05fc29f8869109e27da196c4cf0f1e2d3c5458b8d15bd0bee0108217003605eca358181127a0cec1ce861f009251ec15c837514062d2454284d115b1085e17d832d00360a540bd835f275e0e6c32d8217004228e4180946b0d4a13244e4432d80422732112c6590a4a037a10bc02111d2060410b822505f70084474422580360e64010861f11d5085e01088e9042e))) (q (q (ReplayFast.packedGroup 6 0x423c529422984c61f2c9c582fb045201f2124c78d054d088e0c08020830b0e9c1f1829907f2109c2a58589049103160b1827280e70f7c1e386a08093087c020c04100e605ec0c2837500920bc416182fb060a088c13180c52715088e024817b1bae296c196407385b601cc1a38181058605ec178830528f60c040bacf35018b1f2c81690d9058101ce16d830704c60604161807d02960e2ca3d8301073a0d44840829d060a01cc10882a71e6a1d649e84041808200f60628021007a05fc3618cdc818b05d466e83f90b120bec21386b70586070c1838223018a1f5c131422387f2162417d82b5060e297412c826282eb0ad4034830702ea0bec3718263054633741f4817f0dee49c438982f082eb0b0c0e1830702ea1adc66e89130fae098c128932f018905d616d81c305860ad418388ff018610242ff826300fa01a41a58eac80830c1c0208dd702e901060e1822300820b0a111d30b004101066eb82630446109c02086b70fae0bea111c2a308d2088c1ab807c88d34e8447f937105f5088e16d8157075e030c2048ce900fa088c32d93a305f510d62d182c0865b0cb415440c58dc61b0c17d80c502fd10ce147908487372a1c8db439997320e641cd8e5287e717541f94413a6ba3382088c1111d31102618080b105850fb61f68882880f18748c344018aca31221f7c79715190fb64be804f29050f9e75c8fff09263f7a1ebcf1707ae3c720d8cc291d85011e02381b1230105de7db81771f610f5e2228f1087a7192c3298254879f15dc64c43c3808a459a1d4c7a3083601140a343a58aae16fa1cdc4491cb50e6622a8a3a872f3e547d0851d1e6d0e4e1b0930686f31bdc36642cd9f923f3c2478eae844f0de4482422386420a8c16685770446089c0e0434d869a1d421c8c04b0ff10e3e7c78fed04ba3bb21c1c4071c8d0df67238fb1089a3eda1bbc52b11ee159a1b5c4ad0a410d7e0be8a9285a30a54168435b8d6e4afa168c29d05a10a26082828886a7136c35242e386ee0004171401380260b020e3c299038d032e065870311ad01a61a98cdd00d21764112435383860ad41928306855f0abc1a792f083d70d3c096851503d6264c48a433988d2011420f424d8c6e093200dc01b09a50cb600d87c08653006c487430780362c7a182c01b15e90c0600d8b4c85f7006c5b142f180362a9a16dc01b15b90b4600d8bc88587006c54442c180362d6215ac01b16e50a9e00d8b76854b006c59f4291817e463212dc3c70d8e09e212ac7610ec6064a119ca7315762abc12a8ab082eb006c5988b1f06422c2a00fc299074e1af400f830482c70d848e841619c064e7a088c27f115208b41178e86815711ec06985a10afa1d5c0a580ab21b100be47f89eb09464be2010c01b02220084060817f030605d49418b0b16622b745538b75029a096c00d8757254625dc017414f80361e345ba4123828a1d4a082c105174e1afc5d541058d8227ba07fca0f0d6e21cc84890188173127491140b58e4e02d480484511fd102d622a945c80fb006c561407785da29ba03ac01b16622b741408af480d3006c5858b31064e2dca017caf50a262c7a010c18102220e940c18175005e02d4109802104660a3c4d4824501720584885807500d2505c447890900ed008605a802f051e05d4060817f00fa42dc01040b5805e05d4070407d825601d429c407789be26ea017d283020a01dc060817f02220e942d7870700fa00bc09b8123016a058c2a6853311ce427203ec0c102fe044403e87070b5e4a0c0ba81830256261429b84e1279e251c00d8b0b15ea2cc45ba8aa7163e2d8c5ac8757029a0c8415186c50b4a43643ec87e1101a37ac16882a7169901f638385af025a14548c9807b005d01de08883a5018205fc03b821301fe1c3c380807d051e26a40108245017205840a78123251d053e147821306d6276c1ab8097035617aa03ec213001a04ac21a808f00fa2424147824481ff044415c80c102fe4c0403b821302ea0e94954892501fe058c4e589fd016a0dac15a828f1a6a23ec97041058036060c152407782ea03040bf8111074a053c1488077020a04b409d813702460f5c05a81630a9e26b416085311162194c20942c1820a044415cc13d22f104160ba82910306041415bc6f10553006c57a8b77154e52945ac4105829e03040bf83a5022205d4941829100ee060c0178539255224942aa843301fe058c05c89cb13fa02d407889bd056a04143348193138a22ba082c0c102fe044429c843303061a442e981050b1611740a38357115d0a96598825b84b62dd2082c6590dd903fe08280ff135901de00c812b260210d4047870f13c60f5c03b88b106ae197c239860926050a46060817f022216bc3839301005e04f4375402f8a6e4aa449284f1005d0a2e90581928223060c088428992822ee213acfb70e7a3e8a112c01b0dcd044600d8b3116e64a0c3cb8b748183060401ec175003608940c18b3104b6006c0608183007a044419c8ac2844b08940c1821e844b03049858111803604440c186e682230304083803d0eca1d740ba832904ea08941558111066a25c2112c01b0182060c0ba80c5044909d60608183007a053c81e80c50549090e38186b48183060c060423d8e724062107c20f0f121e445f2420f98361e5c5f341c98d621a2c38f40c180362c2c0c0801b0386) (ReplayFast.packedGroup 6 0x192c32985831ea241bc36487470e820d8c1b0836503260c5c52b8279037205c20a7d283029e001a0acc7172481053e0b9814f0b0616fc076819f24f21a947a8905d20de1b240b0836306c2056414f8357012e4c3c3a888b70a5e0c4c98a41598b0641bc1c0836106c63d440b086c920ba4a0c0b9814f0d4a4e842df85ad0b2603b40cf927924fa00bc8e0867902fe0a7c1ab87510de24c540bb811702760e6453f898d153a0a848ff81750fbe1f2c46381590ef225420bbc67906263c9c1cc814714fe263407981590f962a740bac8c1205a0a849108779142105ce0a785830b7e067c93c86590cb61a549d091c11ea2417401781610e8242fc0bf940b02ea04ec0b9417587062ae20b9d40b0115053e941876502ea012426d927909ba057c4c6858320de0d849d0814f0da6106482e81611bae1a4c34b81772382423c91a91b312e616a4006807902e64a941038233152105dea3181772222502c1ab82ba82eb053c369816125064e84349869727e212840ba84db24f213740af8419131a05ec0bb940b06821d44378817d01c25054a259443039e159414094a515ad05ee4ad91c082eb4a0c003414f8eca3d44024834326a6053a0b0c6d310f9053e47f8f5109bd052614784dd03e5050e0c18a7e825329fc0908b43153a15f43ab8731162a02cc2d5814b16722cec575847b21b216943c387d915a6208c2708ab9137e2c04261847f02fd03be077837e824329fc090881b15d504863b88b27033a49e40be927d025205240904129974a308462f878718b904863988b15064221bc41587cd27164e8459e411188f61d6a07bc6d31ea1028620e8e6f083501f681a86090332140c23e841c80eb452c79940698796028201ec7570335007e0548162803b0604003c007056a007400f8789054d007e03a801e803b0074024401f803a01241618007003e00f4009801d056a01a43c482a707920a5c03e406985b60ad4183826305460bc41dc814b0082087c3ab8789054e1f8c160830527ce436200ec0130e360a9c01e8007003a0ad2009c03d000e0ad400982a700d200763c4821f073a007403e40698f120122009c03d0792007c1788007056a0b0c034807504c60c8c183807d052e0b6c07b8013043d03de03e8323060e0e340a5875701760b0418290d9077a08443ec87a50f9a0af481d406980d2098c03ac111007901a60bf803d003e001c161806905e205fc15a8287060e10ac19d8075060a02ec03e407585820ad410f86c10afa05fc0c882fb05e20ca412790d901a602ac07087d906021f345c882a5086e10947744069800e0ad4161801f05e20a1c0098306807b062400fc00702f633740bd807d003e0b6c01e800705a608940b093c514ba443c0c2401f82f6001c66e801f05f600f4092822101ee001c0bd806903860b0c16980c91c060c1403a83b10422127c414882b0ffe1f3412f938b037e478c131401f807a05ec0e18007056a0484382801e807b05ec003803c81ef001c0bd80f7007b00f411240f7800e0ad4161833504c6048438d817f01ee064438282fa824305ec0038cdc81ef05ec0e18007056a007e3cb821e80271c1438d82fb032205fa003c01302f6004c003801f01ee048415340f79186178444389c500f9007e009812501ee001c1d383cd20de152c0b9807d0352071c00f40f781ee070c10f824903ae004a07bc17b0025001e16182db0026052c0038e030bc2075c182830700921d5c0bd81c30a26214c1314007802603dc094800700f904a6153801302f6048609481c281ef004c07b830102f60a9c18282db038601d409081298f1a0122090c2a702420d8c864814e82430d0c09283cd04220a9c21a8ddb062e06fc37881210cfe0b02090c3bf04c21de207bc013058612141538305077e05ec07b401380260c04090818902520bc4153824f056e239415282c108f619fc11b412983120d54009830105860c1416883c50b8a087c4c082db016219c445f86b7034e01f207bc24f03860a9c3ac830105b601d4108814301ee087c6eb82628243004c18082f1058604a40c4835502ea299416d401380260484094c305252a1a346d685570dfe1a3c32990c7031104861618013033a087c1ca875705e204a4131812103860b0486c87d90f9a4e2c17d82bf0cee05fc261830682430ef41aa832b14ca05fc16082db21b208443ec81210f9a0c1c9c5867705f504a6009818902230d1403e40138026098c088830503120d5415382f1058651ec10f857d05820aa486c867f0de21f643e688bb1b8e4e2c05482fb0e9a1d4435b86cb0db2192c9f185630ffa0b6c34c86931369004e0c482f102220c14153812904fe0a6c00982da8253062416182f102220c1418e821f072a15f4283812905b60b040b190d9015250ca094c18905860bc40888305054e0c7410f83950afa0d5416082a921b219fc37887d90ac60d6c3a641118312093c1e282d10a0e06241618229049e0b449f8821f0afa0a9c178939904c60f141aa861f097a0d8c1b3836905b6269409482510f9622e481d8dc7271603cc05482fb0b0e033c0da811116da105c16485b509324f8c02a88bc84a30d941b183c50b4e0f0481688c102d6338408b80c9062e4c4c92942298312093c16883c505e20a9c2d383c105860c1c30f8365045240b4460816b19c2480c08b80c902fe494c13990d70cf2)) (q (ReplayFast.packedGroup 6 0x30ca0e7d1ab28ea02d2056c6050e3101f62bf85a90fe613a4a4186330a1a4274006807c80ab03641c190bf06f90086010818300a901e605f91b280ab008453085af00f216fc34987070ea204f40e780d910ce008438387490b5e01e42df827b06de0db41b085e925462984398875f0e5619ac29c92a900aa41ec4b991b3114e1a5c9ed80bf26fe02b411981a8839f00842c88079804229842d787070a9a24942998079057246ca010c5e900410626262854109810086195818910ce0cac01041c7a2aa13a44e94197a0de065c3b541c38e02240a071cf470a3a4062043c22d0bf6094c1428807100a225c0718086836f1834028908f08b2001c88985bf02a318dc03d8150836b345453c41b189d246442b3419d941a2aa205ac0b508ee03620cdc42501b104ce0998337005e4bbc12183e4830b085c0bf4085810a0614745822d1d790616115822f1ee506060c08b7d16f21e4459a418183022dec3c68b3283031e243cb8b3682f7083c60c8be30f1a305a0bacab702d32b143c88ac8820f11d41cc80d881ef270c12d4041859a3a9c2468eaa803b518c06c401387fa0362003c007003a337402080f70bb20074112800781ee010419b80070742004c08381eb21f501060b480f70082219c00940418082001c0c0822482d30a9c0038041043e1e340b44013802605ce060817e81ef088c00340d981b203dc59341438b5213a40898f7503ed04a63ec87cd1b8e02a497c412189b6521a07bc1870549036606c82a501660a940a180f7168204843cb8b428243048457583b1054a2ce407b8b410b0649e456982810a0a0c9c83783a3160103de06c80f7054a04840be8128829f196c1a641258b560c0a06cc0d91689048606c8b4510360a9206cc78d01b22d0a07dc4db135503de0c182a481b300643c88b4080a7014c396823c80a7405c39990228093106420f8b2f1c4100be2a6877c804716a444440198eca0494024818500460d5c00c864b227e3d4200cc02306ae00bc0c28765024a012493c927d0e56060c0a2814101864e84029801902ea518c84780ad157e29cc07d8d14815b38d47618eb301b220ea00cc765024a01240c2802f00324e840a78a6124f2060c0618023028249f44c68e771d8e25443bb8ecb0e863d4200cc1250eca012493e802306aa05fc0be8185030600640908357015900663b281250092160c011802f01ee05140c293a10b061d7402980b528c616ec21b85dd0bb6006207bc36720dd014e07b8418804700bc0c28765024a01242c1817d24f249f40a781870306014c329864b0cb6390c06181b1033a13249d0869902e610647a8906f03b2066c35b87410f0a11e40bd940b01c206a40118fab1f5a3e1c7ab8ee10462226a011d40b0046124c2b283fd16aa034c7724023a8162fdc0da802302c21d6a0dac4011872310c61a87d7171106763b281250092014c32586530b06053c0ce419b8b06066a017c1850eca049402493a109b600bc71041b180a6192c3298765024a01240c18187030a49e42c1814f018626340bd819d8b7e155c0cdcf5120de1b241b2891e82f71d9409280490cb649e434c817302e3502c75040538eca04940248183030e06142c1817d24f249f40a793a31daa1d4c3a886d3033a136c0618419036a06c408b81370f7a04eca31898d033605fc48e812b037241bc34e80dd00a60e040db81e102f605c43e58a9d149625420cdc517113a1fac952819a83631d9409280490ea21d4c36981b5030a4e8c0ce84db083216ec0c1927901861bc476a818702fa49f40e1817f24ba22740e387650092160c93c906f0702073c1eb81d10362075429183c103a629ec07d8afc83ab17dc58d87ef165907460d48a9f154229c454d859f1545073e58a898d02f61f2c81692031539071e09f889328c6066a0e1c1850eca0494024858324fa053c48e870b20de0d94334855d0a6a46dc4af41b5922614f20d4ca3d153d06760a7869a8337082405641858eca0494024814f09ba196434d4171818626347398e7d1cf239c473381711cf505d678e8e3908a63c4200cc439002e006427941738eca04940248583029e192c32d869920de0d843c041718bf2170a056cb1517be2fd45e780ad173505863bb8522824b0d0c0a7812526ca05cc1fc854f2416064c32581da824b05cc0b0814f024a51ec9db90c906c60d841b291f9030a064a092c12502ea1b4c0b88238830b0b941a181d5062a074414f4175829e05c434d8f5106864d4c26f4125829e04943b6876b06ca1f9a092c12502db4a0c2c18006824b053c0dc85db02e21a6c94193a11bae41bc94683650cd215740b684df02ea062409f81250c8e02520bac4df02ea06140c4812510210616a03896920fd05d6239946d03120d0c09283c282db053c837838106c20d8c94685d302e21a6c0b092832742375c25084dd083205d4149834114ae1c3ca4c817f02fa05dca31898d153a0a842d0817b0f9640b45df816c82f729fc4ac815d15820f3a0bbc36106c607a473a417586861d44387817f0d6e29cc55f8869156505c60b981612506053c32986990c96196c0c98175053e05c43638583074a19a20bac6530c9605cc0c98161029e4a34a42829507c20cf42a7874114ae0dcc33441738d920acc2a6876a82e30a7c1e5821b0cd2153c3b5906f0e8e1d041b1931082c34a0c003814f0d3a) (q (ReplayFast.packedGroup 6 0x3fac1249012867b487c22d82088677397419ccfeb04523ffa19bc23d1fd50aee15d86f4865b174c20a848286570e1c1c28a7486531c3c096892486473ea47da823d1c8d0c762c28006862f066c25f41ab867e06aa099c57b1e6a492c09943159c8e08a47d443079f6e3ea41138fb0860b0c0426f43038cc61b52180c4dd000d0bee281941e8123024480842f19df63b4c28e8eee85c70b1478d42db88be1a4c13b40c58426031216bc74306b10b4e1798bd485a33bc4777822d1de50b367768eef044e3bca161c2c31dda09241148ef30fda3bba161d2091102174484e8ef304663bba160c12b29290afe76182bd9d66089c75c40bb879648848ff80c9022e03da034c0bb00d1072610c8213017901a60348b6103923be215dc37917b21bec60c42b98eaa300a04ecb1b16d2068c583405781ce015c04e42b58b52323a154c02f01110a9e8478202854b2b54143c00724f209ee3cb8b5084db3cf47e5851d1fb508ee136900283af13740cf4151830e001a0a4c75107e205644ea899482332d4c5718a8f15f629a45be40f9969e2b7c3388b788183444c8e6400b800e16a40bf80f90016001c2d58b37166603043c488771669030600385ab030202a408c8b2d000e16a40bf80c10016136c59585ad0aae49e4a3482b525a6442c21c819b04f50466599800b000e16a40bf85ab166e030453e878908622cd498f8afe8017001c2d4817f0552002c08c4133816219c424b411b851e058c21941199652046453e857b000e16a40bf85ab166e2cac23d85ad15361d640a6811b165a16743e5818124f2191208dc0070b560604003811914fa15ec59986e324f22b44058800715fe16a40bf85ab166e1bcc2d68a9b165621d4a5282870f962ba458981d7156d046600385a902e503e6154800b800e16b454d85a902fe002c59680f9023a2c4c33e811909b6521c41e82a50d361054350864b145608ec36392ec8233006459a80070b5a2a6c2d4817f01f20474589800b165a19f40ab811b0152030c6e387cb205a04644a5411b800e2cac594847b01f2006459a857d0b5a2a6c2d58b3707821d640a685a902fe164c08d8dc70f9640b4460882519c2146c3bc84b50b763b0208dcb2900322cd42be80070b5a2a6c2d4817f01f2047458980b1000e2cac0058b2d0cfa16ac59b85ad153604cc08d824f0cfe034c0708efd0b760a9208dcad10236001a099cad1000e2cac594847b00162cb433e85a902fe16ac59b85ad153612444b7811b95d204662dd807281f3006459a80f915fe0e542be8157000e002c59685ad153616ac59b83c10b5205fc59585930aaa23b49b9947f0fb203cc3e6884b11763cac2728dc70d6e02a43b4883d1652191423d80ab09222ba4147814924a903e60058de71659002e00385a902fe138c2d68a9b029a2cac2d58b370b26006459a800b01f24dcc3ec87db0aea1eb41b540f980322cd400385bb0b5205fc27a80c114fa138c2d58b370eb216b454d814d1656164c2ab8117023a2c4c1a180f90fb21f6c3f087cd0aea1eb46f5903b1b8e0ae428f8b2901e602a4378814720e607643a840f9800e16b454d85a902fe04745898343022e002c2dd80c114fa15dc27185ab166e1d640a68b2b0b2633844a584af079615244e187d500e64e2c322813315fd002e00c8b35000e16ec2d4817f09ea030453e857709c61cac2d58b370eb216b454d814d1656164c47682a702a2046c08c811d1046152458987d90faa0d0c670903b27163f3406680f9001505460038b2b08f62ca400c85bb165a16a40bf85ab166e16b454d8593054e045c08e8b1306860ae47fb815106321bc492e8703294a23840b783e515d10ae61e084b9096e147420942a789c60f049b9933d1e8a1f6c378813d0f5a1d44290865903350a9600385a902fe19e42d58b370b5a2a6c2148b131656155415a867d054e1bc4a528ae90d0e0f1c15282b7828226ca15ac0070b5a2a6c2d58b370b5205fc5958b330de6529457486870d161fc40c042a7800e16a40bf86790b562cdc2d68a9b08522c4c59580190cfa2cd41598ae9054e5292159c6870d160f1c2f387a8854f001c2d68a9b029a16a40bf8b2b0b26155c2bf867915d2252c06987d90fba1f843e687af054e2ca425380a91b8e0aa60608a7c854f11ec4d78519098d0a9679584e50c5a0662136c26d2045054e0aa815301290a863a28924853b0114050429b824e4a1214bc54d124a4924044429584ee502a142c045083601862bf806080fb16a403e926684f718847fb4273944a3f7a131c4410c850986220840484bf11042014253888210ba128c4410859036622b80d88493114c06c42438996036211ec45101b108e622780d8846f0ffc06c4233889a0362118c44b01b108b622480d88453111c06c4227888a0362112c44301b107f622a80d881c7038c7fe4125853204920bbc1fd02ed01d630c8074808f0e7c0234073851e01ca111c37b044d087e1d9947e8437488c4b1420f804221b20fbc36305ad017e02f840683d70a649ef41e198820eea0edc36905c507663028338821341c40034025821200920ebc5a70e21005612a801483ab32143c48c8083a3074c0e881d50f221e3462641d5989e1e5c62841d383a6329c3cb8ca883a71e443c68ca483a307443c8878d0cfe2ee41e88c2e83a307443708bbb0f2e2ef20e8cc310f2e) (ReplayFast.packedGroup 6 0x2d3c0ab801916a1055e5a7815716a6054490e4157800e1cc40c1814f962e2a0401ec237153e0624003803d01da2d4201ec151165208dc003881b15da2a7c3ab8797169e00840bf84c3160600f40a78aba807b08dc54f800710362bb41de815102ae0bbc0eb836106da00f20ebc151165208dc54f800710362bb42d590930cf21a145a383d121b22b543ec8abb0f9a371c3cb80a9169e07ac29e416b848e0af208bc65b05260d4a057c2bd000e02bc19283af0b521e5c710811716fa2d4440d84810a09045e00385a91c420af41ec8183015e0c941d781d7033e05f4160852316a62ab45af815f158214142d287cb159209fca21902d02d6486c08b80c9039a09dc84787288583001c0cf83e90d8606245518259152d02be0038b250f2e2c8c3f1819f015e05f454c42bd82a22b4456f82bd02a208d40bf8adf000e160c56885a902fa16fc549879103122b8a11ac23502a22b4211acadf046a0af63cb8ae0846f05f40034235846a0424566423595be001c1938183046a2b3c37b82a324e20d7a11aca7515be1e5c3c8819115c22b8c3828ad8843f06240be81a8831f1214099c0071036148c0a88ad101a3034400340eb81d600d405883050312148c0a880d114f903ae18280350312148c0a88b2901a31e441d380bb8f1a0a1a01ac0c3060a057c01a8b4701761a6413b81ef157502ee34e830502a2062418080ea806b0c140af80c302a2062418084c9077211ec01a8a8f15c604cc5be858320de0d841b2827904fa1a6410f403583120544182815f0772033406880c3060200d405d869901d70a4c0c78423033603ac0bf86150582472a0c7c18f239601bc75c418f828a063c8d59249236e16a42ee85d10ea216f409d9155032e060210fd08f1b220114075818f857a3aea075c4bb1d6e089c76640bb873608d4751403583120544182815f077211ec18084c904fe09dc05d8a7d15a204cc01a8b3481770c140af827f04ee06240a883b908f6169419580bb0f1a1e4410f40bb87821d6418281510312053418084c90af62b043e587d1205a20940c7884d26e603ac24a82370b921f1401a81810d3a051432985e50c560bbc05d811e806b00647a8869d0c0607bc01a43b996be0eb6595878d0f222d7400c8b5a874f49e400c8cc081a72c640698ae682232aec55e8ac91562270408843a595ee17f45ad428796a22a340588ae0831302bc0b2c81b000d02be0038183003f054400385ab09b6053418084c9031219e4849812706c20db41d6803d015e49e40b2801f12962cac53e8b350fb21f743f085a501a611ec2bd83950f9a1ebc4d7815d062e12fc27080a902fe108c12590a10a6a04ec0b186990039007e0b280070b56062433c812721260d8426d815106da0eb401e80af24f20a1c5ae8a8d21b21f6456387cd003d0a1e0b280070b56062433c812721260d8426d815106da0eb401e830109920a1c58c90d90fba1ebc18b817f00421e5c5904287800e16ac3bf812721260d8426d815106da0eb401e80af060213241d2828702fe0ee486c87d90f9a1e5c5458ac5003f2b0414c801e850f480c3ee87af062e0a1a1d2c6f106021324010817f24061fbc3ee87af062e2c1449b8abc862f1684069847b062d059600385ab031219e4093909306c2136c0a8836d075a00f40579279029a05941808a7715d22bbc57c857b0b4a11ec3ab83a702b62b0407980a9049642841d287d9104613843cb8af700423cac0bf84e315e10e960b283a4874f1f2c81683a5877e50f2057c151000e136c26481c1015e29dc5778acb08f604cc9378af88383252c8788644815f07044668a8314ea29ec86c86e1015e0c9410fca8d00322a2a0e0c3010992070410f8ad70d022d7210fc5a501a611ec86c87870fba2b843d784bf033605fc010879715bd07069378006807b05345a38b2915da2a041d28b1721b20e1c3ec902d15761f34414821f28362b540e083dd160600f419282a596a2375c5a7421fa4f20a645168b508313054400385ab09b606243988127043e2d1c5948aed169e0f44152421f8992087c93c83a702222ba457b83b18f2e2be21d3cb2b16b61e5c5ae421f8992136c1d383b102bd0626264800709b60e9c0a8814d0602062410f80c30762057c68385bd077604445958b1915ae1a042898b5d20e22c121ddc0070b56424c1b084c90602136c0c48aef159611ec099906f15f1087e2648301000e136c0c4816524f2087c5748aef15f2169423d83bb077f00843cb8af6877705fca1e819b1195087e003927909920c0426d818902222d745958b190eae0ee40bf85a1098604749018b05157a087c3ec8299069603cc3e6866d13c90ee601082878f2e2d6a0c4cb4716522bb41d290d907a21f7456a87af0312066c0bf8021050e2d3a1d8c5650162044456b43a7950229dc0888a82874b2d1c0698aec87431a4c7fa4015a5ea00521cec19b1f850e6679d83db1e790e363749002871712640278501288d0e162c091b08707060c00343819fd6404c1138ffe837b41940de437f8ece2cd21bece491f8a08a47e5437b9fde400c1148e6086f33f8c72a82291fed0c5618a8fb086eb1c64280832d8ba20cb400b909c86e739741188ffe86d749748e08e3d20a90d6e0aa802686a319bc23a405f84923fb47768eb31f1e017c1a6d0f700550d1e8098fff046639721a2ce5d0683))))) (q (q (q (ReplayFast.packedGroup 6 0x3ab20fac0c3154606a40ebc0131d6506b604b832a825f393c7c988a31fe904060808629019e04bc6b39446825f0404314812f0cc20d2c0cf80cf062606b434a81f50342153c0eb8669131e06020ebc0e5259604dc3d58022835b075c0808629025e198408181ad126e261c109907a835b075c0808629025e19842f6838306260a9c0d682d5018602f44d8842c85ab12940a142a786960a9a0ebc43b020104be0978145027e4daa097c103025e27a40eb813d0045075e9b58137004504be301860507fa040432b8629033e059411b812f080a1cec0ce82ed1dea1d9c60b412f862606842a981650cae181c30186050282507417590930d2a0b540eb4101886604049b5813d0551040621980cf0626067c08081a1005e0aa42a78533027a1eac339812f125d04060cf84330862040406783830626110c220862707ee1eac39087290cc213bc09e812b021647d421a8027085a030c0a1444186261102221c19f02020c4c326872904aa04f409d812b08de10d4220c02f0a6510d6189852b0f560ba490f842d214d10ce09b82a8886304b4154442f853206da1f7ca8b07de29f2216c0fd02aa413a1fcc31307f110ae18992491a8910a63c68522884f1e34547442588760aa220bc4e907a10cae09d831313be0682105c32b034106de10581b70419104e5638ac508131e5c55b440784120834149907a880b3f347e2823d1c91100e0e08a9a88031e3456443ff92420ff68078e61047a3fba1fcc0fd03410fc6189943487db27b49b743e38626140a1f0d015201a08b480043df8c66506407f42399f963f341128fc4814b02947f18fdf045a3fa2052c0a51fee089c80440a5844a08e47fe4007814a001a12cc259000d045e08b8006843f087c00343a7874e001a1c2c385000d0a7614e800687b3525400342a98552001a090c121000d030606080068113022400343d7907a001a030c061000d0a16142800687a33cac00342b5856a001a03ec07d000d0f3e4538006879b3c0400343c989ca001a092c125000d03ee07d8006805f00bc00340498092001a050c0a1000d0f161f680068047008c00343bf9116001a107c20f000d067e0cf800686a70d4c00343bd906e001a06bc0d7000d06ce0d98006877721b400343b9a39a001a1d7cf51000d05e60bc8006816702cc00343a98e1a001a1cdc877000d0dc64be800681db03b4003415f82be001a1b7d487000d0db6a49800686c73884003435f9c52001a197d279000d0cae8898006864f1e140034325a1a6001a189c5a9000d0c162bf800685f716ac00342d38b5a001a128c4db000d079626b8006834316fc003417d8b7a001a089c5bb000d03f62c0800681eb3ea41248e46819f044c00340778c5201da047c0070afe2402019c1a1000d006e022801b019e107a00dc00701fa04fc792813b1e9e039c0be8045011e119c22e9011200a0194019801b090a033c2104033896612c477d902101c24d8c06e90ef049e3b2c04d8fa1006618e2067c00701fa04fc792813b028a01143f9817f03ca023c233845d000e401480887f302fe3d3c7ed838302fa0b4c17d82ef019e009c04d80f5096612c477d90ef204103d680286171e9e01944b5825116fe210c423881d01ea1cfc19742fba14a40842588b9d023a2f52169cf4f1fb63e8418c82f3156907967a78fdb008a0264037806d200a3e8418c819b05a503f60038e17027e3c9409d8f4f028a3f6c70d8045012e107420f84f50fe603f481191ab200a08b480885bb0932140a07ec0e701fa44dc7c281e51f410b7e2e8841e858311ec42a42ab816229f2152c007246e060214bc007107a388200ec47300390a1e72382311f6109ee103907b020d07ce18081f2814b029404f907884b313c404441619f5e3a6c0b08fac83af502c191418780b600c456a41038206001a0c1cfef2006089c80b4103830e1c6c081892d1ea206020abcfd3045a3f2a0a7cfcb1e2e400c7fe82c90e7a2c320a1c0310079040e003871b125a04b42d4814f02ae455493381870e2a1c74847909d001a050c0a3810f020649bc8a99387041205ea0a1c4e90b5204b48aa857f066a173c0a0814300c1055e0a7892d025a055c19a833f24324ab489f81830a72066400e41838dd2160c9569219211e060c3fd906e8307427400b85830eba16a483783670a5a38842414157829e1c6c496812d028e060c0c391bf02ae007405a908f0b7a0c6438e909d280e0b7c170933104120dbc1b8852d172a05ea0abc5a902ae423c3f68319280e41c43d541578c0614e429a87150f5615340cb414f925a04b414b814513c214e4a4a871502ae053c4cc8196829f16a47108157025a05144f085390e3a52540c185a9052e16fc0be871b125a0ea4838926f24f248641b1836101860c4c0a78ef920960afc1d381a9223a03ac15e4157825a16a40a289e10a6a15842af855d0a721c7438a949503060a5c2df813f02fa1c6c49690750f560bec37485d305564b641c084db06c20e7c16c814f1df2412c01e82bd01f219c488e8aab050e00d20a7c69120ee05dc34e403d807a0544594403d807a2c0c0a7878d0f220a920a7c03d1606001c5a9814f0e622d3c084827a829f2d4c1c1814e807b00f41c18a80807b05445948157007a2d243c8819104b22d4c0bf871b162d00f60ab815116521e5c5a8879116a600f43828b1682af) (ReplayFast.packedGroup 6 0x8dc081814f1e8e089c39f8bd91e861d4403ac42b0a59018e0c68003000203c409f8417006e051411b81510a2e018c0a1810300ea039c098811f0f921fdc0a78b192096054c0668a9882a73bac7998ef2829f1a64349904b04ee3b8c57340759e1a01d41288699136e0f6c78340759e3a17d439f80748287018c0c6800301e204ec0a2813f0a2e11842358259012a026c0988f0d1e2e3c74311825322c23cca098c03b11a1000e09d8003084a1a6a051d44505e60bd47a74003800203c409d813f070608dc0a88313033e000c01083630342153c21286a504d6053c09880a3142a28443c6886a82630e0c67681428007000c1c182d507f233b2001c19f000203c409f8037028a0e0c11b81510626000c34a81a10a9e09ac0a780a302620672051c00f0d060a3c051414f9db63b447788ef51de600ec2468619090d04c688e805d88122852001c13b006e01740a74001806e04ec36d810300023c9c001805d8552118c3524009848e061a001c03702761b6c1808102800304fc09d80370db604c408180950136054c17780f1028a145c0008f211fae3d2c01d80e70006118429c90010c6a01940df40038a2e403480d85f9091a097c41987c3023e01740328ef72002118c0d64001827600dc36d81030006118c4b4813b006e1b6c081800308c2008c09f813b006e1b6c0988103012a000c0dc863708c6105c0a28715032600243ae800103b61ba43074009827600dc36d830b0006040c230813f0262025466883cb08c6054c1c18313035a0024003c54f0341000e09d80370db604fc0988103012a054c177806d01e2105c0a283830a2e14e404491930de241dc31a830f061613842ae855f0012001c0018fcb1e1a019430d80e981ce027e8a482528013086434182790482030c0f283cc800f086404f80071d02262c915895d12421ba47a640038432026c036800300ba0194777809f000e3ae44c5922b12ba24841c6400385de06fc78b861b04a620fc421906d0fca1f1c08f8009000603a40c18f030c02440413084850ae6069427e885d0d4e0c0c78f41a59e061adc16382e9034a088406181b51ced060e4bc8182837f00ec073811f0f8a1f1c3df85c9108628842e5818b04a63dbc232900281e300dc09d8145027e145c7e28f3f1e22039c0df81f50db6040c0788fdf03d201947f6811f0c361f1c421825281e304ec01b81f50db6040c078846308c243bc0d641f5827600dc0a28fc5037e04fc7888f3f01ce145c7c78063023e1f243fb8b8b08763cfc28b86491fbd06fe79f82ef05e61b6c7c740f19ba204fc788813b1e7e05147e28dcf006e145c078817d08c2040c21591950a5a3e3c8cb8ff081e307a409d8f3f1dda01740a28fc5006e04fc1c18fe3037e3fb47f5806f1ba23c4479f8dcf0a2e00fc05191a901323fa42f8861303ea3fc429380f1043a1dbc7c7421d99a24654187830b0262090435c41f58e6e09c417b41e982763cfc0a28fc5006e05440fa803f03d23fac10e91a91fd217c412680ee84e31f24137c8912641093639f80751f1e46547938fa906520fda10ec13b055107a601f813f1e2204ec79f81451f8a00dc28b8d791fbe07a401b806d060202620fac1bf1fc60c044b98fdf027e3c4409d8f3f028a3f1401b851702061b6c0f4c6491f1d06fe26482d4837b008455b8019035f100456341ad849a1a7a051c0bd0186028c1e64183860211b20aac1891521053e0078017013103be18981a0806f0f3c04b8103011a024c09d8145027e0e0c11b8151014206b40a781f50ea61d443858183004e492401b828d01de0c1c34b81b881df1d4c3a8870b051a087400c80ef04fe06bc01080a913ca241c0d48523019233843ec87cd01761912077c1b9133a057a01bc751249202242af855d0032055438586f10ea61adc010872b082e145c06f85ef0ba6182c1c0835b037e07a44de83070d3a093c10c826f04e203bc0538221015206f401b8431050500de40388090fca2234167803700723c4c1518f0e859f3dac7b382a38c2e19020dec2cf037a0a0c40387e51a7a3df41138f6e837b0a8c4c181bc85470a8c58342cf807a004c54241bd837a0a8e009803c837b2c6c151832105fa204c3e6880d158206f4167443187b63f120c1c13b03050d6e1ad84311fa63d1c78e8ffd0c923e62218c5f9044e3f2c7a180751f290d6e1ad85f11f1e3f1403a8f3e86b73f1c7898f411ed63e447f082f3103107d632d814f835a025c081808d012604ec189814f0cae193c349909d04b21ca401381b9131d053e0fa81ad02fa04fc04b80930142105c081808d027605141c18237029e1d7419780c308620a9c10f843306b6427495680fe886714e49ce876a88630cbc1d3815f06550fde1ed8b3286b705f404b808d01260fdc215835b0a59053e09f80970126028420b81f50dd206b4081813b028a0e0c11b8151029e10c429c808909de0cac490869720ae3f64183818907b62eba218c1ad070608dc4b9832b8d3a0a6414980c319820caa215c55d08550fde278842a829f04fc04b8093014207d40468145029d060e278842b04b1053e20b86e907ee053c7f48fc50e7a3fba0a7c6e9029e060c113873b1fa507d60d6813f012e024c0a28383046e054401e81090142105c4ce81f507fb06240c043f787be4272195c0e1033a39aa068c0b101a229f2153cec30e7e)) (q (ReplayFast.packedGroup 6 0x5aa018d2091d8a02843a0901d1c1e18143138255022600c478f87451faa0b2439583832412094434c90a1217e091c05c40a180563ffc0508f1f24123b1480f872b04a2428485f8f7f075205fc28e8f49027a3f54162838301721a6412340a19c22383c05040b999821ed40da40a1822600c61c580ac805700ac1fd80310689016634a865b000a0a2c14f40318fda00ac1fd8059063a03f40be803d017e00c202cc0590fda005ca3a83130c524804847802b1c1e028426486930d3200f416d80131c2202e429b856701de120c1d780191226040c9d840b98c520bb477a9475211e13a405c40ef8056384401e80130c520bb477a87ed001a005ca3a83132402423c1fd84231c1e14dc2b386f108f2120c077820f0e821c3c2858b1b16aa2bc45b483b70cfe168c42a40ef807a004c1fd85d30cc202e4030837112f60b8416e820281733e7457840a181de51d202cc3cf28e900b6193906e805700ac8098059005a00ac0a98e0f28ea1fb40069447056a12640674059805a094405c814e805b00ac0a9814f1c1e423c0508ff31f261fb4016805901730cdc7f3405980b21a641d08fab12fe512411083db26ee3f2475a920704563db2016cf15005a0cdc7f386930d3204bc7d540a191320c4c05c80a1001e003484e863f0ba2106428183c482a7387c6ec86050bd9053e0158e4f1cca1814314814f1ace10720a7c0fd0c0a334c70794750fda0c4c006841f056a12640d0402b805639720a1c60907aa1074007800d113218fc1f141318c66497405c909d001a0282015c02b026102e61ba87a2805707f4805802b204a3e6c71e925d113202047a4901f093a3bd40b3834d1d8900ae0fe900b1c22383c189802b060a13a42b38499065a2a92015c87f211e3e6c05c8ec50626145c7088e0f01fa12642b3852d0a52407c7a482f902ce1fd43fb87c7228226240158f1f1dea013c16f82ec826318ec1a0411f83a60754641409f813e3b0208ac1571f9903d61438fb481e34be41b140e99d823acc1128eb881cf14f40d940d58b4a066c84b929a809b40040268fec819b0ec457440b79cc640641199004807300e47e540a381ea3eda04fceb9045a3b0a04dd0bf0832185420d85d11ace041a04ac243007901d611b936280d70e0c8724067805e04fc1e8403b86f200ec72682251ca501361148e5e8067189c34c804d202201343138699005e00cc0bf864f0c5618947d090052042066c11882251cc63fc40a28841138e463c1c1813b06c64be477d94690632028c12e828f1875018e147819c809b189c34c802f006618940d9864f0c9618ac026814502760c6415d404d8c4e18940d9864b02a201340b68180809b189c34c802f00661894327864b03420e0c169817f0366013401d80631fee40043bb82b9048618845a980e107ae0a3c9ab406383360ae2026ce5f1ca61ddc0cd8c0680770de4118823d1fbd00e67e982271f8900de1e5896105b20452002c193078e2d2a001c9f305c5000609f813b006e000403183d90a72022412c855f0ac213bc001803b009a019c233809500d63dbc7ca88d91e2e1b6c83b830f00720bbc8c98219000a4f64801406ba11a487c05b838480cf01340018001027600dc03181030db63e52026c03b0006000409d803700c60f640228145027e01347828067102e40d417489a71ea5013601d813b006e0004031808909de15842af853907b2076412c8045028a04fc28b899100da1b6c83b830f0132009c17791930432026c9ec82e9009901961638b0c809b01347a38f1d1efa0194073818b0072233a026c06b1e063c8c163804c80d7185c0358f2f1e9a00e4002406b80ca03a201dc13b006e0004031803b000604ec01b814502061b6c7c64067827600dc00080630077119c1544003806e0004031813b028a04fc001803b1f95018e022806f08ba026201dc0450626145c01d809900d601bc0ec90351e863c5c7fe9137200500ee22e88d91e86156478b40038002011401b813b028a04fc28b842300ce188c1ec81d900063d1c0318253108a00ec7a440639e7a108c1ec81510206205c81a88f505d21d4c1fa40038c46019c01b851700060bcc031825302062ad2031c2f32465000e000813b08460f640ec862300ce051409f85171fa6000c12988451faa00ee44885f104c5000e0ec8fd3053a08b41288fcc800300dc09d8145046e03c40018063013e00ec00080670c46089c03a82f31fa61a643498fa320963f547eb80d51dd501d67a386990d263cec1cc81ed1e95000601d814502760004031809f0146000c06682f31aba356c03a8f42819b00ec0a2813b0002018c04f80a3000636fc6de80751f9500ee04f8063000603c409d8145027e145c230846b04b2025404d803b1e860bcc7e5403b831a019c3118253107e2114448803b05e633ec7a3403b9e1a3cf401d80e70b91027e001800101e204ec0a285171e6e3e3404f846108d63e547cc861700ca17d439f8253108a09ba04fc001000603c401b838304a20a447cd8e95092600f203ac17d00e9018e001817d000203c401b813b028a04fc11b851700c6361c7828f371f1a3624073809f0206053c7cc82270e7e3e54215852d2165027e230846b1f2a3e6430b8065013d018e001813b0a2e018c06684611e86019c311923304a50336001813b00c6356c0a28f3d1aba05f400080f1006e) (ReplayFast.packedGroup 6 0x5c24185e302021c82038c2510366014c195817a8063008c000808f006209fc011807700020074044827f00ee000400e808f04a2008c038838300f21a72038c07104fe00047648077004639ac00e908f011e0e0c11b869d0ece057c0628a1480e309fc011807700020074077808f04a2004c054838302a205f434e80712366005c861852d00a633040b182a4811348d434e40778002023c0288013062601dc0be808913321dac0cb86ab0d5214ca044c07700a2004c18980890c061eac4a986e481130544011807700560dec3b38b350046004c028808f04a21a6403b808909de00ac1bd8767046e0154349810306260f6c5bc837d028204f429c86270e4213fc0c4909305d60412044c02b06f61d9c0a88055011204f459a83db06f901de047801302a208dc03b8109030204060c4891a80ef023c0be823702a2008c1c18251213e02fc00b86930d3201dc900802b00a2004c0818313280e051c18f835903f2195c12385ed020204343b5819720de486435583672489043637488bd0579040635b83af051224d40c481d0811f01440098023033e023c000815102021ba41ff408f800202d2028c417021e0c14274850b0026008c081831300a2071c4bd86a90c4e0fa43904051860a13a428584170026008c0818313011e0144000875d07d203bc2b38137042a4aa2047c41707b204e400e4051882e043c009830509d2142c2b5802302060c4c8db909d01de02d400b812b130a094404191250043215c29640138046040c1898021079e006400983050f6a13a40a8800102d6014420b850b12520074077810d0db21d4448e92b30d3a05840478299112505ae00c83cf0626194c0e3897b0789014601183cf002605ac1898051213a1c2c4a1915482d713a40068061056e1072028c0130002054400c83cf0042008c1ec813d006e32ea009c019079e0084011801307aa069c0a88cba8027008c0098001003a014409e8b1c80a305440118013000200741c180190042040c02887510ea6051c385909d280e0b840b0c407197504b659a867115a101461ab81510379004e00080510e8a04b4011869902a21a4c329864b0cb60f3c01e831307060064010813d0026070c95480050516030ca05816080a3008c0a883cf007a006401080511f8a004e0098b2d16ce1e345b440518046040c096869902a2196c02e92c9046e1a4c329864b09920e0c1e7802102d6060c028919107b60014145840282d704b401186990cb608dc34984c9079e00843a0816b030701dc088c111152105ae011802b02a20064028837b07b60dfa096c023079e00f401081030626054401781a1046e00042a780b50076196c3258653084604b4202805d2592016400283230d4207841ed8a910cf2259c5958b370b4e03f437882c0825b04f4150405d91c62ada028c31327d6194c1e78023000e015201bc65b0ea210fc00e90a10412083414981de800f192c34c800700b1008e011802102a20c0401b80cf0e360e0c028899f06962ada028c023004205441808037027a067c11b871b12360e0c00083ed07e2014413f83ef02ca0c7c4d1838707ba20a48168a070f2e253a028c3010d4a1a8432a89fa804705441808037033e008c1a18180804700dc09e831f046e0c040cf83830626054402883cf0cb207cc0e183570d36008c13f86790de22adc0a9898300ba109c546405d807a0e1c1ee8829105640b446087cd15821ee450080730a450146180819f008f05440c0403782a200dc32e86590602067c209403780020c040cf8383020e02d401b8147025a14c402e818302d6104402884070ea2012c0c386e9227a011c4c5818d854e2b120c3c0ff1589060e18081070a6202d4304860d26a603fc2038ac482d70c4c180820a80bb0c0400081070a524dbc05a8313081a102c4698255085900de1808001016a0174017803680bb0f3c6bb9352806f0c4c1b18137062614dc0008301016a033c027936f0842174c02e871b006e05ac348826906021a920b5c3010d3500de38d8383006e22d202ec001060202d40a880cf243e059c0838237033e27a4203816501c22b1402e911e82cf1824180899503321aa483a8913033e1c7a0accec90e723b0a0a7cb370f2e2df2072c0e5020e02d421e81510e560e0c029817f28da0564025862f28324ab40d9832f077a0cd40a78ecb0a461e44005414f8e56085a072c107116e02d421e8151243e1cac07f833d28da18246bb815907861c941ef862f255a08dc19783bd0d460e8c07287eb0ab628fc14f411784a206a40af40fd829e02540a883ac80df1e44595406d82a201140a2806d03b240d43a9406d828a048c03783cf02fe0d8c022813b082a379c08b858f013201b407e826d0632238c00540fd822e04fc01783c90d960d8c1e7817f05a603f41dc874105a2002c0b38a11078e1a6a0b3c0190f1a28541e383e1180a066c25a8ff6822f0d8c169801901fa0ee432d811701c20b4450a8a110f1a002a037c06f000210e20abc4eb0d520f22091c0450c2a1fe420e86d90245054e65a8aaa829f02545af400380063f42097c265051e09f41d5830881df332c70582491b9d02e617382e9073e40e2050c16d133100ae01880a1005608c4805402b805600c41b98ffa810b091c04282bc814300c401583731cb100c6015834700560cec018920904a2428434c805b80b6))) (q (q (ReplayFast.packedGroup 6 0x194c325865b07a6006496d830d05661b1c09782788013000c00c800102a2041c05a925d077622643a8836306ae007a001c0010026000c0a2803b020e002417d80b303420c1485f400980060514083803b000205fc00490bf01fa0142004c151002e008a001c1510006002400d8001204a10e421b9475235638f400685d1085e08240a3841f021e3dda00dc0170042006a011c39b0301006e004801b020e01140118003000205cc00b90a10c2a107430481eb262e330488c8115012a22aa00dc009000600040bf80170c0a00cc1498049046e0c1407081a105f64be405680fd0096006a019c017001200cc07890a08067005c02d40238012000c00b8033013e07ec8c581ff004500ce7608eb9046238d2011c009000600040bf80170406081442081d9016604ec09f804b06663ae2004c0030002073c052803b03fe07ec00b84a50011000e0018023012a2af2011c01700430e6c05981808007000c010800124ba45dc8588ac48043005c000817f000600841cd80b302f5008611b8023020e04fc010402380021fe441a800f001a0f0c313862b0c4a00cc3f581b31612036c00dc0531de1000e000817f039e029401d813b027e024431386610c0e180c9b58f7b00062aca00bc023002e0154052813f0036008601782848037015400b800102e6008c11b806526c60b4401f8021003651a4033806b0339019e0118017004200fc02a8065000205cc11b9363003651a4033806b851e1a92033c02300aa005c0008173004200fc032823726c6006ca34832f016601ac168401b814a1054059813b05a200040bf82370132019c86483530d3605dc149915b1422067407186f30035019e09f82d1000205fc11b806700e20ab40ce4071828a04ec16880a500020454038919f01c61cdc00d4071839a01ae50887891429019e01783c880cb000400b8055014a05fc011803f004240d420f9223102e17542e880b30e3e018609d813f028a08ec43882e901fe01941364055804600fc02a944706de008c01f8055002e00040b980bf01320544061817f26c219440108061012a066c7fb4061807e511c1008239126e22aa02ac02300aa210403340558046008400080b300aa04fc0254055804604ec00b8021004601840a8800102fe0154045406183fe00cc41a836e80ab000400b8023046e4d8c0598485007e22940108145063205fc1788217203e05d40fd84d5010e0e5a029ca1128f20672028c141027a0244025c15708e100c613b8b83039218ac12281e70cc100b6315864f0529008e0008017007605fc01680b30096041ca23849b004205cc1b1815103020cbc47f80bd0046189401986a080470604367832f0076041c3028195000a06e434a80f52886002c11a879105022bda010c017000205cc028802300620d8c083865b004100c6035806d0061014605f802d024600fc04c80318cb60292016c03b0722041a011c0fb06c60086059801902a2007e0d7800a802f0004009d1c128ea1a6a000c31306c60e0c00b8023003e00c40b2802d000205440284001802e008c00f83d5000242fc0188615046e106c0b294391ada00340818053222a0ebc01692232142004c103810b00421dec34d8a1503122a8c0d488f11d91014620d800d217e1854a05829f00aa46cc34e4031802e008c00f83d5217e00040818419002627a4029401f82a201840678237002600f415e803102ca0fa400f8a9515562a6c3408a70806305440098061057a00f401880d1144500c601180610186033c2748001002e004c081831302be00c40389155038e04f415340018046004c00b8077046e033c0308aa9018633040af81890062000402840778c2a0f54911841900560ebc07c81eb1589018618284e9002e008c850801302060c4c111806107920f1409b85d10a6a4554041909d026202fc1b3824a80c30c4c27483050446033c85091bf0c120184440800f04960d9c1b483eb028606c41bb807c8003005c01184e90026040c18980710dc6008c00b800102a242840098103062645548dd81c7027a101c0bd4051802e008c8df800109d24284009810306261544028807122aa46ec0e3813d080e050c2eb8c1880e346fc030800f060a4ec42ed84831c01014600b801307d2448c3cf403180020544274801700464284009810306260f241e280ad026e05042ea85d10d3a14d48aa84070e42059414f402da446428410d83930043425434b809a802f023c1288077002e0cbc1c1803104fe00841d3815f0d39008601080170046023c1288383065e030c0a880510026040c01e82bd005a29f459680b103ad00c6010802300ee005c000801d211e023c0b6823707060544197825100a2004c08180a30ed641bc0848697255a0d841b282ed04fa0a7c1958383133e00b63c880af151d008600b816d046e0e0c197808f0312045c016401780ee005c000801c802f005c028801300620e0ca0c808f04a2008c84e812b017e054411b818104fe1ba40b283f10312505493186e4802f004c0288031283201dc0478251004600040be801d01de028c84e8697002e04ac038875f07e21e7c01086e480e3014400980310dd2008ca0c80770002007484e812b02a2040c18993090a6e13bc372860b02f60d2c20340318002008c03b808f0062028c009815107061a5c12880ef003a040c11b817d00e207c4319852d213a) (ReplayFast.packedGroup 6 0x31c0c489110035005e001825102a21cac00386990d2600040b981fb03de016c06180d7065e3b8c066400980120004001800728ea1a64349817304a208dc014865b002e038400e8291009a0c5471b8257004d007611b8003001200a400b80070cb6044c00086990d2605cc12884c9003a058c8498110803b0544a05898b1d41005e00386530c96196c00c823702a2000c089800128ea1a64349817304a24a5400e802104ee046c00b813b028a4c8c1e580f6802f38d429180bb002d0086825940500560c5471a822f0062148c01080168063091c8f291bc805308dc00480010006001c34c869302e60944264803100520074019904b280a38d4665898b03c62962019c00304a200040b980070d261a642649475001208dc0188029003a059413b811b0c5633043308e350c0e180c05083f3027604fc0a2823b0a220ba4490403195ee00f45ad8aa9140e40cc18b4029800e195c11b80030d321a4c000817304a200a40188cc1048e058c0f385c68063000c128800102e6001c3498699001208dc32b802902ca38d4100813b00d21c8c10b8eca8053030c05f910b0062084c5c18cf480130004001800728ea1a64349817304a201fc02683150012030c05f832f02a208dc88582c304ae009c32d83fd1551009e12886990d262ac400eccfd0186084c0f18b8313b1006e34980c703120c9454d40098006001c34c800128ea01fc18a86930226054411b800902ca06248498163282900260a8807f000e0004a3a8339001235c41bd83af0ece060432d8ac680130544001825100fe001c34c800128ea0c5401e8693009a0ce4004849304e604f400d87771fe1006e59b8b5f07b60e72004c00900323b2c3bb8b3716fa2d7c1ed876703363aa43a3837a80132d6c5bd819b0eee3afa003c001000605cc12884c9000e00248128899087249741dd8081017e00540a88237003600f4554818116f60e941d3836b030a3b2a00dd25d2356006c73187331cb5006e04091c124ba409402f90191de61bdc3798b2506d6284200ac00102fd0026000817f0012001c000800302e6094411b8015003605440a28039003a2ccc1ed83070d2e0cac148904b057e0b340318cc0803b094400e819b023e0cbc06182bf0a461e4400b401d8e7e3ff200dc0150012001c000800304a20114850841d0c120fcc0304015846e002403f80070002000c0b98251099205940c480e1002a09fc00d83fb008a1854850841d0d3a17442e98609022e05143f882470152007488e8aa8803b06745388a152922371c3e888490e7e036200dc015046e000c0c4800902a2051401c83db1535005611b801b0002001c00183070d2e0bec093909306c2059407082cd033a05440c4800902e609440be814520de00e450a8b970f2e005200dc00303120bec11b8009000e0944000804521421074304813f028a006c34b829b0365006e1748f071eb63ef413a82cb1751002611b800304a200748508007003602dc004800102fe009c37986f70052085c0c48a988053290419f80e1215a0d7c508402784a200f400084c9155206240c28b7b14820e9200dc01d000e0004001817304a2002400d8881018606ac942401b8002000c0bf801d000e05cc1288151003606245548a9b1542066c75c81a9065e244200dd0a107e61c8c38c8a41067e4b940a340098006001c5488151031205d2003c0010006094400c800700121d443a9925d003a46fc3048147083a08dc0a880370fd6150c65d4009800e00040bf831f069e0d5c1a18009003a0eec11b801a8047007c08e8cb6803f2c4c591878d1649006e5488ab51566068c564400986860d5c1a78355000e0004001817f04a222640048749003610741a4823702a9006e3a490a106ae0d3c395800d009e41f400d801f20063dbc78b8f950be6177c6b4401f9e323dc480382cb1565006e1ab819b1579002644c90a105ae46fc3048881083a08dc01494050fd60bc40718871001208cc0e540098316394c78b8eb900ae3d0a003c145000609443a98007008a49b2003c003000246ac01c801902fe05cc128811302a208dc09f8007012602340048015060e006c15f80c300ea0b344358001252a032c0e68266803700643958251099202a400b822103d6279406f83d109da122401380a701920384127828310162074198803d15362cac23d80d4802f00f41558ad0802b0a6414980c3057e07040d44009800600048d5817304a20f6c18382990526030c07082bf059a087c2148a14800f000c00091ab046e0544089875102e60944148904b059a001c0048381057e005408d9077002e00f454a8493071d005e00c8a15031228443c68b811655005600c829f252a094401e812d02a600d4075818e8013000c00081732356054411b869d000f412c166825105223b543a987510d2e18b4183800703ee091c0b18885008600548f6400784a2502c548815f01d604ca001c001000600240368145000e029418d8750800f000c004806d002e00048c480e9028a08e409086530c96196c09f813b02a205fc0b9898b000e006c0dd8246800f196c3298695000e178c07380fd01221d04172874f01720172003c6530c9601642ab800680370e7c157894903250026001801902a2002432d801b0166007c1b140218f1a2b8200dc003001200040a894750076196c00c809b060a0efc1dc801e8027)) (q (ReplayFast.packedGroup 5 0xbc3ab800f07120ecc3ec814d047e1f34004803d000a054479a815b01e60034008801316d22b8c182850f03021adc3658de100e62c440558afa80270bec0bc8abe80232d7c5aa82fb02f100362d0814d0fb21f343f0800309c61e5c9c589af001a2d6c582834f0d6e4d4a007c009007a00040b9800302a229f4005814b001e2cdc11b817915362cb42d084e300221f844d78b2a80232a6c0b2894a801f000c0a8800b00020014180800f0cb208dc0bc8b2d00220d0c0a49352801b0e540a585790019004654d83c10eea2c4c01182b0801b1f3445d857502ba122c3b4400982a200340088009000608dc0598005000205cc180815100262a3c55683b3030219641b1834f25de3b540948aad23fe28041f2802280271e34008c005158d00260028ac70012000c05983010022004c3cb8b7b0d5e00bc09f936880271e34008c1510019003e3c48b3280130544004800d80160d8a004c003046e02cc002800102e605440c0816f063e0d0c0a9801f013a00245478b7d112a2c42004c78d03462c3a002c00102e6000c180815100320cbc0768005073623fc98f9469004a4ab483f8175000f000c18080970a750016001815106020ef40058019065e0af4076800102e600f406180070dc60bfc05880091eee00140068475116e05a4103835104fe0a4c18f83b50a0900360588097028a0632002c003007a0cbc00081730186001c00c82bd02a20c0407682ff0162002432e864d081e0ef42ab800d000a178c3f8400d853e05c2004c6e300060c0401780ed02da0544000836d07a224a409f8137255602d4237865d1ae201ec18c805d0081001e001815106020ef4005859300320cbc15e80ed000205cc003800900de2d7a004c0c3007a00243c88522801300243c88a8e801311ec0a5857b1e6a1f2c3c88b6919f21672003c03d00320e9c5458b5b16f62d94560814b0eb20712001c00102fe000c003869904a200248509209001a1cac02d400d8006001c12880090ff2003c85f8237001a037434c942b214248241238011108202b4302800128ea1a4c0b984c90036196c2e6801702a2007409a86770cfa0d0c01083110025008613b8110803b051c3a2808a802f196c34c869302a200b400b81dd2815006e042819b16b5005e32d867d28160f2c12d4009802e002439580010006001c34c817304a200740a8801a803b05b419781090186491c02d401780121cac0008003000e1a64349817304a2054400b8165030205b4197906f01860d841b2835d00b5005e0018251007a05440048001000e51d434c869302e6005c18a801b02da0cbc83780c3064e0f9ca21819b00dd006e39586930302) (q (ReplayFast.packedGroup 4 0x5440008173000a002404b865d016a00340058007001e00f400882fb02ca05e490f8013057a030c00b801916662a2c3408af68033000c18080b5000203940b38158802f0af405883ee80270594001865d012e0c04092829904f5004600280090016001c023400f800a0024005800702a202cc0a78b7a800f000c32e8301012e02d4003800102e6069c1ab82370ea206dc217899504fe0a4c007829728d241fa007c60902e635dc08c81470a861fac060400b801a000c004865d0602025c05a8007000205cc0a8800f06ae06dc217827f05261e345748a7d00162b441b1821114d600f2007c775000a011a006c009000a05440068b7d0302000c0a88b350cba0c0404b80b5000e0d5c11b81b7085e2aac1498ae115f22b6c5ae400d8006002432e8301012e02d4003800505f602cc0bc921f001a2de41ab8543080d003600280030166002432e8301012e02d417d8179243e2d9c0008173151a001c0c88b0f069619ba004c005158e003c3c6800d046e003c004803d000a00040b9800306020544008920300262a3c5928a01030219641a193531daa1adc0398ae30a4650c2009c5a12436480c00981650f2e281a009c1650a86034a008c2371521003611b8a910b4205343f08757001200f40008173000600345478a83259e004a006c0030602) (ReplayFast.packedGroup 0 0xa80030602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32327 : (runProg 6 (evenMask 217) (s32327,get4 s32327 0) p32327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  intro h8 h20 h44 h64 h72 h76 h80 h103 h108 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R (R Z7778 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z1035,Z4546,Z1035,Z1035⟩,⟨Z1733,(R (R Z5391 u20 20) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6606,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3763,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1203,(R (R Z4759 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u109 Z1917 109),(R Z5729 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2809 u56 56),(R (R Z6925 u44 44) u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1386,(R (R Z4828 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2171,Z6080,Z2171,Z2171⟩,⟨Z3028,Z7206,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4316,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1500,Z5092,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6412,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3259 u128 128),(R (R Z7548 u44 44) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R (R Z7828 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1095,Z4611,Z1095,Z1095⟩,⟨Z1763,Z5433,Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6658,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1254,Z1254⟩,⟨(R Z1971 u118 118),Z5787,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R Z6975 u44 44) u108 108),(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4043 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1414,(R (R Z4846 u8 8) u72 72),Z1414,Z1414⟩,⟨(R Z2211 u44 44),Z6130,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3047,(R (R Z7274 u44 44) u108 108),Z3047,Z3047⟩⟩,⟨⟨(R Z906 u20 20),Z4378,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),Z5213,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6460,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R (R Z7616 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1135,Z4667,Z1135,Z1135⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R (R Z2650 u20 20) u56 56),(R (R Z6799 u44 44) u108 108),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3880,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1316,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1316,Z1316⟩,⟨Z2000,Z5974,Z2000,Z2000⟩,⟨Z2959,(R (R Z7009 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4203,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1448,(R (R Z4865 u8 8) u72 72),Z1448,Z1448⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,Z7356,Z3080,Z3080⟩⟩,⟨⟨(R Z957 u20 20),Z4447,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1569 29),(R Z5317 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,Z7683,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1170,Z4723,Z1170,Z1170⟩,⟨Z1851,Z5616,Z1851,Z1851⟩,⟨Z2678,(R (R Z6866 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3994 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,(R (R Z4811 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨Z2990,Z7108,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z708 80),(R Z4260 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1484 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6280,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7515 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1016,Z4516,Z1016,Z1016⟩,⟨(R u80 Z1640 80),(R Z5368 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2514 113),Z6562,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R (R Z7797 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z1039,Z4551,Z1039,Z1039⟩,⟨Z1749,(R Z5400 u20 20),Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z6624,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3793,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4763 u8 8) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨(R u120 Z2818 120),Z6949,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4025 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1400,(R (R Z4832 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2182,Z6088,Z2182,Z2182⟩,⟨Z3032,Z7235,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4336,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1504 29),Z5106,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3265 64),(R (R Z7571 u44 44) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z1102,Z4620,Z1102,Z1102⟩,⟨Z1782,(R Z5465 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2604 113),(R Z6674 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u29 Z1266 29),(R (R Z4781 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1975 u118 118),(R Z5837 u103 103),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2921 113),Z6983,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4048 u8 8) u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4850 u8 8) u72 72),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨Z3051,Z7309,Z3051,Z3051⟩⟩,⟨⟨Z921,(R Z4392 u103 103),Z921,Z921⟩,⟨(R u93 Z1536 93),Z5244,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6472,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R (R Z7645 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u118 118),Z4676,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1824,Z5552,Z1824,Z1824⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z6832 u44 44) u108 108),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z300,Z3889,Z300,Z300⟩,⟨Z1323,(R (R (R Z4798 u8 8) u20 20) u72 72),Z1323,Z1323⟩,⟨Z2030,Z5996,Z2030,Z2030⟩,⟨Z2973,(R (R Z7019 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z618,Z4219,Z618,Z618⟩,⟨Z1452,(R (R Z4869 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u45 Z2312 45),Z6210,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z7378 u44 44) u108 108) u118 118),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z967,Z4463,Z967,Z967⟩,⟨(R u93 Z1583 93),(R Z5335 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),Z6536,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3428,(R Z7692 u118 118),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z4728,Z1181,Z1181⟩,⟨Z1860,Z5653,Z1860,Z1860⟩,⟨(R Z2731 u118 118),Z6892,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4002 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1357,(R (R Z4815 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z6059,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2995,Z7119,Z2995,Z2995⟩⟩,⟨⟨(R Z746 u16 16),(R Z4280 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6362,Z2329,Z2329⟩,⟨Z3183,(R (R Z7524 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z1021,(R Z4523 u103 103),Z1021,Z1021⟩,⟨Z1659,(R Z5373 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,(R (R Z7748 u44 44) u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7801 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z4580,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R Z5409 u20 20),Z1753,Z1753⟩,⟨Z2575,(R (R (R Z6636 u44 44) u108 108) u118 118),Z2575,Z2575⟩⟩,⟨⟨Z177,Z3799,Z177,Z177⟩,⟨Z1232,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1232,Z1232⟩,⟨Z1940,Z5750,Z1940,Z1940⟩,⟨(R Z2839 u103 103),Z6956,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z502,(R (R Z4030 u8 8) u72 72),Z502,Z502⟩,⟨Z1406,(R (R Z4837 u8 8) u72 72),Z1406,Z1406⟩,⟨(R Z2186 u108 108),Z6108,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3037,(R (R Z7250 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4350,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),Z5156,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6434,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3271 64),Z7591,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R Z4639 u103 103),Z1114,Z1114⟩,⟨Z1791,Z5507,Z1791,Z1791⟩,⟨(R u113 Z2614 113),Z6696,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,⟨(R u93 Z1292 93),(R (R (R Z4785 u8 8) u20 20) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1983,Z5872,Z1983,Z1983⟩,⟨(R u113 Z2934 113),Z6992,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z4170,Z554,Z554⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4854 u8 8) u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2235,Z6148,Z2235,Z2235⟩,⟨Z3056,Z7314,Z3056,Z3056⟩⟩,⟨⟨Z926,Z4415,Z926,Z926⟩,⟨(R u29 Z1555 29),(R Z5286 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6488,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,(R (R Z7653 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1149,Z4698,Z1149,Z1149⟩,⟨Z1831,Z5586,Z1831,Z1831⟩,⟨Z2662,Z6848,Z2662,Z2662⟩⟩,⟨⟨Z318,(R (R Z3979 u8 8) u72 72),Z318,Z318⟩,⟨Z1330,(R (R Z4802 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2041,(R Z6010 u118 118),Z2041,Z2041⟩,⟨Z2979,(R (R Z7046 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4231,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1456 76),(R (R Z4874 u8 8) u72 72),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2316 109),Z6244,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7492,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z971,Z4471,Z971,Z971⟩,⟨(R u93 Z1593 93),(R Z5349 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,Z7709,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z4751 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1867,Z5662,Z1867,Z1867⟩,⟨Z2754,Z6904,Z2754,Z2754⟩⟩,⟨⟨Z455,(R (R Z4007 u8 8) u72 72),Z455,Z455⟩,⟨Z1362,(R (R Z4819 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z6066,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z7145 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z755 80),(R Z4302 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3208 u118 118) u128 128),Z7533,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z1026,Z4530,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5379 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6582 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R (R Z7752 u44 44) u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R (R Z7821 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z4592 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,(R Z5416 u20 20),Z1759,Z1759⟩,⟨(R u49 Z2579 49),(R (R Z6647 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3813,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u120 Z1240 120),(R (R Z4772 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1951,Z5754,Z1951,Z1951⟩,⟨(R u120 Z2885 120),Z6971,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z525,(R (R Z4038 u8 8) u72 72),Z525,Z525⟩,⟨Z1410,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1410,Z1410⟩,⟨Z2203,Z6122,Z2203,Z2203⟩,⟨Z3043,Z7259,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4362,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5197 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z6452,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3280 64),(R (R Z7612 u44 44) u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1120,Z4651,Z1120,Z1120⟩,⟨(R Z1813 u103 103),Z5523,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,(R (R Z6757 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1307,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1307,Z1307⟩,⟨Z1990,Z5956,Z1990,Z1990⟩,⟨Z2947,(R (R Z7002 u44 44) u108 108),Z2947,Z2947⟩⟩,⟨⟨(R u76 Z593 76),Z4188,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1444,(R (R Z4859 u8 8) u72 72),Z1444,Z1444⟩,⟨(R Z2239 u108 108),Z6160,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3063 64),Z7332,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z932,Z4427,Z932,Z932⟩,⟨(R u29 Z1565 29),Z5310,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6499,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3359,(R (R (R Z7668 u44 44) u108 108) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,Z4704,Z1160,Z1160⟩,⟨Z1845,Z5605,Z1845,Z1845⟩,⟨(R u120 Z2671 120),(R Z6858 u118 118),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z343,(R (R (R Z3988 u8 8) u20 20) u72 72),Z343,Z343⟩,⟨Z1347,(R (R Z4806 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u120 Z2068 120),Z6020,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2986,Z7092,Z2986,Z2986⟩⟩,⟨⟨(R Z692 u16 16),Z4247,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1461,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1461,Z1461⟩,⟨(R u109 Z2320 109),Z6264,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7503,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z984,Z4494,Z984,Z984⟩,⟨Z1606,(R Z5360 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6552 u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R (R Z7715 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1198,(R (R Z4755 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨Z2787,Z6911,Z2787,Z2787⟩⟩,⟨⟨Z477,(R (R Z4012 u8 8) u72 72),Z477,Z477⟩,⟨Z1380,(R (R Z4824 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2157 u44 44),(R (R Z6075 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3015,(R (R Z7155 u44 44) u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z807 80),(R Z4308 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1496 93),(R (R Z4901 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6402,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z7537,Z3237,Z3237⟩⟩,⟨⟨Z1030,Z4536,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5383 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,Z7770,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R (R Z7779 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z1036,Z4547,Z1036,Z1036⟩,⟨Z1735,(R (R Z5394 u20 20) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6614,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3765,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (R Z4760 u8 8) u72 72) u103 103),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z1920 u103 103),(R Z5730 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2810 u56 56),Z6946,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1388,(R (R Z4829 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2179,(R Z6082 u118 118),Z2179,Z2179⟩,⟨Z3029,(R (R Z7208 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4319,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1501 29),Z5093,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3260 u128 128),(R (R Z7549 u44 44) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R (R Z7830 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1096,Z4612,Z1096,Z1096⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6660,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z4777 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5800,Z1972,Z1972⟩,⟨(R (R u120 Z2891 120) u128 128),Z6978,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4044 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1417,(R (R Z4847 u8 8) u72 72),Z1417,Z1417⟩,⟨(R Z2212 u44 44),Z6132,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3048,(R (R Z7275 u44 44) u108 108),Z3048,Z3048⟩⟩,⟨⟨(R Z907 u20 20),Z4379,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1533 93),(R Z5227 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z6462,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3320,(R (R Z7636 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1142,Z4668,Z1142,Z1142⟩,⟨Z1819,Z5533,Z1819,Z1819⟩,⟨(R (R Z2651 u20 20) u56 56),Z6809,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z297 u72 72),Z3881,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1317,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1317,Z1317⟩,⟨Z2001,Z5980,Z2001,Z2001⟩,⟨Z2962,(R (R Z7016 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z605 76),Z4207,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1449 76),(R (R Z4866 u8 8) u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2306 45),Z6200,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3082,(R (R Z7363 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R Z959 u20 20),Z4450,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1580 93),(R Z5318 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6520,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3422,Z7688,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,Z4724,Z1172,Z1172⟩,⟨Z1854,Z5618,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3995 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1354,(R (R Z4812 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,(R (R Z7111 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z722,(R Z4270 u20 20),Z722,Z722⟩,⟨(R u93 Z1485 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7517 u118 118),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1017,Z4519,Z1017,Z1017⟩,⟨(R u80 Z1644 80),(R Z5370 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R (R Z7741 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R (R (R Z7798 u44 44) u108 108) u118 118),(R u1 Z18 1)⟩,⟨Z1040,Z4552,Z1040,Z1040⟩,⟨Z1750,(R Z5402 u20 20),Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3794,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1228,(R (R Z4765 u8 8) u72 72),Z1228,Z1228⟩,⟨Z1934,Z5744,Z1934,Z1934⟩,⟨(R u120 Z2820 120),Z6950,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4026 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1401,(R (R Z4833 u8 8) u72 72),Z1401,Z1401⟩,⟨(R Z2183 u108 108),Z6092,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3033,Z7240,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5120,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6428,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3267 64),Z7576,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,(R Z4623 u103 103),Z1107,Z1107⟩,⟨Z1783,Z5474,Z1783,Z1783⟩,⟨(R u113 Z2605 113),(R Z6676 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3833,Z256,Z256⟩,⟨(R u93 Z1281 93),(R (R Z4782 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1976 u118 118),Z5866,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2927 113),Z6984,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4130,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1435 u20 20),(R (R (R Z4851 u8 8) u72 72) u103 103),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2231,(R (R Z6143 u44 44) u108 108),Z2231,Z2231⟩,⟨Z3052,Z7310,Z3052,Z3052⟩⟩,⟨⟨Z922,Z4395,Z922,Z922⟩,⟨Z1552,Z5245,Z1552,Z1552⟩,⟨(R u109 Z2411 109),(R Z6474 u118 118),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,(R Z7647 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1146 u118 118),Z4683,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1825,(R Z5560 u103 103),Z1825,Z1825⟩,⟨(R u120 Z2659 120),Z6840,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z314,Z3966,Z314,Z314⟩,⟨Z1327,(R (R Z4799 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2031,(R (R Z6002 u44 44) u108 108),Z2031,Z2031⟩,⟨Z2975,(R (R Z7020 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4222 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u76 Z1453 76),(R (R Z4870 u8 8) u72 72),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2313 109),Z6220,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3100 u128 128),(R (R Z7379 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z968,Z4464,Z968,Z968⟩,⟨(R u93 Z1590 93),(R Z5340 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z6538,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3451,(R (R Z7698 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,Z4730,Z1184,Z1184⟩,⟨Z1863,Z5654,Z1863,Z1863⟩,⟨Z2742,(R (R Z6894 u44 44) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4003 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1358,(R (R Z4816 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z6060,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2996,(R (R Z7121 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4281 u20 20) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6366,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7525,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z1023,(R Z4524 u103 103),Z1023,Z1023⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5374 u20 20) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,(R (R (R Z7749 u44 44) u108 108) u118 118),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R (R (R Z7818 u44 44) u108 108) u118 118),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z4583,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1754,(R Z5410 u20 20),Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3800,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u120 Z1234 120),(R (R Z4769 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1943,Z5751,Z1943,Z1943⟩,⟨(R u120 Z2872 120),Z6962,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z504,(R (R Z4031 u8 8) u72 72),Z504,Z504⟩,⟨Z1407,(R (R Z4838 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨Z3038,Z7251,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4358,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),Z5158,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6436,Z2382,Z2382⟩,⟨(R u64 Z3274 64),(R Z7592 u118 118),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1116,(R Z4640 u103 103),Z1116,Z1116⟩,⟨Z1799,Z5508,Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3861,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R (R (R Z4786 u8 8) u20 20) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1984,(R (R Z5926 u44 44) u108 108),Z1984,Z1984⟩,⟨(R u113 Z2939 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,Z4180,Z555,Z555⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z4856 u8 8) u72 72),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2236 u108 108),(R Z6150 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3057 64),Z7318,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z927,Z4416,Z927,Z927⟩,⟨(R u29 Z1556 29),Z5295,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z6494,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,(R Z7655 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3682,Z87,Z87⟩,⟨Z1154,Z4700,Z1154,Z1154⟩,⟨Z1834,Z5598,Z1834,Z1834⟩,⟨(R u120 Z2665 120),(R (R Z6849 u44 44) u108 108),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z320,(R (R Z3982 u8 8) u72 72),Z320,Z320⟩,⟨Z1332,(R (R Z4803 u8 8) u72 72),Z1332,Z1332⟩,⟨(R Z2051 u56 56),(R Z6012 u118 118),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2983,(R (R Z7061 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4234,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1457,(R (R Z4875 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u109 Z2317 109),Z6248,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7494 u44 44) u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z979,Z4476,Z979,Z979⟩,⟨(R u93 Z1594 93),(R Z5353 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6546,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R (R Z7712 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1195,(R (R (R Z4752 u8 8) u20 20) u72 72),Z1195,Z1195⟩,⟨(R Z1868 u108 108),(R Z5664 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2755 u56 56),Z6907,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z459,(R (R Z4008 u8 8) u72 72),Z459,Z459⟩,⟨Z1368,(R (R Z4820 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2133,Z6068,Z2133,Z2133⟩,⟨Z3005,(R (R Z7152 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z776,(R Z4304 u20 20),Z776,Z776⟩,⟨(R u93 Z1493 93),(R (R Z4895 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u118 118),(R Z7534 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z1027,Z4531,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5380 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6584 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z7754 u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3582,(R (R (R Z7823 u44 44) u108 108) u118 118),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z4593,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,(R Z5417 u20 20),Z1760,Z1760⟩,⟨(R u49 Z2587 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨(R u120 Z1242 120),(R (R Z4773 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1957,Z5773,Z1957,Z1957⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),Z6972,(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨Z530,(R (R Z4039 u8 8) u72 72),Z530,Z530⟩,⟨Z1411,(R (R Z4842 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2205,Z6124,Z2205,Z2205⟩,⟨Z3044,Z7269,Z3044,Z3044⟩⟩,⟨⟨Z883,Z4367,Z883,Z883⟩,⟨(R u93 Z1529 93),(R Z5198 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z6454,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3283 64),(R (R (R Z7613 u44 44) u108 108) u118 118),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,Z4654,Z1124,Z1124⟩,⟨(R Z1814 u103 103),(R Z5524 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z6766,Z2628,Z2628⟩⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,⟨Z1309,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1309,Z1309⟩,⟨Z1996,Z5962,Z1996,Z1996⟩,⟨Z2949,Z7003,Z2949,Z2949⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4194,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1445 76),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2240 u108 108),Z6164,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3065 64),(R (R Z7336 u44 44) u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z933,Z4435,Z933,Z933⟩,⟨(R u29 Z1566 29),Z5311,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),Z6500,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3375,(R (R Z7669 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1161,Z4706,Z1161,Z1161⟩,⟨Z1847,Z5606,Z1847,Z1847⟩,⟨(R u120 Z2672 120),(R (R Z6863 u44 44) u108 108),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3990 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1348,(R (R Z4807 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u120 Z2070 120),Z6024,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2987,(R (R Z7100 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R Z694 u16 16),Z4251,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1476 29),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7505 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z985,Z4504,Z985,Z985⟩,⟨(R u64 Z1624 64),(R Z5361 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R (R Z7716 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,(R (R Z4756 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u45 Z1873 45),Z5710,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2802,(R Z6912 u118 118),Z2802,Z2802⟩⟩,⟨⟨Z478,(R (R Z4014 u8 8) u72 72),Z478,Z478⟩,⟨Z1381,(R (R Z4825 u8 8) u72 72),Z1381,Z1381⟩,⟨(R Z2158 u44 44),(R (R Z6076 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3018,(R (R Z7156 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4310 u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z4902 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6404,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3255,(R (R Z7539 u44 44) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z1031,Z4542,Z1031,Z1031⟩,⟨Z1712,(R Z5387 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,(R Z7771 u118 118),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R (R Z7780 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z1037,Z4548,Z1037,Z1037⟩,⟨Z1736,(R (R Z5395 u20 20) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6616,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3767,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4761 u8 8) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1924,(R Z5731 u103 103),Z1924,Z1924⟩,⟨(R u120 Z2815 120),Z6947,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4022 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1394,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1394,Z1394⟩,⟨Z2180,Z6086,Z2180,Z2180⟩,⟨Z3030,(R (R Z7220 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z819 80),Z4328,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1502 29),Z5099,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6420,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3261 u128 128),(R (R Z7550 u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1099,Z4616,Z1099,Z1099⟩,⟨Z1770,Z5436,Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z6664,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1260 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1973 u118 118),(R Z5835 u103 103),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),Z6979,(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4046 u8 8) u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1420,(R (R Z4848 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2215,Z6134,Z2215,Z2215⟩,⟨Z3049,(R (R Z7276 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z908,Z4384,Z908,Z908⟩,⟨(R u93 Z1534 93),Z5237,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),(R (R Z6466 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3323,(R Z7638 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u118 118),Z4671,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1821,Z5541,Z1821,Z1821⟩,⟨(R Z2652 u20 20),(R (R Z6811 u44 44) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z298,Z3884,Z298,Z298⟩,⟨Z1321,(R (R (R Z4796 u8 8) u20 20) u72 72),Z1321,Z1321⟩,⟨Z2002,Z5984,Z2002,Z2002⟩,⟨Z2965,(R (R (R Z7017 u44 44) u108 108) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4210,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1450,(R (R Z4867 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u45 Z2307 45),(R (R Z6206 u44 44) u108 108),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3087,(R (R Z7370 u44 44) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z960 u20 20),Z4459,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5328 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2493 49),Z6528,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3424,(R (R Z7690 u44 44) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1175,Z4726,Z1175,Z1175⟩,⟨Z1856,Z5644,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z6869 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3998 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,(R (R Z4813 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u45 Z2095 45),Z6052,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2993,(R Z7113 u118 118),Z2993,Z2993⟩⟩,⟨⟨Z724,(R Z4272 u20 20),Z724,Z724⟩,⟨(R u93 Z1486 93),(R (R Z4886 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z7520,Z3158,Z3158⟩⟩,⟨⟨Z1018,Z4520,Z1018,Z1018⟩,⟨(R u80 Z1646 80),(R Z5371 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2516 113),Z6572,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,Z7742,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R (R Z7799 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z1041,Z4556,Z1041,Z1041⟩,⟨Z1751,(R Z5405 u20 20),Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3795,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1229,(R (R Z4766 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1936,Z5745,Z1936,Z1936⟩,⟨(R u120 Z2822 120),(R (R Z6952 u44 44) u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4027 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1403,(R (R Z4835 u8 8) u72 72),Z1403,Z1403⟩,⟨(R Z2184 u108 108),Z6094,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3034,(R (R Z7241 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5138,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R Z6430 u118 118),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3268 64),(R (R Z7581 u44 44) u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z4627 u103 103),Z1108,Z1108⟩,⟨Z1788,Z5479,Z1788,Z1788⟩,⟨(R u113 Z2612 113),(R Z6680 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3847,Z265,Z265⟩,⟨(R u93 Z1286 93),(R (R Z4783 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1978,Z5867,Z1978,Z1978⟩,⟨(R u113 Z2928 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4136,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1436 u12 12),(R (R Z4852 u8 8) u72 72),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2232,(R (R Z6144 u44 44) u108 108),Z2232,Z2232⟩,⟨(R u64 Z3053 64),Z7311,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z923,Z4411,Z923,Z923⟩,⟨Z1553,Z5257,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6478,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,Z7648,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u118 118),Z4684,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1828,Z5584,Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R (R Z6841 u44 44) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z315,(R (R Z3977 u8 8) u72 72),Z315,Z315⟩,⟨Z1328,(R (R Z4800 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2032,(R (R Z6004 u44 44) u108 108),Z2032,Z2032⟩,⟨Z2976,Z7023,Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4223 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1454,(R (R Z4871 u8 8) u72 72),Z1454,Z1454⟩,⟨(R u109 Z2314 109),Z6222,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7380 u44 44) u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z969,Z4467,Z969,Z969⟩,⟨(R u93 Z1591 93),(R Z5341 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z6540,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3452,(R (R Z7705 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,Z4731,Z1190,Z1190⟩,⟨(R Z1865 u108 108),Z5656,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2751,(R Z6896 u118 118),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4005 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R (R Z4817 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z6062,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,(R (R Z7130 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z748 u16 16),(R Z4294 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z4891 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6368,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7526 u118 118),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z1024,Z4526,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5375 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6579,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,(R (R Z7750 u44 44) u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z7819 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z4584,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,(R Z5411 u20 20),Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3810,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u120 Z1236 120),(R (R Z4770 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1946,Z5752,Z1946,Z1946⟩,⟨(R u120 Z2873 120),(R (R Z6964 u44 44) u108 108),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z510,(R (R Z4032 u8 8) u72 72),Z510,Z510⟩,⟨Z1408,(R (R Z4839 u8 8) u72 72),Z1408,Z1408⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3041,(R Z7252 u118 118),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4359,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),Z5176,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z6440,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3276 64),(R (R Z7598 u44 44) u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1117,(R Z4643 u103 103),Z1117,Z1117⟩,⟨Z1800,Z5512,Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨(R u93 Z1299 93),(R (R (R Z4787 u8 8) u20 20) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1987,(R Z5935 u118 118),Z1987,Z1987⟩,⟨Z2942,(R Z6996 u118 118),Z2942,Z2942⟩⟩,⟨⟨Z564,Z4186,Z564,Z564⟩,⟨(R u76 Z1442 76),(R (R Z4857 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2237 u108 108),Z6154,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3059 64),Z7323,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z930,Z4423,Z930,Z930⟩,⟨(R u29 Z1557 29),Z5296,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2433 u103 103),Z6496,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3353,(R (R Z7660 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z4702,Z1155,Z1155⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨(R u120 Z2666 120),(R (R Z6856 u44 44) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z3983 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1335,(R (R Z4804 u8 8) u72 72),Z1335,Z1335⟩,⟨(R (R Z2053 u8 8) u56 56),Z6014,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2984,Z7082,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4235,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u76 Z1458 76),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2318 109),Z6256,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,Z7501,Z3105,Z3105⟩⟩,⟨⟨Z980,Z4487,Z980,Z980⟩,⟨(R u93 Z1595 93),(R (R Z5355 u20 20) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6548,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R (R (R Z7713 u44 44) u108 108) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1196,(R (R Z4753 u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z1869 u108 108),Z5699,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2756 u56 56),Z6908,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z465,(R (R Z4010 u8 8) u72 72),Z465,Z465⟩,⟨Z1369,(R (R Z4821 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z3006,(R (R (R Z7153 u44 44) u108 108) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4306 u20 20),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1494 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),(R Z6382 u118 118),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z7535,Z3211,Z3211⟩⟩,⟨⟨Z1028,Z4532,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5381 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6586,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,(R Z7759 u118 118),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,(R (R (R Z7824 u44 44) u108 108) u118 118),(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),Z4595,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1761,Z5419,Z1761,Z1761⟩,⟨(R u49 Z2588 49),(R Z6654 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 Z1245 120),(R (R Z4774 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1963,Z5780,Z1963,Z1963⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),Z6973,(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z531,(R (R Z4040 u8 8) u72 72),Z531,Z531⟩,⟨Z1412,(R (R Z4843 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2209,Z6127,Z2209,Z2209⟩,⟨Z3045,(R (R Z7272 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z900,Z4371,Z900,Z900⟩,⟨(R u93 Z1530 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2393 45),Z6456,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 (R Z3286 u56 56) 64),(R (R Z7614 u44 44) u108 108),(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,Z4663,Z1127,Z1127⟩,⟨Z1815,Z5525,Z1815,Z1815⟩,⟨Z2642,Z6770,Z2642,Z2642⟩⟩,⟨⟨(R Z294 u72 72),Z3875,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1310,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z1310,Z1310⟩,⟨Z1998,Z5964,Z1998,Z1998⟩,⟨Z2952,(R Z7004 u118 118),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4196,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1446,(R (R Z4861 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨Z3067,(R (R Z7346 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨Z934,(R Z4439 u103 103),Z934,Z934⟩,⟨(R u29 Z1567 29),Z5312,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2476 80),(R (R Z6506 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3390,(R (R Z7670 u44 44) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z4708,Z1167,Z1167⟩,⟨Z1848,Z5608,Z1848,Z1848⟩,⟨(R u120 Z2673 120),(R (R (R Z6864 u44 44) u108 108) u118 118),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3991 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1349,(R (R Z4808 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u120 Z2073 120),Z6030,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2988,Z7104,Z2988,Z2988⟩⟩,⟨⟨(R Z695 u16 16),(R Z4254 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1477 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7509,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z986,Z4507,Z986,Z986⟩,⟨(R Z1627 u16 16),(R Z5362 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),Z6556,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,Z7733,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨Z1200,(R (R Z4757 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5718,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2805,Z6913,Z2805,Z2805⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4015 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1382,(R (R Z4826 u8 8) u72 72),Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z6078,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3021,(R Z7163 u118 118),Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4312 u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6408,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3256,(R (R Z7546 u44 44) u108 108),Z3256,Z3256⟩⟩,⟨⟨Z1032,Z4543,Z1032,Z1032⟩,⟨Z1723,(R Z5388 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3531,(R (R Z7776 u44 44) u108 108),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7784,(R u1 Z8 1)⟩,⟨Z1038,Z4550,Z1038,Z1038⟩,⟨Z1737,(R (R Z5396 u20 20) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6620,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3773,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4762 u8 8) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1925,Z5735,Z1925,Z1925⟩,⟨(R u120 Z2817 120),Z6948,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4023 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1395,(R (R Z4831 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2181,Z6087,Z2181,Z2181⟩,⟨Z3031,(R (R Z7231 u44 44) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4334,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1503 29),Z5103,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,Z7568,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,Z4619,Z1101,Z1101⟩,⟨Z1772,Z5464,Z1772,Z1772⟩,⟨(R u113 Z2603 113),Z6668,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3825,Z244,Z244⟩,⟨(R u29 Z1261 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1974 u118 118),(R Z5836 u103 103),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2916,Z6982,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4047 u8 8) u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1426,(R (R Z4849 u8 8) u72 72),Z1426,Z1426⟩,⟨Z2229,Z6136,Z2229,Z2229⟩,⟨Z3050,Z7307,Z3050,Z3050⟩⟩,⟨⟨Z920,Z4388,Z920,Z920⟩,⟨(R u93 Z1535 93),Z5240,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),(R (R Z6468 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,Z7640,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u118 118),Z4674,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1822,(R Z5543 u103 103),Z1822,Z1822⟩,⟨(R (R Z2653 u20 20) u56 56),(R (R Z6822 u44 44) u108 108),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R Z299 u72 72),Z3885,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1322,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1322,Z1322⟩,⟨Z2003,Z5992,Z2003,Z2003⟩,⟨Z2968,(R (R Z7018 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4211,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1451 76),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2308 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3093,(R (R Z7377 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z962,Z4462,Z962,Z962⟩,⟨(R u93 Z1582 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),Z6534,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3427,Z7691,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1180,Z4727,Z1180,Z1180⟩,⟨Z1857,Z5645,Z1857,Z1857⟩,⟨(R u113 Z2720 113),Z6884,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3999 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R Z4814 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u45 Z2096 45),Z6054,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2994,Z7116,Z2994,Z2994⟩⟩,⟨⟨(R Z745 u16 16),(R Z4276 u20 20),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6354,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3169 64),Z7522,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1019,(R Z4522 u103 103),Z1019,Z1019⟩,⟨(R Z1654 u128 128),(R Z5372 u20 20),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7743 u118 118),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R (R Z7800 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z1042,Z4568,Z1042,Z1042⟩,⟨Z1752,(R Z5407 u20 20),Z1752,Z1752⟩,⟨(R Z2574 u118 118),(R (R (R Z6634 u44 44) u108 108) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u76 Z176 76),Z3797,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u120 Z1231 120),(R (R Z4767 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1937,Z5746,Z1937,Z1937⟩,⟨Z2831,(R Z6954 u118 118),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4029 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1404,(R (R Z4836 u8 8) u72 72),Z1404,Z1404⟩,⟨(R Z2185 u108 108),Z6096,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3035,Z7248,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4343,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),Z5141,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),(R Z6432 u118 118),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3270 64),(R (R Z7590 u44 44) u108 108),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,(R Z4632 u103 103),Z1111,Z1111⟩,⟨Z1789,Z5506,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6692,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z266,Z3854,Z266,Z266⟩,⟨(R u93 Z1287 93),(R (R (R Z4784 u8 8) u20 20) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1981,Z5868,Z1981,Z1981⟩,⟨(R u113 Z2933 113),(R Z6987 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4146,Z550,Z550⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4853 u8 8) u72 72),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2233,Z6146,Z2233,Z2233⟩,⟨Z3054,(R (R Z7313 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨Z924,Z4412,Z924,Z924⟩,⟨(R u29 Z1554 29),Z5265,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6480,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,Z7650,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z4687,Z1148,Z1148⟩,⟨Z1830,Z5585,Z1830,Z1830⟩,⟨(R u120 Z2661 120),(R Z6843 u118 118),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z317,(R (R Z3978 u8 8) u72 72),Z317,Z317⟩,⟨Z1329,(R (R Z4801 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2035,Z6008,Z2035,Z2035⟩,⟨Z2978,(R Z7028 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4227,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1455 76),(R (R Z4873 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),Z6238,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3102 u108 108),(R (R Z7381 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z970,Z4470,Z970,Z970⟩,⟨(R u93 Z1592 93),(R Z5342 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(R Z7707 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,Z4732,Z1192,Z1192⟩,⟨(R Z1866 u108 108),Z5660,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2753,Z6903,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4006 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1360,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z6064,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2998,(R (R Z7138 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z750,(R Z4296 u20 20),Z750,Z750⟩,⟨(R u93 Z1491 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),(R (R Z7532 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1025,Z4527,Z1025,Z1025⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5376 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6580,Z2522,Z2522⟩,⟨Z3498,(R (R Z7751 u44 44) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R (R Z7820 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z4588,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,(R Z5415 u20 20),Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R (R Z6646 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3811,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1238,(R (R Z4771 u8 8) u72 72),Z1238,Z1238⟩,⟨Z1948,(R Z5753 u103 103),Z1948,Z1948⟩,⟨(R u120 Z2876 120),(R Z6966 u118 118),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z512,(R (R Z4037 u8 8) u72 72),Z512,Z512⟩,⟨Z1409,(R (R Z4840 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨Z3042,(R (R Z7258 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4360,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5196 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),Z6444,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3277 64),(R (R Z7605 u44 44) u108 108),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z4647 u103 103),Z1119,Z1119⟩,⟨(R Z1812 u103 103),Z5521,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨Z1304,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1304,Z1304⟩,⟨Z1989,Z5954,Z1989,Z1989⟩,⟨Z2946,Z6997,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4187,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1443,(R (R Z4858 u8 8) u72 72),Z1443,Z1443⟩,⟨(R Z2238 u108 108),Z6156,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3061,(R (R Z7325 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨Z931,Z4426,Z931,Z931⟩,⟨(R u29 Z1564 29),Z5304,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6497,Z2435,Z2435⟩,⟨Z3357,(R (R Z7667 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,Z4703,Z1158,Z1158⟩,⟨(R Z1844 u44 44),Z5603,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2667 120),Z6857,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z340,(R (R (R Z3986 u8 8) u20 20) u72 72),Z340,Z340⟩,⟨Z1342,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1342,Z1342⟩,⟨Z2067,Z6016,Z2067,Z2067⟩,⟨Z2985,(R (R Z7088 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨Z671,Z4243,Z671,Z671⟩,⟨(R u76 Z1459 76),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2319 109),Z6260,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7502,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z983,Z4492,Z983,Z983⟩,⟨Z1604,(R Z5357 u20 20),Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R Z6550 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R (R Z7714 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1197,(R (R Z4754 u8 8) u72 72),Z1197,Z1197⟩,⟨(R Z1870 u108 108),Z5705,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2757 u56 56),(R (R Z6910 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z476,(R (R Z4011 u8 8) u72 72),Z476,Z476⟩,⟨Z1370,(R (R Z4823 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2156,(R (R Z6074 u44 44) u108 108),Z2156,Z2156⟩,⟨Z3009,(R (R Z7154 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z806 80),(R Z4307 u20 20),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1495 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3216 64),Z7536,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z1029,Z4534,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5382 u20 20) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6588,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R (R Z7769 u44 44) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R (R (R Z7825 u44 44) u108 108) u118 118),(R u65 Z28 65)⟩,⟨Z1091,Z4599,Z1091,Z1091⟩,⟨Z1762,Z5422,Z1762,Z1762⟩,⟨(R u49 Z2589 49),(R Z6656 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1248 u72 72),(R (R Z4775 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1968,Z5786,Z1968,Z1968⟩,⟨(R u120 (R Z2889 u118 118) 120),Z6974,(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4042 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1413,(R (R Z4844 u8 8) u72 72),Z1413,Z1413⟩,⟨(R Z2210 u44 44),Z6128,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3046,(R (R (R Z7273 u44 44) u108 108) u118 118),Z3046,Z3046⟩⟩,⟨⟨(R Z905 u20 20),Z4375,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1531 93),(R Z5205 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z6458,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R (R Z7615 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z4664,Z1133,Z1133⟩,⟨(R Z1817 u103 103),Z5526,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2649 u56 56),(R (R Z6772 u44 44) u108 108),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3879,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1315,(R (R (R Z4792 u8 8) u20 20) u72 72),Z1315,Z1315⟩,⟨Z1999,Z5968,Z1999,Z1999⟩,⟨Z2958,Z7007,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4199,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u76 Z1447 76),(R (R Z4863 u8 8) u72 72),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2299 45),Z6184,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3070 64),(R (R Z7355 u44 44) u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z936,Z4443,Z936,Z936⟩,⟨(R u29 Z1568 29),(R Z5313 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6508 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3413,(R (R Z7671 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1169,Z4722,Z1169,Z1169⟩,⟨Z1850,(R Z5609 u103 103),Z1850,Z1850⟩,⟨Z2674,(R (R Z6865 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3992 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1352,(R (R Z4810 u8 8) u72 72),Z1352,Z1352⟩,⟨(R (R Z2078 u72 72) u103 103),Z6036,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2989,Z7107,Z2989,Z2989⟩⟩,⟨⟨Z696,(R Z4256 u20 20),Z696,Z696⟩,⟨(R u29 Z1483 29),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6272,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7513,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z988,Z4512,Z988,Z988⟩,⟨(R u80 Z1638 80),(R Z5363 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2513 113),Z6560,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R (R Z7734 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1201,(R (R Z4758 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u109 Z1906 109),(R Z5726 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2807,Z6921,Z2807,Z2807⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4016 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1383,(R (R Z4827 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2170,Z6079,Z2170,Z2170⟩,⟨Z3026,(R (R Z7181 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z813 80),Z4314,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1499 93),(R (R Z5080 u20 20) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6410,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z7547 u44 44) u108 108) u118 118),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1034,Z4544,Z1034,Z1034⟩,⟨Z1725,(R Z5389 u20 20),Z1725,Z1725⟩,⟨(R u49 Z2531 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3536,(R (R (R Z7777 u44 44) u108 108) u118 118),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32327 ok32327)
